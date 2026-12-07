"""Document-only parser. Parent applies Landlock and seccomp before consuming any document."""
import base64
import gzip
import hashlib
import html
from html.parser import HTMLParser
import io
import json
import re
import xml.etree.ElementTree as ET

class Body(HTMLParser):
    def __init__(self):
        super().__init__();self.pages=[];self.title="Document";self.buffer=[];self.skip=0;self.heading=None;self.metadata={}
    def flush(self):
        value=" ".join(" ".join(self.buffer).split())
        if value:self.pages.append([self.title,value])
        self.buffer=[]
    def handle_starttag(self,tag,attrs):
        a=dict(attrs)
        if tag=="meta":self.metadata[a.get("name",a.get("property",""))]=a.get("content","")
        if tag in {"script","style","noscript","nav","svg"}:self.skip+=1
        if self.skip:return
        if tag in {"h1","h2","h3","h4"}:self.flush();self.heading=[]
        if tag=="math":
            alt=dict(attrs).get("alttext")
            if alt:self.buffer.append(alt)
        if tag in {"p","li","tr"}:self.buffer.append(" ")
    def handle_endtag(self,tag):
        if tag in {"script","style","noscript","nav","svg"}:self.skip=max(0,self.skip-1)
        if self.skip:return
        if self.heading is not None and tag in {"h1","h2","h3","h4"}:
            self.title=" ".join(" ".join(self.heading).split());self.heading=None
    def handle_data(self,data):
        if not self.skip:(self.buffer if self.heading is None else self.heading).append(data)
def parse(spec,reply):
    raw=base64.b64decode(reply["body"])
    if reply.get("encoding")=="gzip" or raw[:2]==b'\x1f\x8b':
        raw=gzip.GzipFile(fileobj=io.BytesIO(raw)).read(6_000_001)
        if len(raw)>6_000_000:raise ValueError("expanded size limit")
    op=spec["operation"]
    if op in ("source","abstract"):
        b=Body();b.feed(raw.decode(errors="replace"));b.flush()
        if op=="abstract":
            from email.utils import parsedate_to_datetime
            body=" ".join(t for _,t in b.pages);dates=re.findall(r"\[v\d+\]\s*([A-Za-z]{3},\s*\d+\s+[A-Za-z]{3}\s+\d{4}\s+\d+:\d+:\d+\s+UTC)",body)
            iso=[parsedate_to_datetime(v.replace("UTC","+0000")).isoformat() for v in dates]
            return [dict(id=spec["id"],title=b.metadata.get("citation_title",""),first=iso[0] if iso else b.metadata.get("citation_date",""),updated=iso[-1] if iso else "",summary=b.metadata.get("og:description",""),level="abstract")]
        if not b.pages or len("".join(x[1] for x in b.pages))<500:raise ValueError("no article body")
        return [{"id":spec["id"],"title":next((h for h,t in b.pages if h!="Document"),b.pages[0][0]),"sections":b.pages,"level":"full text"}]
    if op=="arxiv":
        if b"<!DOCTYPE" in raw.upper():raise ValueError("DTD prohibited")
        root=ET.fromstring(raw);ns="{http://www.w3.org/2005/Atom}"
        return [dict(id=e.findtext(ns+"id").split("/abs/")[-1],title=e.findtext(ns+"title"),summary=e.findtext(ns+"summary"),first=e.findtext(ns+"published"),updated=e.findtext(ns+"updated"),level="abstract") for e in root.findall(ns+"entry")]
    data=json.loads(raw)
    if op=="crossref":
        m=data["message"]
        return [dict(id=x.get("DOI"),title=(x.get("title") or [""])[0],journal=x.get("container-title",[]),first=x.get("published",{}),updated=x.get("indexed",{}),level="metadata") for x in m.get("items",[m])]
    if op=="answers":
        return [dict(id=spec["site"]+":"+spec["id"],answer=x["answer_id"],text=html.unescape(re.sub("<[^>]+>"," ",x["body"])),version=x.get("last_edit_date",x.get("creation_date")),backoff=data.get("backoff",0)) for x in data.get("items",[])]
    return [dict(id=spec["site"]+":"+str(x["question_id"]),title=html.unescape(x["title"]),sections=[["question",html.unescape(re.sub("<[^>]+>"," ",x["body"]))]],first=x.get("creation_date"),updated=x.get("last_activity_date"),level="question",backoff=data.get("backoff",0),quota=data.get("quota_remaining")) for x in data.get("items",[])]
