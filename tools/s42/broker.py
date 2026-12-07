"""Isolated stdlib worker. Inputs are identifiers and mathematical search terms, never URLs."""
import ctypes as ct
from pathlib import Path
import base64
import http.client
import ipaddress
import json
import os
import re
import resource
import socket
import ssl
import sys
from urllib.parse import quote, urlencode

SORT = {"relevance":"relevance","first":"submittedDate","updated":"lastUpdatedDate"}
SITES = {"math","mathoverflow","stackoverflow"}
ARX = r"(?:\d{4}\.\d{4,5}|[a-z-]+/\d{7})(?:v[1-9]\d*)?"
LIMIT = 5_000_000

def endpoint(spec):
    op=spec["operation"]; q=spec.get("query",""); ident=spec.get("id","")
    if q and (len(q)>220 or not re.fullmatch(r"[\w\s,.;:'’(){}=+≤≥×^\-]{1,220}",q) or
              re.search(r"(?i)bearer|sk-[a-z0-9]{12}|api[_ ]?key|password|token[=:]|/root",q)):
        raise ValueError("use only public mathematical terms")
    if op=="arxiv":
        params={"search_query":"all:"+q,"sortBy":SORT[spec.get("sort","relevance")],"sortOrder":"descending","max_results":6}
        return "export.arxiv.org","/api/query?"+urlencode(params)
    if op in ("source","abstract") and re.fullmatch(ARX,ident) and re.search(r"v\d+$",ident):
        return "arxiv.org",("/html/" if op=="source" else "/abs/")+ident
    if op=="crossref":
        if ident:
            if not re.fullmatch(r"10\.\d{4,9}/[-._;()/:A-Za-z0-9]+",ident):raise ValueError("invalid DOI")
            return "api.crossref.org","/works/"+quote(ident,safe="")
        return "api.crossref.org","/works?"+urlencode({"query.bibliographic":q,"rows":5})
    if op=="answers" and spec["site"] in SITES and re.fullmatch(r"[0-9]{1,12}",ident):
        return "api.stackexchange.com","/2.3/questions/"+ident+"/answers?"+urlencode({"site":spec["site"],"sort":"votes","order":"desc","pagesize":4,"filter":"withbody"})
    if op=="qa" and spec["site"] in SITES:
        return "api.stackexchange.com","/2.3/search/advanced?"+urlencode({"site":spec["site"],"q":q,"order":"desc","sort":"relevance","pagesize":5,"filter":"withbody"})
    raise ValueError("unknown adapter or identifier")

def filesystem_boundary():
    libc=ct.CDLL(None,use_errno=True)
    def checked(v):
        if v<0:raise OSError(ct.get_errno(),"Landlock")
        return v
    rights=ct.c_uint64((1<<15)-1)
    rules=checked(libc.syscall(444,ct.byref(rights),8,0))
    class Beneath(ct.Structure):
        _pack_=1
        _fields_=[("rights",ct.c_uint64),("fd",ct.c_int)]
    for name in ("/usr/lib","/etc/ssl/certs","/usr/local/share/ca-certificates","/etc/hosts","/etc/resolv.conf","/etc/host.conf","/etc/nsswitch.conf","/etc/gai.conf","/etc/ld.so.cache","/dev/urandom","/etc/localtime"):
        path=Path(name)
        if not path.exists():continue
        fd=os.open(path,os.O_PATH|os.O_CLOEXEC)
        checked(libc.syscall(445,rules,1,ct.byref(Beneath(12 if path.is_dir() else 4,fd)),0));os.close(fd)
    checked(libc.prctl(38,1,0,0,0));checked(libc.syscall(446,rules,0));os.close(rules)
def seal_connection():
    sec=ct.CDLL("libseccomp.so.2");sec.seccomp_init.restype=ct.c_void_p
    ctx=ct.c_void_p(sec.seccomp_init(0x7fff0000))
    for name in "socket socketpair connect ptrace io_uring_setup execve execveat process_vm_readv".split():
        nr=sec.seccomp_syscall_resolve_name(name.encode())
        if nr>=0 and sec.seccomp_rule_add(ctx,0x50001,nr,0):raise RuntimeError("seccomp rule")
    if sec.seccomp_load(ctx):raise RuntimeError("cannot seal connection")
    sec.seccomp_release(ctx)
def fetch(spec):
    host,path=endpoint(spec)
    filesystem_boundary()
    addresses=socket.getaddrinfo(host,443,type=socket.SOCK_STREAM)
    if not addresses or any(not ipaddress.ip_address(a[4][0]).is_global or ipaddress.ip_address(a[4][0]).is_multicast for a in addresses):
        raise ValueError("non-public destination")
    raw=socket.socket(addresses[0][0],socket.SOCK_STREAM)
    raw.settimeout(10)
    raw.connect(addresses[0][4])
    peer=raw.getpeername()[0]
    seal_connection()
    ctx=ssl.create_default_context()
    with ctx.wrap_socket(raw,server_hostname=host) as tls:
        tls.sendall(("GET "+path+" HTTP/1.1\r\nHost: "+host+"\r\nUser-Agent: Ripple-Mathematical-Research/4.2\r\nAccept-Encoding: identity\r\nConnection: close\r\n\r\n").encode("ascii"))
        resp=http.client.HTTPResponse(tls);resp.begin();body=resp.read(LIMIT+1)
        if len(body)>LIMIT:raise ValueError("response size limit")
        return dict(status=resp.status,host=host,path=path,peer=peer,
                    retry=resp.getheader("Retry-After"),encoding=resp.getheader("Content-Encoding"),
                    body=base64.b64encode(body).decode())
if __name__=="__main__":
    try:print(json.dumps(fetch(json.load(sys.stdin))))
    except Exception as exc:print(json.dumps(dict(error=str(exc)[:300],type=type(exc).__name__)))
