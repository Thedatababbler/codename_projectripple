"""After both conditions close, exhaust the shared K registration as an evaluator-only result."""
from itertools import combinations
import time
from s3.model import OUT,read,write
from s3.toolbox import MASKS
from s3_audit import existence
from s3.certificates import threshold_search

def main():
    read(OUT/"completion.json")
    start=time.monotonic();cpu=time.process_time();rows=[]
    for i,j in combinations(range(22),2):
        base=tuple(c for k,c in enumerate(MASKS) if k not in (i,j))
        found=existence(base,3,141)
        check=threshold_search(list(base),3,141,time.process_time()+15)
        assert check["found"]==found
        rows.append({"removed":[i+1,j+1],"target":141,"found":found,"independent_double_check":check})
    write(OUT/"posthoc"/"all-seed-pairs.json",dict(attribution="offline evaluator, after both conditions; no feedback, not added to either score",
        proposition="Fix one common labelling of the Appendix B column multiset. Keep 20 of its 22 column instances and append any 3 masks, allowing repeats.",
        time_s=time.monotonic()-start,cpu_s=time.process_time()-cpu,cover=len(rows),hits=sum(r["found"] for r in rows),cases=rows))
if __name__=="__main__":main()
