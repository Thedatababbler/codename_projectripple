"""Translate post-run integer dual certificates into small kernel-checkable arithmetic facts."""
import subprocess
from s3.model import OUT,read,write,sha
from live_pair.workspace import lean_binary,audited

HEAD="""import Std
namespace MarkedCheck
def csmall (n k : Nat) : Nat := match k with
  | 0 => 1
  | 1 => n
  | 2 => n*(n-1)/2
  | 3 => n*(n-1)*(n-2)/6
  | _ => 0

def demand (a b c d x y : Nat) : Nat :=
  a*csmall x 3 + b*csmall x 2*y + c*x*csmall y 2 + d*csmall y 3
def capacity (a b c d h : Nat) : Nat :=
  a*csmall h 3 + 2*b*csmall h 2*(13-h) + 2*c*h*csmall (13-h) 2 + 2*d*csmall (13-h) 3
"""
def main():
    p=OUT/"posthoc";rows=read(p/"marked-column-audit.json")["results"];s=HEAD;names=[]
    for i,row in enumerate(rows):
        q=row["linear_certificate"]
        if not q:continue
        ds={int(k):v for k,v in row["degrees"].items()}
        h=max(ds);ds[h]-=1
        w=" ".join(map(str,q["weights"]))
        clauses=[];terms=[]
        for d,n in ds.items():
            if not n:continue
            m=q["minima"][str(d)]
            clauses.append(f"(∀ x : Fin 14, x.val ≤ {h} → x.val ≤ {d} → {d} - x.val ≤ 13 - {h} → {m} ≤ demand {w} x.val ({d}-x.val))")
            terms.append(f"{n}*{m}")
        clauses += [f"capacity {w} {h} < "+" + ".join(terms)]
        name=f"profile_{i+1}";names.append("MarkedCheck."+name)
        s+="\ntheorem "+name+" :\n  "+" ∧\n  ".join(clauses)+" := by decide +kernel\n"
    s+="end MarkedCheck\n"+"".join("#print axioms "+n+"\n" for n in names)
    f=p/"Profiles.lean";f.write_text(s)
    cmd=[str(lean_binary()),"-DwarningAsError=true","Profiles.lean"]
    r=subprocess.run(cmd,cwd=p,capture_output=True,text=True,timeout=60)
    result=dict(exit=r.returncode,output=r.stdout+r.stderr,command=cmd,source_sha256=sha(f),names=names,
                scope="Exact finite degree-split minima and arithmetic gap. The matrix-to-capacity double count is mathematical reasoning, not a Lean premise-free theorem on Valid matrices.")
    write(p/"profile-lean.json",result)
    assert all(audited(result,n) for n in names),result
if __name__=="__main__":main()
