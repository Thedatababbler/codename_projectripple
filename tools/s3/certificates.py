"""Finite certificates independent of the research agent. Row labels in the kit are 1-based."""
from itertools import combinations

def labels(mask):
    return [i+1 for i in range(13) if mask >> i & 1]

def row_check(masks):
    for t in combinations(range(13),3):
        bits=sum(1<<i for i in t)
        occurrences=[j+1 for j,c in enumerate(masks) if c & bits == bits]
        if len(occurrences)>2:
            return dict(valid=False,rows=[i+1 for i in t],cols=occurrences[:3])
    return dict(valid=True)

def two_columns(base):
    """Exact optimum for two appended columns. Retains the original base and allows repeats."""
    if not (0<=len(base)<=23 and all(type(c) is int and 0<=c<8192 for c in base)):
        raise ValueError("Expected 0–23 masks in [0,8191].")
    if not row_check(base)["valid"]:
        raise ValueError("Base invalid")
    triples=[sum(1<<i for i in t) for t in combinations(range(13),3)]
    once=[]; saturated=[]
    for t in triples:
        count=sum(c & t == t for c in base)
        if count==2: saturated.append(t)
        if count>=1: once.append(t)
    pairs=[a&b for a,b in combinations(base,2)]
    allowed=[]
    for c in range(8192):
        ok=not any(c&t==t for t in saturated)
        assert ok==all((p&c).bit_count()<=2 for p in pairs)
        if ok: allowed.append(c)
    allowed.sort(key=int.bit_count,reverse=True)
    best=-1; pair=None; verified=0
    for i,a in enumerate(allowed):
        if 2*a.bit_count()<=best: break
        for b in allowed[i:]:
            w=a.bit_count()+b.bit_count()
            if w<=best: break
            common=a&b
            ok=all((common&c).bit_count()<=2 for c in base)
            assert ok==all(common&t!=t for t in once)
            verified+=1
            if ok: best=w;pair=[a,b];break
    assert pair is not None and row_check(base+pair)["valid"]
    return dict(base_masks=base,base_weight=sum(c.bit_count() for c in base),single_masks_tested=8192,
                allowable_singles=len(allowed),explicit_pair_tests=verified,ordered_by_decreasing_weight=True,
                best_added_weight=best,max_total=sum(c.bit_count() for c in base)+best,attainer=pair,
                scope="exactly these fixed columns plus two freely chosen 13-bit columns, repetitions allowed")

def threshold_search(base, slots, target, deadline):
    """Sorted multiset search and an independently encoded residual-triple search."""
    import time
    if not 1<=slots<=3 or not 0<=target<=299:raise ValueError("invalid completion parameters")
    if not row_check(base)["valid"]:raise ValueError("base invalid")
    triples=[sum(1<<i for i in t) for t in combinations(range(13),3)]
    saturated=[];used=[]
    for t in triples:
        freq=sum(c&t==t for c in base)
        if freq==2:saturated.append(t)
        if freq:used.append(t)
    old_pairs=[a&b for a,b in combinations(base,2)]
    required=target-sum(map(int.bit_count,base))
    def enumerate_one(by_row):
        # Mark all supersets of saturated triples, or compute by independent column-pair tests.
        if by_row:
            banned=bytearray(8192)
            for t in saturated:
                free=8191^t;s=free
                while True:
                    banned[s|t]=1
                    if not s:break
                    s=(s-1)&free
            cand=[c for c in range(8192) if not banned[c]]
        else:
            cand=[c for c in range(8192) if all((c&p).bit_count()<=2 for p in old_pairs)]
        cand.sort(key=lambda c:(-c.bit_count(),c if by_row else -c))
        pair_ok={};visits=0
        def explore(start,chosen,missing):
            nonlocal visits
            visits+=1
            if time.process_time()>deadline:raise TimeoutError
            if len(chosen)==slots:return list(chosen) if missing<=0 else None
            for j in range(start,len(cand)):
                c=cand[j];w=c.bit_count()
                if w*(slots-len(chosen))<missing:break
                ok=True
                for d in chosen:
                    q=c&d
                    if q not in pair_ok:pair_ok[q]=not any(q&t==t for t in used) if by_row else all((q&v).bit_count()<=2 for v in base)
                    if not pair_ok[q]:ok=False;break
                if not ok:continue
                if len(chosen)==2 and (c&chosen[0]&chosen[1]).bit_count()>2:continue
                got=explore(j,(*chosen,c),missing-w)
                if got is not None:return got
            return None
        solution=explore(0,(),required)
        return solution,visits,len(cand)
    a,av,an=enumerate_one(False);b,bv,bn=enumerate_one(True)
    assert an==bn and (a is None)==(b is None)
    if a is not None:assert row_check(base+a)["valid"] and sum(map(int.bit_count,base+a))>=target
    return dict(base_masks=base,slots=slots,target=target,attainer=a,found=a is not None,
                verified_nodes=[av,bv],single_candidates=an)
