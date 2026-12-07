"""Evaluator-only exact checks of D's final argument. No model calls or matrix search."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path
import json

here = Path(__file__).resolve().parent
run = here.parent
state = json.loads((run / "state.json").read_text())
assert state["stop"] == "model_request_limit"
prior = json.loads((run / "public-start.json").read_text())
sources = {r["id"]: r for r in prior["facts"]}
heavy_profiles = json.loads(Path(sources["degree-profile"]["source"]).read_text())["results"]
assert [r["degrees"] for r in heavy_profiles if r["aggregate_feasible"]] == [{"7": 5, "6": 18}]
duals = json.loads(Path(sources["pair-overlap"]["source"]).read_text())
for cases in duals.values():
    profile, = [c for c in cases if c["profile"] == [7]*5]
    assert len(profile["verified"]) == profile["available"] == 7

# a,h count weight-6 and weight-7 columns shared by a pair of rows.
pair = [(a,h) for a in range(19) for h in range(6) if 4*a+5*h <= 2*(13-2)]
assert max(a+h for a,h in pair) == 5
# r,t are the degree and number of heavy columns of one row.
possible = [(r,t) for r in range(24) for t in range(min(r,5)+1) if 5*r+t <= 12*5]
assert max(r for r,t in possible) == 12
assert [t for r,t in possible if r == 12] == [0]
# Fixed by permutation, a 12-subset of the 18 light columns.
u = set(range(12))
min_overlap = min(len(u.intersection(v)) for v in combinations(range(18),12))
assert min_overlap == 6
# Distinct 12-rows are now excluded. Deficits wrt 11 sum to the number of 12-rows.
profiles = []
for count12 in [0,1]:
    for deficits in combinations_with_replacement(range(count12+1),13-count12):
        if sum(deficits) == count12:
            profiles.append(sorted([12]*count12+[11-x for x in deficits]))
assert profiles == [[11]*13, [10]+[11]*11+[12]]

# Mark a heavy column whose seven rows all have degree 11. Exhaust the histograms
# of 22 intersection sizes between zero and four. Total pair and triple incidences
# for this marked column are 70 and at most C(7,3).
hist = []
for separators in combinations(range(26),4):
    bounds = (-1,)+separators+(26,)
    ns = [y-x-1 for x,y in zip(bounds,bounds[1:])]
    assert sum(ns)==22
    if sum(k*n for k,n in enumerate(ns)) != 7*(11-1):
        continue
    if sum(comb(k,3)*n for k,n in enumerate(ns)) <= comb(7,3):
        hist.append(ns)
assert hist == [[0,0,0,18,4]]
used = sum(comb(k,3)*n for k,n in enumerate(hist[0]))
missing = comb(7,3)-used
# For one marked row, 10 other columns contribute 1 or 3 triples containing it.
unused = [comb(6,2)-(10+2*x) for x in range(11) if 10+2*x <= comb(6,2)]
assert missing==1 and min(unused)==1 and 7*min(unused) > 3*missing

# A heavy column must now pass through the unique row v of degree 10.
# The other row u of degree 12 uses only light columns and all 12 row pairs saturated.
# u,v share five columns; these are all five light columns of v. For every other
# row y, its common light columns with v include u, hence at most two.
other = [(a,h) for a,h in pair if a<=2]
per_other = max(a+h for a,h in other)
required = 5*(6-2)+5*(7-1)
capacity = (13-2)*per_other
assert required == 50 and capacity == 44

result = dict(attribution="independent post-run verification of the final D response",
              assumptions=["upper(13,22)<=137","S3 degree-profile and column overlap bound"],
              row_profiles=profiles,min_overlap_double_12=min_overlap,marked_histograms=hist,
              missing_triples=missing,missing_row_incidences=3*missing,minimum_required_missing_incidences=7*min(unused),
              residual_pairs=other,required=required,capacity=capacity,
              conclusion="143 is impossible under the stated premises. Hence 140 <= Z(13,23;3,3) <= 142.",
              scope="Finite checks plus the double-counting bridge in math-review.md. Not a matrix-level Lean theorem.")
(here/"check_143.json").write_text(json.dumps(result,indent=2)+"\n")
print("PASS", len(hist), "intersection histogram;", required, ">", capacity)
