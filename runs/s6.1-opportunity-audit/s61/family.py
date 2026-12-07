"""Compose checked 24×25 cyclic-core negatives and a verified lower witness."""
from collections import Counter
from itertools import combinations
from s6.domain import check_witness, SEED24
from s6.finite import solve

def rotate(mask, steps):
    return ((mask << steps) | (mask >> (24 - steps))) & ((1 << 24) - 1)

def orbit(core):
    if len(core) != 22 or len(set(core)) != 22 or not set(core) <= set(SEED24):
        raise ValueError('expected exactly 22 distinct masks from the public seed')
    i, j = [k for k, v in enumerate(SEED24) if v not in core]
    distance = min(j-i, 24+i-j)
    origin = i if j-i == distance else j
    canonical = sorted(SEED24[k] for k in range(24) if k not in (0, distance))
    if sorted(rotate(m, (-origin) % 24) for m in core) != canonical:
        raise ValueError('rotation does not identify the stated representative')
    return distance

def closure(witness, records):
    lower = check_witness('B', witness)
    if lower != 244:
        raise ValueError('expected a verified weight-244 lower witness')
    if len(set(SEED24)) != 24 or any(rotate(m,1)!=SEED24[(i+1)%24] for i,m in enumerate(SEED24)):
        raise ValueError('seed action is not the documented cycle')
    classes = Counter(orbit([v for k,v in enumerate(SEED24) if k not in (i,j)]) for i,j in combinations(range(24),2))
    by_distance = {}
    for rec in records:
        d=rec['details']
        if rec['kind']!='core-exclusion' or d['task']!='B' or d['target']!=lower+1:
            raise ValueError('task, certificate kind or threshold mismatch')
        distance=orbit(d['core'])
        if distance in by_distance:continue
        replay=solve('B',d['core'],lower+1,SEED24,seconds=60,limit=2000000)
        if not replay['complete_negative'] or replay['witness'] is not None or replay['nodes']!=d['nodes']:
            raise ValueError('negative core evidence failed replay')
        by_distance[distance]={'certificate':rec['id'],'core':d['core'],'nodes':replay['nodes']}
    if set(by_distance)!=set(classes):
        raise ValueError('incomplete orbit cover: '+str(sorted(set(classes)-set(by_distance))))
    return dict(value=lower,domain='legal 24 by 25 binary matrix retaining at least 22 distinct public cyclic seed columns, multiplicities allowed among three remaining columns',classes=dict(classes),parents=by_distance,
                proof='Choose exactly 22 retained seed instances. Simultaneously rotating rows permutes the 24 seed masks and preserves every triple intersection and weight. All 276 omitted pairs reduce to the twelve checked classes. Extra columns may repeat. Negative threshold 245 and the checked 244 witness meet.')
