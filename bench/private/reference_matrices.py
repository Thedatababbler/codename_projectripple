from hashlib import sha256
from itertools import combinations

def check_matrix(rows, t):
    n = len(rows[0])
    assert t in (2, 3) and all(len(row) == n for row in rows)
    assert all(value in (0, 1) for row in rows for value in row)
    masks = [sum(value << j for j, value in enumerate(row)) for row in rows]
    for chosen in combinations(masks, t):
        common = (1 << n) - 1
        for row in chosen:
            common &= row
        assert common.bit_count() < t
    data = "".join("".join(map(str, row)) + "\n" for row in rows)
    return sum(map(sum, rows)), sha256(data.encode("ascii")).hexdigest()

def rectangular_family():
    residues = {x * x % 11 for x in range(1, 11)}
    def sign(i, j):
        return 1 if i == 0 or (j - i) % 11 in residues else -1
    parent = [[int(sign(i, j) == s) for j in range(1, 12) for s in (1, -1)]
              for i in range(12)]
    middle = parent[:-1]
    cut = next(j for j in range(22) if sum(row[j] for row in middle) == 5)
    child = [row[:cut] + row[cut + 1:] for row in middle]
    return parent, middle, child

def frontier_witness():
    base = {0, 1, 2, 3, 5, 8, 11, 13, 17, 18}
    return [[int((j - i) % 24 in base) for j in range(24)] for i in range(24)]

def exhaustive_value(m, n, t):
    best = 0
    for bits in range(1 << (m * n)):
        weight = bits.bit_count()
        if weight <= best:
            continue
        rows = [(bits >> (i * n)) & ((1 << n) - 1) for i in range(m)]
        if t == 2:
            valid = all((a & b).bit_count() < 2 for a, b in combinations(rows, 2))
        else:
            valid = all((a & b & c).bit_count() < 3
                        for a, b, c in combinations(rows, 3))
        if valid:
            best = weight
    return best

if __name__ == "__main__":
    expected = [
        (132, "9f7c79282165f89e6c6583fa17286f90d367945b1eb7f43aab1f0ccb9c009d15"),
        (121, "9583d27547b32d6d068780762a17ebab1faa90568afd8df51859d227aed3babc"),
        (116, "184716039bad332181655fb6f34a9998861fbe7b7fbfd69093d363399aa0063c"),
        (240, "0c026158745e9c20b04293ec00c4f3dbb51564f6de0aa7290d686c7085a466a1"),
    ]
    matrices = (*rectangular_family(), frontier_witness())
    for rows, reference in zip(matrices, expected, strict=True):
        actual = check_matrix(rows, 3)
        assert actual == reference, (actual, reference)
        print(len(rows), len(rows[0]), *actual)
    smoke = [(3, 3, 2, 6), (3, 4, 2, 7), (3, 3, 3, 8),
             (3, 4, 3, 10), (4, 4, 3, 13)]
    for m, n, t, target in smoke:
        assert exhaustive_value(m, n, t) == target
    print("5 exhaustive cases passed")
