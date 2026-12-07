"""Offline witness and single-column extension checks for 13-row K3,3-free matrices.
Python 3.10+. Input JSON uses one-based row labels in each column, in source order.
"""
import argparse
import json
from itertools import combinations
from pathlib import Path


def column_masks(columns: list[list[int]]) -> list[int]:
    masks = []
    for column in columns:
        if any(type(r) is not int or not 1 <= r <= 13 for r in column):
            raise ValueError("Row labels must be integers from 1 to 13.")
        if len(set(column)) != len(column):
            raise ValueError("Each row label may occur only once per column.")
        masks.append(sum(1 << (r - 1) for r in column))
    return masks


def row_labels(mask: int) -> list[int]:
    return [r + 1 for r in range(13) if mask & (1 << r)]


def check_witness(columns: list[list[int]]) -> dict:
    """Return dimensions, weight, and a forbidden rectangle if one exists."""
    masks = column_masks(columns)
    result = {"shape": [13, len(masks)], "weight": sum(m.bit_count() for m in masks)}
    for a, b, c in combinations(range(len(masks)), 3):
        rows = row_labels(masks[a] & masks[b] & masks[c])
        if len(rows) >= 3:
            return {**result, "valid": False, "rows": rows[:3], "cols": [a + 1, b + 1, c + 1]}
    return {**result, "valid": True}


def enumerate_extensions(columns: list[list[int]]) -> dict:
    """Check all 8192 possible new columns for this fixed seed by two methods."""
    witness = check_witness(columns)
    if not witness["valid"]:
        raise ValueError(f"Seed already contains a forbidden rectangle: {witness}")
    masks = column_masks(columns)
    saturated = []
    for i, j, k in combinations(range(13), 3):
        triple = (1 << i) | (1 << j) | (1 << k)
        if sum((m & triple) == triple for m in masks) == 2:
            saturated.append(triple)
    intersections = [a & b for a, b in combinations(masks, 2)]
    histogram = [0] * 14
    best_weight = -1
    best = []
    for candidate in range(1 << 13):
        allowed = all(candidate & t != t for t in saturated)
        by_column_pairs = all((candidate & p).bit_count() <= 2 for p in intersections)
        if allowed != by_column_pairs:
            raise RuntimeError(f"Independent checks disagree on mask {candidate}.")
        if not allowed:
            continue
        weight = candidate.bit_count()
        histogram[weight] += 1
        if weight > best_weight:
            best_weight = weight
            best = []
        if weight == best_weight:
            best.append(row_labels(candidate))
    return {"seed": witness, "scope": "append exactly one column, leave the full seed fixed",
            "tested": 8192, "saturated_row_triples": len(saturated),
            "histogram_by_new_column_weight": histogram, "max_new_column_weight": best_weight,
            "optimal_extensions": best, "max_resulting_weight": witness["weight"] + best_weight}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrix", nargs="?", type=Path,
                        default=Path(__file__).with_name("seed_13x22.json"))
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    data = json.loads(args.matrix.read_text(encoding="utf-8"))
    if data["row_count"] != 13:
        parser.error("This tool is specialized to 13 rows.")
    action = check_witness if args.check_only else enumerate_extensions
    print(json.dumps(action(data["columns"]), indent=2))


if __name__ == "__main__":
    main()
