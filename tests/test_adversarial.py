"""Adversarial test suite with negative controls for the resolution of
Gioan, Sol, and Subsol (2016, arXiv:1602.01641) Conjectures 1 and 2.
"""

import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verify"))
import verify_zero_float as vzf  # noqa: E402


def leibniz_det(mat):
    """Independent O(n!) Leibniz permutation formula for exact determinant cross-check."""
    n = len(mat)
    total = 0
    for perm in itertools.permutations(range(n)):
        inv = 0
        for i in range(n):
            for j in range(i + 1, n):
                if perm[i] > perm[j]:
                    inv += 1
        prod = 1
        for i in range(n):
            prod *= mat[i][perm[i]]
        total += prod if (inv % 2 == 0) else -prod
    return total


def test_ast_zero_float_strict():
    assert vzf.check_ast_zero_float(ROOT / "verify" / "verify_zero_float.py") == (0, 0, 0)


def test_bareiss_and_fast_det_match_leibniz():
    mats4 = [
        [[1, 1, 1, 1], [0, 1, 1, 0], [1, 0, 1, 1], [0, 0, 1, 1]],
        [[1, 1, 1, 1], [2, -1, 3, 0], [4, 5, -2, 1], [0, 3, 1, -4]],
    ]
    for M in mats4:
        assert vzf.bareiss_det(M) == leibniz_det(M)
        assert vzf.det3_fast(M[1], M[2], M[3]) == leibniz_det(M)
    mats5 = [
        [[1, 1, 1, 1, 1], [0, 1, 1, 1, 0], [1, 0, 1, 0, 1], [0, 0, 1, 1, 1], [1, 1, 0, 0, 1]],
        [[1, 1, 1, 1, 1], [0, 1, 2, 12, 13], [0, 13, 1, 12, 2], [1, 11, 0, 13, 12], [11, 12, 1, 0, 13]],
    ]
    for M in mats5:
        assert vzf.bareiss_det(M) == leibniz_det(M)
        assert vzf.det4_fast(M[1], M[2], M[3], M[4]) == leibniz_det(M)


def test_negative_control_d3_all_fixed_are_expansion_fixed():
    """In dimension d=3 (n=4), Gioan-Sol-Subsol Theorem 3 holds with 0 counterexamples."""
    id4 = (0, 1, 2, 3)
    undir4 = sorted({vzf.canon_row(p) for p in itertools.permutations(range(4))})
    classes = sorted(
        {
            vzf.canonical_rep((id4, p1, p2))
            for p1, p2 in itertools.combinations_with_replacement(undir4, 2)
        }
    )
    assert len(classes) == 21
    fixed = 0
    for c in classes:
        perms = (id4,) + c
        s, _, _ = vzf.cut_sign_and_range(4, perms)
        if s != 0:
            fixed += 1
            ok, _ = vzf.is_formally_fixed_by_expansion(4, perms)
            assert ok, f"Unexpected d=3 Conjecture-2 failure on {perms}"
    assert fixed == 4


def test_negative_control_perturbations_break_C4_fixity():
    """Adversarial check: swapping any adjacent pair in b1 of C_4 breaks fixity (except equivalent/fixed cases)
    and specifically swapping (2,3) in b1 produces opposite-sign cut determinants."""
    C4 = vzf.build_Cd(0)
    # C4[0] = (0, 1, 2, 3, 4); swap positions 2 and 3 -> (0, 1, 3, 2, 4)
    perturbed = ((0, 1, 3, 2, 4),) + C4[1:]
    s, mn, mx = vzf.cut_sign_and_range(5, perturbed)
    assert s == 0 and mn < 0 and mx > 0


def test_negative_control_duplicate_rows_always_nonfixed():
    """Any configuration with two identical or reversed linear orderings is non-fixed."""
    p = (0, 1, 2, 3, 4)
    q = (2, 0, 4, 1, 3)
    s1, mn1, mx1 = vzf.cut_sign_and_range(5, (p, p, q, (3, 1, 4, 0, 2)))
    assert s1 == 0 and mn1 < 0 and mx1 > 0
    s2, mn2, mx2 = vzf.cut_sign_and_range(5, (p, p[::-1], q, (3, 1, 4, 0, 2)))
    assert s2 == 0 and mn2 < 0 and mx2 > 0


def test_C4_expansion_failure_and_exact_projection_counts():
    C4 = vzf.build_Cd(0)
    s, mn, mx = vzf.cut_sign_and_range(5, C4)
    assert (s, mn, mx) == (1, 0, 3)
    proj = [
        [vzf.cut_sign_and_range(4, vzf.induced_config(C4, ei, bk))[0] for bk in range(4)]
        for ei in range(5)
    ]
    counts_per_v = [sum(1 for x in row if x != 0) for row in proj]
    assert counts_per_v == [3, 2, 2, 1, 2]
    assert sum(counts_per_v) == 10
    ok, witness = vzf.is_formally_fixed_by_expansion(5, C4, proj_signs=proj)
    assert not ok and witness is None


def test_C5_exact_projection_counts():
    C5 = vzf.build_Cd(1)
    s, mn, mx = vzf.cut_sign_and_range(6, C5)
    assert (s, mn, mx) == (1, 0, 3)
    proj = [
        [vzf.cut_sign_and_range(5, vzf.induced_config(C5, ei, bk))[0] for bk in range(5)]
        for ei in range(6)
    ]
    counts_per_v = [sum(1 for x in row if x != 0) for row in proj]
    # Vertices: 0=a0 (3), 1=a1 (2), 2=a2 (2), 3=w0 (1), 4=w1 (2), 5=w2 (2)
    assert counts_per_v == [3, 2, 2, 1, 2, 2]
    assert sum(counts_per_v) == 12
    ok, _ = vzf.is_formally_fixed_by_expansion(6, C5, proj_signs=proj)
    assert not ok


def test_N4_extreme_criterion_counterexample():
    N4 = (
        (0, 1, 2, 3, 4),
        (0, 2, 4, 3, 1),
        (2, 0, 1, 4, 3),
        (3, 2, 0, 1, 4),
    )
    s, mn, mx = vzf.cut_sign_and_range(5, N4)
    assert s == 0 and mn < 0 and mx > 0
    # Every extreme pair has a fixed projection
    for bk, p in enumerate(N4):
        for e in (p[0], p[-1]):
            sub_s, _, _ = vzf.cut_sign_and_range(4, vzf.induced_config(N4, e, bk))
            assert sub_s != 0


def test_multilinear_expansion_random_rational_point_d3_and_d4():
    """Adversarial exact-Q verification of Theorem 1 identity on non-trivial configs."""
    for perms in (
        ((0, 1, 2, 3), (1, 2, 3, 0), (2, 3, 0, 1)),
        vzf.build_Cd(0),
    ):
        d = len(perms)
        n = d + 1
        cuts = [vzf.cut_rows(n, p) for p in perms]
        gaps = [[Fraction(k + 2 * t + 1, t + 3) for t in range(d)] for k in range(d)]
        mat = [[Fraction(1)] * n]
        for k, p in enumerate(perms):
            row = [Fraction(0)] * n
            acc = Fraction(0)
            for idx, x in enumerate(p):
                if idx > 0:
                    acc += gaps[k][idx - 1]
                row[x] = acc
            mat.append(row)
        lhs = vzf.bareiss_det_frac(mat)
        rhs = Fraction(0)
        for ts in itertools.product(range(d), repeat=d):
            c = vzf.bareiss_det([[1] * n] + [list(cuts[k][ts[k]]) for k in range(d)])
            if c != 0:
                term = Fraction(c)
                for k in range(d):
                    term *= gaps[k][ts[k]]
                rhs += term
        assert lhs == rhs


def test_results_json_exists_and_consistent():
    res_path = ROOT / "verify" / "results.json"
    assert res_path.exists()
    data = json.loads(res_path.read_text(encoding="utf-8"))
    assert data["ast_zero_float"] == [0, 0, 0]
    assert data["cone_and_contraction"]["contracted_343_values"] == [0, 1, 2, 3]
    c4 = data["census"]["d4_census"]
    assert c4["equivalence_classes"] == 5097
    assert c4["fixed_classes"] == 36
    assert c4["expansion_fixed_classes"] == 19
    assert c4["conjecture2_counterexamples"] == 17
    assert c4["nonfixed_all_extreme_fixed_classes"] == 5
