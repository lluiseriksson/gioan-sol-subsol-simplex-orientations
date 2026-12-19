#!/usr/bin/env python3
"""Exact integer and rational verification for the resolution of
Gioan, Sol, and Subsol (2016, arXiv:1602.01641) Conjectures 1 and 2.

Zero floating-point operations: AST check guarantees (0, 0, 0).
"""

import ast
import itertools
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path


def bareiss_det(mat):
    """Exact integer determinant via fraction-free Bareiss elimination."""
    n = len(mat)
    if n == 0:
        return 1
    if n == 1:
        return int(mat[0][0])
    if n == 2:
        return int(mat[0][0]) * int(mat[1][1]) - int(mat[0][1]) * int(mat[1][0])
    if n == 3:
        a, b, c = mat[0]
        d, e, f = mat[1]
        g, h, i = mat[2]
        return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    A = [[int(x) for x in row] for row in mat]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    swap = i
                    break
            if swap is None:
                return 0
            A[k], A[swap] = A[swap], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            row_i = A[i]
            row_k = A[k]
            for j in range(k + 1, n):
                row_i[j] = (row_i[j] * piv - aik * row_k[j]) // prev
        prev = piv
    return sign * A[n - 1][n - 1]


def bareiss_det_frac(mat):
    """Exact Fraction determinant via Gaussian elimination over Q."""
    n = len(mat)
    A = [[Fraction(x) for x in row] for row in mat]
    sign = 1
    det = Fraction(1)
    for k in range(n):
        piv_row = None
        for i in range(k, n):
            if A[i][k] != 0:
                piv_row = i
                break
        if piv_row is None:
            return Fraction(0)
        if piv_row != k:
            A[k], A[piv_row] = A[piv_row], A[k]
            sign = -sign
        piv = A[k][k]
        det *= piv
        for i in range(k + 1, n):
            if A[i][k] != 0:
                fac = A[i][k] / piv
                for j in range(k + 1, n):
                    A[i][j] -= fac * A[k][j]
    return sign * det


def det4_fast(r0, r1, r2, r3):
    """Exact integer determinant of 5x5 matrix with first row [1,1,1,1,1]
    and rows r0, r1, r2, r3, via subtracting column 0 from columns 1..4."""
    a0, a1, a2, a3 = r0[1] - r0[0], r0[2] - r0[0], r0[3] - r0[0], r0[4] - r0[0]
    b0, b1, b2, b3 = r1[1] - r1[0], r1[2] - r1[0], r1[3] - r1[0], r1[4] - r1[0]
    c0, c1, c2, c3 = r2[1] - r2[0], r2[2] - r2[0], r2[3] - r2[0], r2[4] - r2[0]
    d0, d1, d2, d3 = r3[1] - r3[0], r3[2] - r3[0], r3[3] - r3[0], r3[4] - r3[0]
    # 2x2 minors of bottom two rows (c, d)
    m01 = c0 * d1 - c1 * d0
    m02 = c0 * d2 - c2 * d0
    m03 = c0 * d3 - c3 * d0
    m12 = c1 * d2 - c2 * d1
    m13 = c1 * d3 - c3 * d1
    m23 = c2 * d3 - c3 * d2
    return (
        (a0 * b1 - a1 * b0) * m23
        - (a0 * b2 - a2 * b0) * m13
        + (a0 * b3 - a3 * b0) * m12
        + (a1 * b2 - a2 * b1) * m03
        - (a1 * b3 - a3 * b1) * m02
        + (a2 * b3 - a3 * b2) * m01
    )


def det3_fast(r0, r1, r2):
    """Exact integer determinant of 4x4 matrix with first row [1,1,1,1]."""
    a0, a1, a2 = r0[1] - r0[0], r0[2] - r0[0], r0[3] - r0[0]
    b0, b1, b2 = r1[1] - r1[0], r1[2] - r1[0], r1[3] - r1[0]
    c0, c1, c2 = r2[1] - r2[0], r2[2] - r2[0], r2[3] - r2[0]
    return a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)


def cut_rows(n, perm):
    """Return the n-1 upper cut indicator vectors for a linear ordering perm of 0..n-1."""
    rows = []
    for t in range(1, n):
        v = [0] * n
        for x in perm[t:]:
            v[x] = 1
        rows.append(tuple(v))
    return tuple(rows)


def cut_sign_and_range(n, perms):
    """Exact fixity sign (+1, -1, or 0) and (min_det, max_det) over all (n-1)^(n-1) cuts."""
    d = n - 1
    cuts = [cut_rows(n, p) for p in perms]
    mn = None
    mx = None
    if n == 2:
        vals = [cuts[0][0][1] - cuts[0][0][0]]
        v = vals[0]
        return (1 if v > 0 else (-1 if v < 0 else 0)), v, v
    if n == 3:
        for r0 in cuts[0]:
            a0, a1 = r0[1] - r0[0], r0[2] - r0[0]
            for r1 in cuts[1]:
                val = a0 * (r1[2] - r1[0]) - a1 * (r1[1] - r1[0])
                if mn is None or val < mn:
                    mn = val
                if mx is None or val > mx:
                    mx = val
                if mn < 0 and mx > 0:
                    return 0, mn, mx
    elif n == 4:
        for r0 in cuts[0]:
            for r1 in cuts[1]:
                for r2 in cuts[2]:
                    val = det3_fast(r0, r1, r2)
                    if mn is None or val < mn:
                        mn = val
                    if mx is None or val > mx:
                        mx = val
                    if mn < 0 and mx > 0:
                        return 0, mn, mx
    elif n == 5:
        for r0 in cuts[0]:
            for r1 in cuts[1]:
                for r2 in cuts[2]:
                    for r3 in cuts[3]:
                        val = det4_fast(r0, r1, r2, r3)
                        if mn is None or val < mn:
                            mn = val
                        if mx is None or val > mx:
                            mx = val
                        if mn < 0 and mx > 0:
                            return 0, mn, mx
    else:
        for ts in itertools.product(range(d), repeat=d):
            val = bareiss_det([[1] * n] + [list(cuts[k][ts[k]]) for k in range(d)])
            if mn is None or val < mn:
                mn = val
            if mx is None or val > mx:
                mx = val
            if mn < 0 and mx > 0:
                return 0, mn, mx
    if mx > 0 and mn >= 0:
        return 1, mn, mx
    if mn < 0 and mx <= 0:
        return -1, mn, mx
    return 0, mn, mx


def induced_config(perms, del_e, del_b):
    """Induced configuration on (E \\ {del_e}, B \\ {del_b}) relabeled to 0..n-2."""
    return tuple(
        tuple(x if x < del_e else x - 1 for x in p if x != del_e)
        for k, p in enumerate(perms)
        if k != del_b
    )


def build_Cd(m):
    """Explicit cycle-contraction counterexample family C_d with d = m + 4, n = m + 5.
    Vertices: 0=a0, 1=a1, 2=a2, 3=w0, 4..m+3=w1..wm, m+4=w_{m+1}.
    Coordinates: b1, b2, b3, g1, ..., g_{m+1}.
    """
    a0, a1, a2 = 0, 1, 2
    w = [3 + j for j in range(m + 2)]
    b1 = (a0, a1, a2) + tuple(w)
    b2 = (a2, a1) + tuple(reversed(w)) + (a0,)
    b3 = (a0, a2) + tuple(reversed(w)) + (a1,)
    gs = [
        tuple(w[r - 1 :: -1]) + (a0, a2, a1) + tuple(w[m + 1 : r - 1 : -1])
        for r in range(1, m + 2)
    ]
    return tuple([b1, b2, b3] + gs)


def canon_row(p):
    r = p[::-1]
    return p if p < r else r


def relabel_by(base, p):
    inv = [0] * len(base)
    for i, x in enumerate(base):
        inv[x] = i
    return tuple(inv[x] for x in p)


def canonical_rep(perms):
    d = len(perms)
    best = None
    for r_idx in range(d):
        for rev in (False, True):
            base = perms[r_idx][::-1] if rev else perms[r_idx]
            others = sorted(
                canon_row(relabel_by(base, perms[k])) for k in range(d) if k != r_idx
            )
            cand = tuple(others)
            if best is None or cand < best:
                best = cand
    return best


def is_formally_fixed_by_expansion(n, perms, proj_signs=None):
    """Exact decision procedure for Gioan-Sol-Subsol formal fixity by expansion."""
    d = n - 1
    if proj_signs is None:
        proj_signs = [
            [cut_sign_and_range(n - 1, induced_config(perms, ei, bk))[0] for bk in range(d)]
            for ei in range(n)
        ]
    pos = [{e: idx for idx, e in enumerate(p)} for p in perms]
    for ei in range(n):
        if not all(proj_signs[ei][k] != 0 for k in range(d)):
            continue
        for ej in range(n):
            if ej == ei:
                continue
            term_signs = set()
            for k in range(d):
                diff_sign = 1 if pos[k][ei] > pos[k][ej] else -1
                cof_sign = 1 if ((ei + k + 1) % 2 == 0) else -1
                term_signs.add(cof_sign * diff_sign * proj_signs[ei][k])
            if len(term_signs) == 1:
                return True, (ei, ej)
    return False, None


def verify_cone_and_contraction():
    """Verify Theorem 2 (cone generators, cross products, 343 contracted dets) and
    Theorem 3 (2x2 contracted dets for (a1, b1) and (a2, b3))."""
    G1 = [(-1, 1, 0), (0, -1, 0), (0, 0, -1)]
    G2 = [(0, -1, 0), (0, -1, 1), (1, -1, 0)]
    G3 = [(-1, 0, 1), (-1, 1, 0), (0, 0, 1)]

    # Unimodular change of basis U with rows G1: v = c * U => c = v * U^{-1}
    assert bareiss_det(G1) == -1
    # U^{-1} explicitly:
    Uinv = [[-1, -1, 0], [0, -1, 0], [0, 0, -1]]
    # Check G1 * Uinv == I3
    for i in range(3):
        for j in range(3):
            s = sum(G1[i][k] * Uinv[k][j] for k in range(3))
            assert s == (1 if i == j else 0)

    def to_U(v):
        return tuple(sum(v[k] * Uinv[k][j] for k in range(3)) for j in range(3))

    G1_U = [to_U(v) for v in G1]
    G2_U = [to_U(v) for v in G2]
    G3_U = [to_U(v) for v in G3]
    assert G1_U == [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    assert G2_U == [(0, 1, 0), (0, 1, -1), (-1, 0, 0)]
    assert G3_U == [(1, 1, -1), (1, 0, 0), (0, 0, -1)]

    # Check all 9 cross products w_U x v_U lie in {0, 1}^3
    cross_all = []
    for w in G3_U:
        for v in G2_U:
            cp = (
                w[1] * v[2] - w[2] * v[1],
                w[2] * v[0] - w[0] * v[2],
                w[0] * v[1] - w[1] * v[0],
            )
            assert all(x in (0, 1) for x in cp)
            cross_all.append(cp)

    # Check all 27 determinants of G1 x G2 x G3 lie in {0, 1}
    g_dets = sorted({bareiss_det([u, v, w]) for u in G1 for v in G2 for w in G3})
    assert g_dets == [0, 1]

    # Full 7-element contracted row sets R1, R2, R3
    E4 = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    R1 = [(-1, 1, 0, 0), (-1, 1, -1, 1), (-1, 0, 0, 1)] + [
        tuple(E4[3][i] - r[i] for i in range(4)) for r in E4
    ]
    R2 = [(0, -1, 1, 0), (0, -1, 0, 1), (1, -1, 0, 0)] + [
        tuple((0, -1, 0, 0)[i] + r[i] for i in range(4)) for r in E4
    ]
    R3 = [(-1, 1, 0, 0), (-1, 0, 1, 0), (0, 0, 1, -1)] + [
        tuple((-1, 0, 1, -1)[i] + r[i] for i in range(4)) for r in E4
    ]
    for R in (R1, R2, R3):
        for v in R:
            assert sum(v) == 0

    # Verify nonnegative integer cone decompositions
    for v in R1:
        v3 = v[:3]
        c = to_U(v3)
        assert all(x >= 0 for x in c)
    for v in R2:
        v3 = v[:3]
        assert v3 == (0, 0, 0) or v3 in G2
    # Check R3 in N * G3
    G3_set = {
        (0, 0, 0): (0, 0, 0),
        (-1, 0, 1): (1, 0, 0),
        (-1, 1, 0): (0, 1, 0),
        (0, 0, 1): (0, 0, 1),
        (-1, 0, 2): (1, 0, 1),
        (-1, 1, 1): (0, 1, 1),
    }
    for v in R3:
        v3 = v[:3]
        assert v3 in G3_set
        c = G3_set[v3]
        rec = tuple(sum(c[j] * G3[j][k] for j in range(3)) for k in range(3))
        assert rec == v3

    # Verify all 343 contracted 3x3 determinants lie in {0, 1, 2, 3}
    dets343 = [bareiss_det([u[:3], v[:3], w[:3]]) for u in R1 for v in R2 for w in R3]
    assert len(dets343) == 343
    assert sorted(set(dets343)) == [0, 1, 2, 3]

    # Verify 2x2 Schur-complement contracted dets for (a1, b1) and (a2, b3)
    E3 = [(1, 0), (0, 1), (0, 0)]
    B2p = sorted({(0, -1), (1, -1)} | {(r[0], r[1] - 1) for r in E3})
    B3p = sorted({(-1, 1), (-1, 0)} | {(r[0] - 1, r[1]) for r in E3})
    dets_a1b1 = sorted({bareiss_det([u, v]) for u in B2p for v in B3p})
    assert dets_a1b1 == [-1, 0]

    B1pp = sorted({(-1, 1), (-1, 0)} | {(-r[0], -r[1]) for r in E3})
    B2pp = sorted({(0, -1), (1, -1)} | {(r[0], r[1] - 1) for r in E3})
    dets_a2b3 = sorted({bareiss_det([u, v]) for u in B1pp for v in B2pp})
    assert dets_a2b3 == [0, 1]

    return {
        "det_U": -1,
        "G1_G2_G3_dets": g_dets,
        "cross_products_count": len(cross_all),
        "contracted_343_values": sorted(set(dets343)),
        "contracted_343_counts": dict(sorted(Counter(dets343).items())),
        "a1b1_2x2_values": dets_a1b1,
        "a2b3_2x2_values": dets_a2b3,
    }


def verify_Cd_family():
    """Verify C_d directly for d=4,5 (exhaustive cuts), witness cuts for d=4..12,
    and analytical extreme-peeling certificates for all non-fixed projections d=4..10."""
    direct_cuts = {}
    for m in (0, 1):
        d = m + 4
        n = d + 1
        perms = build_Cd(m)
        cuts = [cut_rows(n, p) for p in perms]
        counts = Counter()
        for ts in itertools.product(range(d), repeat=d):
            val = bareiss_det([[1] * n] + [list(cuts[k][ts[k]]) for k in range(d)])
            counts[val] += 1
        assert sorted(counts.keys()) == [0, 1, 2, 3]
        direct_cuts[f"d={d}"] = {
            "total_cuts": d ** d,
            "nonzero_cuts": sum(v for k, v in counts.items() if k != 0),
            "distribution": {str(k): v for k, v in sorted(counts.items())},
        }

    # Explicit +1 witness cut for d = 4..12
    witnesses = {}
    for m in range(9):
        d = m + 4
        n = d + 1
        perms = build_Cd(m)
        ts = [1, 2, n - 1] + [r + 3 for r in range(1, m + 2)]
        M = [[1] * n] + [
            [1 if x in perms[k][ts[k] :] else 0 for x in range(n)] for k in range(d)
        ]
        det_val = bareiss_det(M)
        assert det_val == 1
        witnesses[f"d={d}"] = {"cut_indices_1based": ts, "det": det_val}

    # Verify analytical extreme-peeling certificates for all d^2 - d - 2 non-fixed projections, d=4..10
    def del_eb(rd, e, bn):
        return {k: tuple(x for x in p if x != e) for k, p in rd.items() if k != bn}

    def has_dup_or_rev(rd):
        seen = {}
        for k, p in rd.items():
            cp = min(p, p[::-1])
            if cp in seen:
                return (seen[cp], k)
            seen[cp] = k
        return None

    peeling_summary = {}
    for m in range(7):  # d = 4..10
        d = m + 4
        n = d + 1
        perms = build_Cd(m)
        bnames = ["b1", "b2", "b3"] + [f"g{r}" for r in range(1, m + 2)]
        rows_all = {bnames[i]: perms[i] for i in range(d)}
        a0, a1, a2 = 0, 1, 2
        w = [3 + j for j in range(m + 2)]
        exp_fixed = set()
        for bn, p in rows_all.items():
            exp_fixed.add((p[0], bn))
            exp_fixed.add((p[-1], bn))
        exp_fixed.add((a1, "b1"))
        exp_fixed.add((a2, "b3"))
        assert len(exp_fixed) == 2 * d + 2

        def peel_seq(rd, seq):
            for e, bn in seq:
                p = rd[bn]
                assert p[0] == e or p[-1] == e
                rd = del_eb(rd, e, bn)
            return rd

        certified_nonfixed = 0
        for v in range(n):
            for bn in bnames:
                if (v, bn) in exp_fixed:
                    continue
                rd = del_eb(rows_all, v, bn)
                if v in w[1 : m + 1]:
                    assert has_dup_or_rev(rd) is not None
                elif v == w[0] and bn.startswith("g"):
                    rd = peel_seq(rd, [(w[m + 1], "b1"), (a0, "b3")])
                    assert has_dup_or_rev(rd) is not None
                elif v == w[m + 1] and bn.startswith("g"):
                    rd = peel_seq(rd, [(a2, "b2"), (a1, "b3")])
                    assert has_dup_or_rev(rd) is not None
                elif v in (a0, a1, a2) and bn.startswith("g"):
                    r = int(bn[1:])
                    seq = [(w[j], f"g{j}") for j in range(1, r)] + [
                        (w[j], f"g{j + 1}") for j in range(m, r - 1, -1)
                    ]
                    rd = peel_seq(rd, seq)
                    if v == a0:
                        rd = peel_seq(rd, [(a2, "b2")])
                    elif v == a1:
                        rd = peel_seq(rd, [(a0, "b1")])
                    else:
                        rd = peel_seq(rd, [(a1, "b3")])
                    assert has_dup_or_rev(rd) is not None
                else:
                    seq = [(w[j], f"g{j}") for j in range(m, 0, -1)]
                    rd = peel_seq(rd, seq)
                    gm1 = f"g{m + 1}"
                    extra = {
                        (a1, "b2"): [(w[m + 1], gm1)],
                        (a2, "b1"): [(w[0], gm1)],
                        (w[0], "b1"): [(a0, "b3")],
                        (w[0], "b2"): [(w[m + 1], "b1")],
                        (w[0], "b3"): [(a0, "b1")],
                        (w[m + 1], "b2"): [(a0, "b3")],
                        (w[m + 1], "b3"): [(a0, "b2")],
                    }
                    rd = peel_seq(rd, extra[(v, bn)])
                    assert has_dup_or_rev(rd) is not None
                certified_nonfixed += 1
        assert certified_nonfixed == d * (d + 1) - (2 * d + 2)
        peeling_summary[f"d={d}"] = {
            "total_projections": d * (d + 1),
            "fixed_projections": 2 * d + 2,
            "certified_nonfixed_projections": certified_nonfixed,
        }

    # Verify exact adjacent-gap multilinear expansion identity over Q for C_4!
    perms4 = build_Cd(0)
    cuts4 = [cut_rows(5, p) for p in perms4]
    gap_vals = [
        [Fraction(3, 2), Fraction(5, 3), Fraction(7, 5), Fraction(11, 7)],
        [Fraction(2, 3), Fraction(4, 5), Fraction(6, 7), Fraction(8, 9)],
        [Fraction(5, 2), Fraction(3, 4), Fraction(7, 3), Fraction(2, 5)],
        [Fraction(1, 2), Fraction(3, 5), Fraction(4, 7), Fraction(9, 4)],
    ]
    mat_Q = [[Fraction(1)] * 5]
    for k, p in enumerate(perms4):
        row = [Fraction(0)] * 5
        acc = Fraction(0)
        for idx, x in enumerate(p):
            if idx > 0:
                acc += gap_vals[k][idx - 1]
            row[x] = acc
        mat_Q.append(row)
    lhs_Q = bareiss_det_frac(mat_Q)
    rhs_Q = Fraction(0)
    for ts in itertools.product(range(4), repeat=4):
        c = det4_fast(cuts4[0][ts[0]], cuts4[1][ts[1]], cuts4[2][ts[2]], cuts4[3][ts[3]])
        if c != 0:
            prod = Fraction(c)
            for k in range(4):
                prod *= gap_vals[k][ts[k]]
            rhs_Q += prod
    assert lhs_Q == rhs_Q and lhs_Q > 0

    return {
        "direct_cuts": direct_cuts,
        "witnesses": witnesses,
        "peeling_summary": peeling_summary,
        "C4_multilinear_exact_Q": str(lhs_Q),
    }


def verify_low_dim_and_d4_census():
    """Exact-integer exhaustive classification for d=1, 2, 3, 4 (n=2, 3, 4, 5)."""
    # d = 1, 2, 3
    low_dims = {}
    for n in (2, 3, 4):
        d = n - 1
        id_p = tuple(range(n))
        undir = sorted({canon_row(p) for p in itertools.permutations(range(n))})
        cls = sorted(
            {
                canonical_rep((id_p,) + comb)
                for comb in itertools.combinations_with_replacement(undir, d - 1)
            }
        )
        n_fixed = 0
        n_exp = 0
        for c in cls:
            perms = (id_p,) + c
            s, _, _ = cut_sign_and_range(n, perms)
            if s != 0:
                n_fixed += 1
                if d == 1:
                    n_exp += 1
                else:
                    ok, _ = is_formally_fixed_by_expansion(n, perms)
                    if ok:
                        n_exp += 1
        low_dims[f"d={d}"] = {
            "n": n,
            "equivalence_classes": len(cls),
            "fixed_classes": n_fixed,
            "expansion_fixed_classes": n_exp,
            "conjecture2_counterexamples": n_fixed - n_exp,
        }
    assert low_dims["d=1"]["equivalence_classes"] == 1
    assert low_dims["d=2"]["equivalence_classes"] == 2
    assert low_dims["d=2"]["fixed_classes"] == 1
    assert low_dims["d=3"]["equivalence_classes"] == 21
    assert low_dims["d=3"]["fixed_classes"] == 4
    assert low_dims["d=3"]["expansion_fixed_classes"] == 4

    # d = 4 (n = 5): ALL 5097 equivalence classes with 100% exact integer arithmetic!
    id5 = (0, 1, 2, 3, 4)
    undir5 = sorted({canon_row(p) for p in itertools.permutations(range(5))})
    assert len(undir5) == 60
    classes5 = sorted(
        {
            canonical_rep((id5, p1, p2, p3))
            for p1, p2, p3 in itertools.combinations_with_replacement(undir5, 3)
        }
    )
    assert len(classes5) == 5097

    cache4 = {}

    def fixed4_exact(perms4):
        if perms4 in cache4:
            return cache4[perms4]
        s, _, _ = cut_sign_and_range(4, perms4)
        cache4[perms4] = s
        return s

    fixed_count = 0
    exp_fixed_count = 0
    all4_fixed_count = 0
    totproj_hist = Counter()
    maxdet_hist = Counter()
    maxv_hist = Counter()
    min_proj_classes = []
    nonfixed_all_ext_fixed = []

    for c in classes5:
        perms = (id5,) + c
        s, mn, mx = cut_sign_and_range(5, perms)
        mat = [
            [fixed4_exact(induced_config(perms, ei, bk)) for bk in range(4)]
            for ei in range(5)
        ]
        if s != 0:
            fixed_count += 1
            has_all4 = any(all(mat[ei][bk] != 0 for bk in range(4)) for ei in range(5))
            exp_ok, _ = is_formally_fixed_by_expansion(5, perms, proj_signs=mat)
            if has_all4:
                all4_fixed_count += 1
            if exp_ok:
                exp_fixed_count += 1
            assert has_all4 == exp_ok
            tot_p = sum(1 for row in mat for x in row if x != 0)
            max_v = max(sum(1 for x in row if x != 0) for row in mat)
            max_d = max(abs(mn), abs(mx))
            totproj_hist[tot_p] += 1
            maxdet_hist[max_d] += 1
            maxv_hist[max_v] += 1
            if tot_p == 10:
                min_proj_classes.append(c)
        else:
            ext_fail = any(
                mat[perms[bk][0]][bk] == 0 or mat[perms[bk][-1]][bk] == 0
                for bk in range(4)
            )
            if not ext_fail:
                nonfixed_all_ext_fixed.append(c)

    assert fixed_count == 36
    assert exp_fixed_count == 19
    assert all4_fixed_count == 19
    assert len(min_proj_classes) == 1
    assert canonical_rep(build_Cd(0)) == min_proj_classes[0]
    assert len(nonfixed_all_ext_fixed) == 5

    # Explicit verification of N_4 (first of the 5 extreme-criterion counterexamples)
    N4 = (
        (0, 1, 2, 3, 4),
        (0, 2, 4, 3, 1),
        (2, 0, 1, 4, 3),
        (3, 2, 0, 1, 4),
    )
    assert canonical_rep(N4) in nonfixed_all_ext_fixed
    cutsN4 = [cut_rows(5, p) for p in N4]
    n4_counts = Counter()
    for ts in itertools.product(range(4), repeat=4):
        val = det4_fast(
            cutsN4[0][ts[0]], cutsN4[1][ts[1]], cutsN4[2][ts[2]], cutsN4[3][ts[3]]
        )
        n4_counts[val] += 1
    assert n4_counts[1] == 1
    assert n4_counts[-1] + n4_counts[-2] == 136
    # Verify all 8 extreme projections of N4 are fixed
    for bk, p in enumerate(N4):
        for e in (p[0], p[-1]):
            assert fixed4_exact(induced_config(N4, e, bk)) != 0
    # Explicit integer realizations of N4 with det = +2128 and det = -322
    X_pos = [
        [1, 1, 1, 1, 1],
        [0, 1, 2, 12, 13],
        [0, 13, 1, 12, 2],
        [1, 11, 0, 13, 12],
        [11, 12, 1, 0, 13],
    ]
    X_neg = [
        [1, 1, 1, 1, 1],
        [0, 2, 3, 4, 5],
        [0, 5, 1, 4, 3],
        [1, 2, 0, 5, 4],
        [3, 4, 2, 0, 5],
    ]
    for X, expected_det in ((X_pos, 2128), (X_neg, -322)):
        for k, p in enumerate(N4):
            row = X[k + 1]
            for i in range(4):
                assert row[p[i]] < row[p[i + 1]]
        assert bareiss_det(X) == expected_det

    return {
        "low_dims": low_dims,
        "d4_census": {
            "equivalence_classes": len(classes5),
            "fixed_classes": fixed_count,
            "nonfixed_classes": len(classes5) - fixed_count,
            "expansion_fixed_classes": exp_fixed_count,
            "all4_proj_fixed_classes": all4_fixed_count,
            "conjecture2_counterexamples": fixed_count - exp_fixed_count,
            "tot_fixed_proj_histogram": {str(k): v for k, v in sorted(totproj_hist.items())},
            "max_fixed_proj_per_vertex_histogram": {
                str(k): v for k, v in sorted(maxv_hist.items())
            },
            "max_abs_cut_det_histogram": {str(k): v for k, v in sorted(maxdet_hist.items())},
            "unique_min_10_proj_class": [list(r) for r in min_proj_classes[0]],
            "C4_matches_unique_min_10": True,
            "nonfixed_all_extreme_fixed_classes": len(nonfixed_all_ext_fixed),
            "N4_cut_det_distribution": {str(k): v for k, v in sorted(n4_counts.items())},
            "N4_det_pos": 2128,
            "N4_det_neg": -322,
        },
    }


def check_ast_zero_float(path):
    """Return (float_literals, float_calls, float_imports) for AST audit."""
    tree = ast.parse(Path(path).read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    float_imports = 0
    banned_modules = {"numpy", "scipy", "mpmath", "cmath", "statistics", "math"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_modules:
                float_imports += 1
    return (float_lits, float_calls, float_imports)


def main():
    ast_counts = check_ast_zero_float(__file__)
    assert ast_counts == (0, 0, 0), f"AST zero-float violation: {ast_counts}"

    cone_res = verify_cone_and_contraction()
    cd_res = verify_Cd_family()
    census_res = verify_low_dim_and_d4_census()

    results = {
        "ast_zero_float": list(ast_counts),
        "cone_and_contraction": cone_res,
        "Cd_family": cd_res,
        "census": census_res,
    }
    out_path = Path(__file__).resolve().parent / "results.json"
    out_path.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("AST_ZERO_FLOAT:", ast_counts)
    print("CONTRACTED_343_VALUES:", cone_res["contracted_343_values"])
    print("D4_CENSUS:", census_res["d4_census"]["equivalence_classes"], "total,",
          census_res["d4_census"]["fixed_classes"], "fixed,",
          census_res["d4_census"]["expansion_fixed_classes"], "exp_fixed,",
          census_res["d4_census"]["conjecture2_counterexamples"], "conj2_ce,",
          census_res["d4_census"]["nonfixed_all_extreme_fixed_classes"], "nonfixed_ext_ce")
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
