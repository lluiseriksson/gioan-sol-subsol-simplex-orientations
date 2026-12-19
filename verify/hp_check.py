#!/usr/bin/env python3
"""Independent 50-digit mpmath high-precision verification for the resolution of
Gioan, Sol, and Subsol (2016, arXiv:1602.01641) Conjectures 1 and 2.
"""

import itertools
import json
import sys
from pathlib import Path

import mpmath as mp

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_zero_float as vzf  # noqa: E402


def mp_det(mat):
    """50-digit mpmath determinant."""
    return mp.det(mp.matrix(mat))


def realize_from_gaps_mp(perms, gaps):
    """Build (d+1)x(d+1) mpmath matrix from adjacent positive gap table."""
    d = len(perms)
    n = d + 1
    rows = [[mp.mpf(1)] * n]
    for k, p in enumerate(perms):
        row = [mp.mpf(0)] * n
        acc = mp.mpf(0)
        for idx, x in enumerate(p):
            if idx > 0:
                acc += gaps[k][idx - 1]
            row[x] = acc
        rows.append(row)
    return rows


def main():
    mp.mp.dps = 50
    tol = mp.mpf("1e-42")

    # 1. Cross-check adjacent-gap multilinear expansion on C_4 with irrational 50-digit gaps
    perms4 = vzf.build_Cd(0)
    cuts4 = [vzf.cut_rows(5, p) for p in perms4]
    gaps4 = [
        [mp.sqrt(2), mp.pi / 3, mp.e / 4, mp.log(3)],
        [mp.sqrt(3), mp.sqrt(5) / 2, mp.mpf("1.17"), mp.mpf("2.31")],
        [mp.mpf("0.73"), mp.sqrt(7), mp.mpf("1.41"), mp.mpf("0.59")],
        [mp.mpf("1.91"), mp.mpf("0.47"), mp.sqrt(11) / 3, mp.mpf("1.23")],
    ]
    mat4 = realize_from_gaps_mp(perms4, gaps4)
    lhs4 = mp_det(mat4)
    rhs4 = mp.mpf(0)
    for ts in itertools.product(range(4), repeat=4):
        c = vzf.det4_fast(
            cuts4[0][ts[0]], cuts4[1][ts[1]], cuts4[2][ts[2]], cuts4[3][ts[3]]
        )
        if c != 0:
            term = mp.mpf(c)
            for k in range(4):
                term *= gaps4[k][ts[k]]
            rhs4 += term
    rel_err4 = abs(lhs4 - rhs4) / abs(lhs4)
    assert lhs4 > 0, f"Expected positive det for C_4, got {lhs4}"
    assert rel_err4 < tol, f"Multilinear mismatch: rel_err={rel_err4}"

    # 2. Verify strict positivity of det(M_{C_d}) at 50-digit irrational and extreme-gap realizations for d=4..8
    cd_hp_checks = {}
    for m in range(5):  # d = 4..8
        d = m + 4
        perms = vzf.build_Cd(m)
        # Irrational quasi-random gaps
        gaps_irr = [
            [mp.sqrt(mp.mpf(2 + 7 * k + 3 * t)) / mp.mpf(k + 2) for t in range(d)]
            for k in range(d)
        ]
        det_irr = mp_det(realize_from_gaps_mp(perms, gaps_irr))
        assert det_irr > 0, f"C_{d} irrational realization not positive: {det_irr}"
        # Extreme-gap witness matching cut ts = [1, 2, d, 4, ..., m+4] (0-based [0, 1, d-1, 3, ..., m+3])
        ts0 = [0, 1, d - 1] + [r + 2 for r in range(1, m + 2)]
        M_big = mp.mpf("1000")
        gaps_ext = [
            [M_big if t == ts0[k] else mp.mpf(1) for t in range(d)] for k in range(d)
        ]
        det_ext = mp_det(realize_from_gaps_mp(perms, gaps_ext))
        assert det_ext > M_big ** d * mp.mpf("0.9"), f"C_{d} extreme witness too small: {det_ext}"
        cd_hp_checks[f"d={d}"] = {
            "det_irrational_50dps": mp.nstr(det_irr, 25),
            "det_extreme_ratio_to_M_d": mp.nstr(det_ext / (M_big ** d), 20),
        }

    # 3. Verify N_4 (non-fixed with all 8 extreme projections fixed) at 50 digits and locate singular root lambda*
    X_pos = mp.matrix([
        [1, 1, 1, 1, 1],
        [0, 1, 2, 12, 13],
        [0, 13, 1, 12, 2],
        [1, 11, 0, 13, 12],
        [11, 12, 1, 0, 13],
    ])
    X_neg = mp.matrix([
        [1, 1, 1, 1, 1],
        [0, 2, 3, 4, 5],
        [0, 5, 1, 4, 3],
        [1, 2, 0, 5, 4],
        [3, 4, 2, 0, 5],
    ])
    d_pos = mp.det(X_pos)
    d_neg = mp.det(X_neg)
    assert abs(d_pos - 2128) < tol
    assert abs(d_neg - (-322)) < tol

    def f_lam(lam):
        return mp.det((1 - lam) * X_pos + lam * X_neg)

    # Bisect to 50 digits
    lo, hi = mp.mpf(0), mp.mpf(1)
    for _ in range(180):
        mid = (lo + hi) / 2
        if f_lam(mid) > 0:
            lo = mid
        else:
            hi = mid
    lam_star = (lo + hi) / 2
    res_star = abs(f_lam(lam_star))
    assert res_star < mp.mpf("1e-40"), f"Singular residual too large: {res_star}"
    # Verify X_star strictly satisfies all 4 linear orderings of N_4
    X_star = (1 - lam_star) * X_pos + lam_star * X_neg
    N4 = (
        (0, 1, 2, 3, 4),
        (0, 2, 4, 3, 1),
        (2, 0, 1, 4, 3),
        (3, 2, 0, 1, 4),
    )
    min_gap = mp.mpf("1e9")
    for k, p in enumerate(N4):
        for i in range(4):
            g = X_star[k + 1, p[i + 1]] - X_star[k + 1, p[i]]
            assert g > mp.mpf("1e-2"), f"Ordering gap too small: {g}"
            if g < min_gap:
                min_gap = g

    out = {
        "dps": 50,
        "C4_multilinear_rel_err": mp.nstr(rel_err4, 10),
        "Cd_hp_checks": cd_hp_checks,
        "N4_det_pos": mp.nstr(d_pos, 20),
        "N4_det_neg": mp.nstr(d_neg, 20),
        "N4_singular_lambda_star": mp.nstr(lam_star, 40),
        "N4_singular_residual": mp.nstr(res_star, 10),
        "N4_singular_min_ordering_gap": mp.nstr(min_gap, 15),
    }
    out_path = Path(__file__).resolve().parent / "hp_results.json"
    out_path.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("C4_MULTILINEAR_REL_ERR:", mp.nstr(rel_err4, 6))
    print("N4_SINGULAR_LAMBDA_STAR:", mp.nstr(lam_star, 30))
    print("N4_SINGULAR_RESIDUAL:", mp.nstr(res_star, 6))
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
