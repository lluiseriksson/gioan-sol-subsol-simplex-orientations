#!/usr/bin/env python3
"""Parse real table cells and key invariants from paper/main.tex and verify
exact parity against verify/results.json, plus zero banned dashes and author gate.
"""

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEX_PATH = ROOT / "paper" / "main.tex"
RES_PATH = ROOT / "verify" / "results.json"


def main():
    tex = TEX_PATH.read_text(encoding="utf-8")
    res = json.loads(RES_PATH.read_text(encoding="utf-8"))

    # 1. Author branding gate: exact ASCII "Lluis Eriksson", zero accented Lluís
    assert r"\author{Lluis Eriksson}" in tex, "Canonical author missing!"
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu\'{\i}s" not in tex, "Accented author found!"

    # 2. Zero banned Unicode dashes or TeX double/triple dashes in prose
    assert "\u2013" not in tex and "\u2014" not in tex, "Unicode en/em dash found!"
    # Strip command-line flags like --wfail, --check, --fresh inside \texttt{...}
    stripped = re.sub(r"\\texttt\{[^}]*\}", "", tex)
    assert "--" not in stripped, "TeX double/triple dash found in prose!"

    # 3. Parse Table 1 (tab:dim-summary) rows directly from LaTeX
    m1 = re.search(r"\\label\{tab:dim-summary\}(.*?)\\end\{table\}", tex, re.S)
    assert m1, "Table tab:dim-summary not found!"
    rows_t1 = {}
    for line in m1.group(1).splitlines():
        m = re.match(r"^\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*\\\\", line)
        if m:
            vals = [int(x) for x in m.groups()]
            rows_t1[vals[0]] = vals
    assert set(rows_t1.keys()) == {1, 2, 3, 4}, f"Unexpected Table 1 dimensions: {rows_t1}"
    low = res["census"]["low_dims"]
    for d in (1, 2, 3):
        info = low[f"d={d}"]
        expected = [
            d,
            info["n"],
            info["equivalence_classes"],
            info["fixed_classes"],
            info["equivalence_classes"] - info["fixed_classes"],
            info["expansion_fixed_classes"],
            info["conjecture2_counterexamples"],
        ]
        assert rows_t1[d] == expected, f"Table 1 mismatch for d={d}: {rows_t1[d]} != {expected}"
    c4 = res["census"]["d4_census"]
    expected_d4 = [
        4,
        5,
        c4["equivalence_classes"],
        c4["fixed_classes"],
        c4["nonfixed_classes"],
        c4["expansion_fixed_classes"],
        c4["conjecture2_counterexamples"],
    ]
    assert rows_t1[4] == expected_d4, f"Table 1 mismatch for d=4: {rows_t1[4]} != {expected_d4}"

    # 4. Parse Table 2 (tab:d4-hist) histogram cells directly from LaTeX
    m2 = re.search(r"\\label\{tab:d4-hist\}(.*?)\\end\{table\}", tex, re.S)
    assert m2, "Table tab:d4-hist not found!"
    t2_body = m2.group(1)

    def parse_kv_pairs(line):
        return {k: int(v) for k, v in re.findall(r"(-?\d+):(\d+)", line)}

    found_checks = 0
    for line in t2_body.splitlines():
        if "by total fixed projections" in line:
            assert parse_kv_pairs(line) == c4["tot_fixed_proj_histogram"]
            found_checks += 1
        elif "by max fixed projections at a single vertex" in line:
            assert parse_kv_pairs(line) == c4["max_fixed_proj_per_vertex_histogram"]
            found_checks += 1
        elif r"by $\max_t |c_{\C}(t)|$" in line:
            assert parse_kv_pairs(line) == c4["max_abs_cut_det_histogram"]
            found_checks += 1
        elif "Direct cut-determinant counts for $\\C_4$" in line:
            assert parse_kv_pairs(line) == res["Cd_family"]["direct_cuts"]["d=4"]["distribution"]
            found_checks += 1
        elif "Direct cut-determinant counts for $\\C_5$" in line:
            assert parse_kv_pairs(line) == res["Cd_family"]["direct_cuts"]["d=5"]["distribution"]
            found_checks += 1
        elif "Direct cut-determinant counts for $\\Nd$" in line:
            assert parse_kv_pairs(line) == c4["N4_cut_det_distribution"]
            found_checks += 1
    assert found_checks == 6, f"Expected 6 histogram rows in Table 2, matched {found_checks}"

    # 5. Verify Lean theorem table lists all 16 theorems verbatim matching AuditAxioms.lean
    audit_txt = (ROOT / "lean" / "AuditAxioms.lean").read_text(encoding="utf-8")
    audited = re.findall(r"#print axioms SimplexOrientations\.([A-Za-z0-9_]+)", audit_txt)
    assert len(audited) == 16
    for thm in audited:
        escaped = thm.replace("_", r"\_")
        assert escaped in tex, f"Lean theorem {thm} missing from Table 4 in paper/main.tex!"

    # 6. Verify non-ASCII check (paper/main.tex should be pure ASCII)
    non_ascii = [(i + 1, ch) for i, ch in enumerate(tex) if ord(ch) >= 128]
    assert not non_ascii, f"Non-ASCII characters found in paper/main.tex: {non_ascii[:5]}"

    print("TEX_PARITY_ALL_PASS (Table 1: 4/4 rows, Table 2: 6/6 distributions, Lean: 16/16 theorems)")


if __name__ == "__main__":
    main()
