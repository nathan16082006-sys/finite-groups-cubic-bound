# Companion upper bound: source provenance

Source: supplied archive math-claude-affectionate-carson-hs2gw2(1).zip, campaigns/2026-11-30_phase5A_manuscript.

SHA-256 of companion TeX and registry (as supplied):

```
828d7a860a6ce0fd1c68995cf5473b8402222d0397d492d7fb758ba8f53aec66  manuscript/main.tex
cbed048b4df2ad33bffc1dfda87c2bacbb17eccbb0f6f6423708bfd5e6b6f776  docs/THEOREM_REGISTRY.md
c2564788b694ebee2f7dadc5662b2bb74754119d93373a340a074e752f8af9b0  lean/Phase4A/Theory.lean
```

Relevant rows of companion registry (verbatim; H = written, C = computer, L = Lean as documented in that archive):

| ID | Statement | Manuscript | H | C | L | Lean declarations | Origin | Depends on | Notes |
| R10 | Theorem A: \|G\| <= (3k+1)\|T(S)\| <= 9k^3+2k+1 | Thm A | yes | sanity | yes | cubic\_bound\_T; universal\_cubic; bound\_of\_boundary; collision\_lower | Phase 3B audit (GPT): collision-count proof | R01, R02, R05, R06 |  |
| R12 | N(k) <= 9k^3+2k+1; every LMPFS in a group of order n has >= (n/12)^(1/3) elements | Cor 3.2 | yes | no | partial | universal\_cubic | Phase 3B / Phase 5A | R10 | Lean gives the first statement |

The present manuscript reproduces the mathematical upper-bound proof with attribution. No new Lean execution, weighted-bound audit, or census was performed. The coordination log of 19:23 reports verify_theory.py success, while GAP entries rely on saved data.

Phase 6 imports Phase4A.Theory and proves Asymp.upper_bound, N_le and limsup_N_le (constant 9). The five Phase4A source files were compared against the separately supplied Part I expertise archive; see release integrity log. The weighted Theorem B (27/8 leading coefficient) remains a written proof, not a formal result. No second article or small-order enumeration is included.
