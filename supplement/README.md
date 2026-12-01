# Reproducible supplement — Research Preview, not peer reviewed

This standalone supplement includes the three seed checkers, prior cross-model audit, secondary results, the Phase 6 Lean project, recorded build/replay logs and exact correspondence. See `registry/LEAN_CORRESPONDENCE.md` for limits; exact class/exponent, full centre, code results, census, Theorem R and weighted 27/8 refinement are not separately certified. Historical documents describe their original session and are superseded by the current registries for validation status. The raw cross-program coordination note and mixed input list are omitted from this public distribution; the group-specific notes remain. No other research project is included.

## Reproduce

```
sha256sum -c SHA256SUMS
./reproduce.sh
```

Python 3 without `-O` is required. The script runs the three lightweight exact seed verifiers and compares with the recorded output. For Lean, see `formalization/README.md` (network access, Git and Elan needed). The script does not invoke GAP, PARI/GP, brute-force or the census. Their original reports and logs are preserved under `audit_opus/`; optional heavyweight commands are described there. The corrected secondary dossier and coordination notes qualify the historical census (five parameters only) and Theorem R (trace-linear mechanism only).

Build the supplement with `pdflatex -halt-on-error supplement.tex` twice. Original `certificate/SHA256SUMS` remains valid for the unchanged certificate directory; `formalization/PHASE6_ORIGINAL_SHA256SUMS.txt` refers to the source campaign, not this selected public distribution. Use the active `SHA256SUMS` here. Licensing and notices are included. No human peer review or actual publication.
