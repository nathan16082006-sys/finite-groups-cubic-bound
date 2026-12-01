# Phase 6 Lean formalisation — reproducibility

This directory contains unchanged source code, pinned Lake configuration, tests and logs from the supplied Claude Opus Phase 6 campaign, plus this public guide. The copied Phase4A modules are the dependencies of the upper bound, not a merger of the two papers. The original certification document and correspondence are historical; this guide corrects the phrase “independent replay” to mean a separate execution with the **same Lean kernel**. The nanoda attempt did not finish. See `../registry/LEAN_CORRESPONDENCE.md` for the precise scope.

## Build

Install Git and Elan; network access to the pinned dependencies is required. From this directory:

```sh
cd lean
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get
lake build
lake env lean ../tests/Statements.lean
lake env lean ../tests/NegativeControls.lean
```

`lean-toolchain`: Lean 4.19.0 (6caaee842e94); Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Check the resolved revisions against the supplied `lake-manifest.json`; do not silently upgrade. `logs/build.log` and `logs/repro_from_archive.log` report successful builds. `logs/statements.log` contains printed declarations and `logs/negative_controls.log` records sanity controls. The 43 axiom checks in `Asymp/AxiomCheck.lean` are part of the build.

## Separate same-kernel replay

Obtain lean4checker from https://github.com/leanprover/lean4checker at tag `v4.19.0` (commit `e11f65c651edd58d68ba260015d2bfde5102cd7f`), build it in its own checkout with `lake build`, and set CHECKER to the absolute path of the executable. From `formalization/lean`:

```sh
# Run one module at a time; stop on failure.
set -e
for m in Phase4A.Theory Phase4A.Refined Phase4A.SmallBounds Phase4A.Witness \
 Asymp.Cap Asymp.CentralExt Asymp.ExplicitGroup Asymp.Trace Asymp.Criterion \
 Asymp.Extension Asymp.GF2Poly Asymp.GF2Field \
 Asymp.Seeds.Seed14AData Asymp.Seeds.Seed14BData Asymp.Seeds.Seed16Data \
 Asymp.Seeds.Seed14A Asymp.Seeds.Seed14B Asymp.Seeds.Seed16 Asymp.Main Asymp.AxiomCheck; do
  lake env "$CHECKER" "$m"
done
lake env "$CHECKER" Asymp
```

The archived root replay first exited 137 and succeeded separately. A separately implemented type checker has not completed. No local Lean execution in the editorial release.

## Optional certificate regeneration

From `formalization/`, use a fresh output directory (do not overwrite the supplied source files):

```sh
mkdir -p regenerated
python3 -I scripts/gen_certs.py regenerated
for f in regenerated/*Data.lean; do cmp "$f" "lean/Asymp/Seeds/$(basename "$f")"; done
cmp regenerated/certificates.json scripts/certificates.json
```

The generator is not trusted by the theorem. Verified arithmetic plus the Frobenius–Bézout identities and `decide +kernel` establish the seed conditions. No census or heavy search is needed. The phase6 original SHA file describes the original full campaign; verify the active supplement manifest instead. Exact class, exponent and full centre remain outside the exported theorem statements, as do the code theorem and secondary results.

## Release checks (editorial session)

`RELEASE_SOURCE_CHECKS.log` records byte comparisons with the Phase 6 sources, logs and companion dependencies; `RELEASE_REGENERATION.log` records the successful byte-identical regeneration of all seed data and JSON. `../evidence/public_python_replay.log` records the successful three-verifier replay. None of these replaces a Lean run.
