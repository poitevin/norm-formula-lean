# Norm formula organization review

## Paper and optional results

The default target `NormFormula` imports the main proof chain and the
quantitative isomorphisms. `NormFormulaMiscellanea` imports the paper and
adds independent arguments and earlier formulations. The [reading guide](README.md#optional-miscellanea)
pairs those arguments with the corresponding parts of the paper.

| Measure | Before separation | Paper | Additional material |
| --- | ---: | ---: | ---: |
| Library modules | 237 | 182 | 84 |
| Physical lines | 47,507 | 34,546 | 13,231 |
| Internal import edges | 422 | 315 | 93 |
| Direct imports in the root | 5 | 2 | 10 |
| Modules outside their root's import closure | 0 | 0 | 0 |

Of the original files, 55 moved entirely to the optional library. Another
29 contained both shared ingredients and independent results. Splitting
those files accounts for the extra modules across both libraries. The count
of internal edges excludes imports from the optional library into the paper
library. Root files, scripts and dependencies are excluded from source totals.

Run `python3 scripts/organization_metrics.py` to check coverage and import
direction. `bash scripts/verify_formalization.sh` checks the paper by
itself. Add `--with-miscellanea` to build both and audit all optional
declarations. The kernel audit of the paper checks the actual imported
modules, including transitive imports.

## November 2026 organization review

The November 27, 2026 cleanup uses the same structural measures as the
Baernstein organization pilot. The first pass reduced the public import
inventory to five terminal imports and added a reading route. The second
pass split the three largest modules into mathematical layers while keeping
their original import paths available. Declaration and proof text was moved
without rewriting the mathematical arguments.

### Structural comparison

The historical measurements below cover the original combined library.
Physical lines include comments and blank lines.
Internal edges count explicit imports between library modules.

| Measure | Original | After umbrella cleanup | After module split |
| --- | ---: | ---: | ---: |
| Library modules | 216 | 216 | 237 |
| Library physical lines | 47,029 | 47,029 | 47,507 |
| Internal import edges | 401 | 401 | 422 |
| Umbrella direct imports | 214 | 5 | 5 |
| Redundant direct umbrella imports | 209 | 0 | 0 |
| Library modules reachable from umbrella | 216 | 216 | 237 |
| Largest module | 3,175 lines | 3,175 | 929 |

`ModelTheory.AdditionalPaperClaims` exposes the principal theorem chain and
the remaining examples. `ModelTheory.L2Isomorphisms` supplies the quantitative
geometry. Three further imports retain the supporting norm-predicate model,
auxiliary-Hilbert sentences, and legacy conditional presentation. Together
they exposed exactly the original local and direct external import closure
after the first pass. The split retains those imports and adds 21 supporting
modules. Individual modules remain available for focused imports. The split adds
module headers, namespace contexts, and compatibility imports, increasing
physical lines by 478. No argument is shortened by this change. The largest
remaining file is `ContinuousLogic.RationalTarskiVaught` at 929 lines.

### The three module boundaries

| Original module | Original lines | Supporting modules | Largest new module |
| --- | ---: | ---: | --- |
| `LocalTypeNIP` | 3,175 | 8 | `LocalTypeNIP.Fusion`, 630 lines |
| `XHilbertBallCoherence` | 2,202 | 5 | `XHilbertBallCoherence.AdditiveLaws`, 548 lines |
| `XHilbertBallDirectedUnion` | 2,867 | 8 | `XHilbertBallDirectedUnion.AuxiliaryHilbert`, 610 lines |

Each original file is now a compatibility import with a map of the complete
supporting sequence. Namespaces and public import paths are retained. Each
topic module imports the preceding layer, so a reader can follow the
construction in order or import an earlier layer on its own.

* `LocalTypeNIP`: `Basic` → `ThresholdConvergence` → `PrefixDecisions` →
  `RejectedExtensions` → `FiniteSubstems` → `Fusion` → `BFT` → `Criterion`.
  Prefix selection and fusion are separated from the analytic subsequence
  argument and the final formula-level criterion.
* `XHilbertBallCoherence`: `Inclusions` → `Operations` → `AdditiveLaws` →
  `ScalarLaws` → `MetricCompatibility`. The distance-zero conclusions in
  pseudometric ball sorts remain the input to separation and reconstruction.
* `XHilbertBallDirectedUnion`: `Basic` → `Operations` → `AdditiveGroup` →
  `RationalModule` → `Completion` → `RealScalars` → `AuxiliaryHilbert` →
  `BallMaps`. The separated rational structure, completed Banach structure,
  and auxiliary Hilbert construction have distinct entry points.

The metrics script reports sizes for these groups as well as the whole
library, making subsequent comparisons reproducible.

### Reading the proof architecture

The README starts with the manuscript endpoints and then gives routes through
the concrete spaces, elementary sparse count, NIP criteria, stability,
Banach-ball compactness, reconstruction of `W`, and ultrapower IP. The
existing `PAPER_CLAIM_CORRESPONDENCE.md` remains the declaration-level index.

Two distinctions matter when navigating the development. The legacy
conditional Hilbertian presentation is retained for compatibility; the typed
Banach-ball final model supplies the assumption-free construction used by
the paper. Supplementary hyperplane counting results also remain available,
while `ElementaryProofAudit.lean` checks the principal endpoints' actual
proof dependencies on the paper's elementary sparse-trace argument.

The new boundaries follow the original declaration order and existing
reconstruction sections. This keeps the mathematical argument easy to compare
with the original. Smaller files and focused entry points improve navigation;
they do not by themselves establish greater proof efficiency.

### Verification

The November review used the following commands.

```sh
LEAN_NUM_THREADS=2 bash scripts/verify_formalization.sh
```

It scans for unfinished declarations and custom axioms, builds the library,
audits the transitive axiom dependencies of 60 public claims, and runs the
elementary and whole-paper proof dependency checks. Allowed axiom dependencies
are `propext`, `Classical.choice`, and `Quot.sound`.

The initial umbrella-cleanup run exited successfully. The build completed
(2,648 jobs),
the source scan passed, and all 60 axiom reports matched the audit's endpoint
names and allowed dependencies. The six elementary endpoint checks, required
sparse-trace dependencies, and whole-paper proof audit also passed. The run
reported no Lean warnings or errors. Local output is saved in
`.lake/organization-verification.log`.

For that first pass, pre-edit SHA-256 digests cover all mathematical sources,
existing scripts,
the correspondence ledger, Lake configuration, manifest, and toolchain.
These files matched their baseline after the cleanup. Root import
reachability also matched the original, including direct external imports
reached through local modules. The existing README content was retained,
with the two-thread setting added to its verifier command.

For the module split, a separate baseline records the 592 exported
declarations originating in the three original modules, including their
universe parameters and complete elaborated types. The moved source blocks
are checked by concatenating them in order against the original bodies.
Digests also cover the mathematical files outside those three modules,
the existing verification scripts, correspondence ledger, configuration,
manifest, toolchain, and public root.

The module-split run also exited successfully: the build completed (2,669
jobs), all 60 claim axiom reports matched the audit's endpoint names and
allowed dependencies, and the six elementary endpoint checks, sparse-trace
requirements, and whole-paper proof audit passed. No Lean warnings or errors
were reported. The local build and audit log is
`.lake/module-split-verification.log`.

Lean checked all 592 original exported declarations against their saved
elaborated types: all names remain available, universe parameters match
exactly, and types are definitionally equal. This check accounts for changed
generated binder labels and matcher deduplication across module boundaries.
The split exposes 25 additional Lean-generated pattern-match helpers;
there are no new handwritten mathematical declarations. The local comparison
log is `.lake/module-split-interface-check.log`.

All moved declaration/proof blocks matched the original bodies verbatim,
all unaffected-file digests matched, and each of the three compatibility
imports retained its original module and external-import coverage alongside
the new supporting modules. Documentation links, whitespace, and the metrics
script's syntax and output were checked as well.

This workflow performs a build and transitive dependency audits. A separate
`leanchecker --fresh NormFormula` replay is documented in the README. No
controlled build-speed comparison is part of this structural benchmark.
