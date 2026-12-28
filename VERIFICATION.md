# Verification record

Two clean package builds and two fresh replays of the same source were completed. The table summarizes the original verification log and the independent audit log. Both used Lean 4.37.0 on x86_64 Linux and Mathlib v4.37.0. These are historical results. Packaging checked file integrity separately.

| Check | First run | Independent run |
| --- | --- | --- |
| Lean sources scanned | 101 | 101 |
| Lake build | 6,577 jobs, passed | 6,577 jobs, passed |
| Public theorems and type checks | 7 passed | 7 passed |
| `leanchecker --fresh --verbose Audit` | Passed | Passed |
| Additional strict elaboration of both entry files | Outside the first run | Passed |
| Reference statement | Passed in a separate check | Passed in the same run |

A clean build here means that `lake clean green411` removed the package outputs. The dependencies could use cached artifacts. The build target is `Audit`, which imports 59 modules in `Dichotomy/` and 40 in `Sidon/`. Running `CheckTypes.lean` separately accounts for the 101st source. The job count includes dependency work.

## Identifying the input

| Component | Revision or digest |
| --- | --- |
| Lean 4.37.0 | `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` |
| Mathlib v4.37.0 | `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` |
| Combined Source SHA-256, both runs | `ed18a052696ef6c258762a09dd76a376e019523c42ab10fc12a61be952194bb2` |

[verify.sh](verify.sh) hashes the sorted 101 Lean paths, followed in order by `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. Each entry contributes the UTF-8 relative path, a zero byte and the raw SHA-256 digest of the file. The combined hash covers those 104 files. [SHA256SUMS](SHA256SUMS) records individual digests for the same files plus `verify.sh` and `Sidon/LICENSE`, giving 106 entries. The reference comparison script has its own check below.

## Reproduction

From the repository root, with Elan, Git, Bash, Python 3 and `shasum` available, run the following. First use may require downloads for the pinned toolchain and dependencies.

```sh
set -e
shasum -a 256 -c SHA256SUMS
echo '3b6e3565b26c625dc4bc8a4e86950d0c5e08892fa3a708a546aa11922eb54dc1  verification/compare-statement.sh' | shasum -a 256 -c -
unset LEAN_PATH LEAN_SRC_PATH
./verify.sh
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env lean -DautoImplicit=false -DwarningAsError=true CheckTypes.lean
./verification/compare-statement.sh
```

The first script checks the toolchain and Mathlib pins and scans the sources, including comments, for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe` and `csimp`. It cleans the package, runs `lake build`, elaborates both entry files with warnings treated as errors and runs `lake env leanchecker --fresh --verbose Audit`. The two explicit Lean commands above reproduce the independent run's additional strict elaboration with automatic implicit declarations disabled.

## Theorem types and dependencies

[CheckTypes.lean](CheckTypes.lean) verifies that each declaration is a theorem. It examines the distinct constants in its elaborated type, including implicit arguments, and permits only modules rooted at `Init`, `Std` or `Mathlib`. This restriction applies to statements. The proofs use the local development.

| Theorem in [Green96](Audit.lean) | Type constants | Project constants in type |
| --- | ---: | ---: |
| `sidon_analyticity` | 76 | 0 |
| `green_96` | 70 | 0 |
| `sidon_analyticity_exclusive` | 77 | 0 |
| `sidon_characterization` | 84 | 0 |
| `stieltjes_dichotomy` | 82 | 0 |
| `interpolation_equivalence` | 97 | 0 |
| `analyticity_equivalence` | 111 | 0 |

All seven proofs reported exactly `[propext, Classical.choice, Quot.sound]` as transitive axiom dependencies in both runs. The checker rejects every dependency outside this list.

## Statement compatibility

[The comparison script](verification/compare-statement.sh) reproduces the four reference definitions and first theorem type from [FormalConjectures/GreensOpenProblems/96.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/96.lean) in a separate namespace. Lean accepted `Green96.green_96` directly as the proof of `ReferenceGreen96.green_96`. The reference theorem reported the same three axioms. The check covers the global operating-function statement. It does not test the separate decomposition variant or check the prose manuscript.
