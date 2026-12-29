# What was checked, and how to check it again

## By you

```sh
python3 scripts/source_check.py   # seconds; reads the sources only
lake exe cache get
bash scripts/build.sh             # lake build: about 64,289 files
lake env lean Check.lean          # the three theorems, their statements and axioms
```

`scripts/build.sh` runs `lake build` and deletes its helper files meanwhile. Lake writes a file `*.setup.json` of several MB for each module and leaves it; without this they would take more than 500 GB. With little memory compile fewer files at once: `LEAN_NUM_THREADS=3 bash scripts/build.sh`.

`Check.lean` stops with an error when one of the three names is not a theorem, when its type is not exactly the statement beside it (so also when a hypothesis is left), or when it uses an axiom other than `propext`, `Classical.choice`, `Quot.sound`.

On GitHub the workflow *Source check* runs the first command only. **It compiles nothing**, so its green mark does not say that the proofs build. The workflow *Build* is made to compile everything in twenty parts; it is started by hand and **has not been run yet**.
Our estimate for it is 50 to 90 hours.

## By us

Sources: commit 125193614f26 of the working repository. Lean 4.34.0-rc2, Mathlib a4c8ef0a.

### The working copy, 28 December 2026

The repository is made from a working copy with 16,633 Lean files. It was checked as a whole before anything was taken out for this publication:

- Every constant in its compiled files was looked at by a second program, 279,694 in all. 276,479 went through Lean's kernel once more, and 2,951 are second copies of a theorem, which went through it under another name. The other 264 are helpers which Lean writes for running recursive functions; they are not meant for the kernel.
- The three theorems have exactly the types `ST4.T1_1_final`, `ST4.T1_2` and `ST4.C1_3`, so they have no hypotheses, and they rest only on `propext`, `Classical.choice` and `Quot.sound`.
- The working copy was not compiled from nothing for this check: 5,345 of its files were, the others were taken as they had been compiled before. The libraries were taken in compiled form.

### From the working copy to this repository

Two things were changed for this publication.

- **Declarations which rest on an open statement were taken out.** Ten files with definitions also stated facts without giving a proof there, 72 in all. Lean listed every constant below the three theorems which rests on such a fact; these were 101 declarations in twelve files, and they were removed.
  The theorems never used them. The 14 files whose code changed by this were compiled again: every declaration which stayed has the same type and the same value as before, and the three statements and all definitions which they reach are the same, constant by constant.
- **Comments were cleaned**: notes between the AI agents were taken out. A program compared the code of every file before and after.

### From a fresh clone, 28 December 2026

Before the publication a clone of this folder was made in an empty home folder. Its Lean files, `lakefile.lean` and `lake-manifest.json` were the present ones; the script `scripts/build.sh` was added because of this test. Lake fetched the 13 packages at the commits of `lake-manifest.json`, and `lake exe cache get` the compiled files of Mathlib. Lake's own functions found all 64,289 files below the three theorems, each in one place only and with the text which we had recorded. `lake build` was tried on 11 chosen modules, and then for three minutes on the whole, where it compiled 69 modules; there was no error.

### This repository, on libraries built from the public texts, 29 December 2026

**The files of this repository.** All 16,632 Lean files were compiled from nothing with Lean 4.34.0-rc2, on the libraries described below. A second program then looked at every constant in the compiled files, 279,506 in all: 276,245 went through Lean's kernel once more, 2,997 are second copies of a theorem, which went through it under another name, and 264 are helpers for running recursive functions, which are not meant for the kernel.
None was refused. `Check.lean` passed: the three theorems have exactly the types named there, no hypotheses, and no axioms but the three standard ones.

**The libraries.** The 47,657 library files which are used are, byte for byte, those of the public commits in [`lake-manifest.json`](lake-manifest.json); this was compared with the repositories on GitHub. Not all of them were compiled again:

- 19,857 were compiled from the public text for this check.
- 27,800 were taken over from earlier work, by this rule: there is a record that the compiled file was made from exactly the public text, and every library file below it was taken over by the same rule, or was compiled now and came out the same. "The same" means: equal byte for byte, or different only in line numbers, comments, the list of linter warnings and the name of the package; the names of all constants, their types and their values are equal, except that two things which Lean itself writes into types and values from the text of the file, and which have no mathematical content, were not compared: the number inside the generated name of a bound variable, and the piece of source text with its position that is kept as a note at a recursive call.
- As a control of this rule, 303 of the files taken over, chosen in a random way, were compiled all the same: 252 came out equal byte for byte, 51 the same in the sense above, none different.

Lean itself and the compiled files of Mathlib and its packages were taken as they are distributed. The libraries did not go through the kernel a second time; only the files of this repository did.

**What was not done.** The files were compiled one by one with `lean`, in the order of their imports. `lake build` itself has not been run from beginning to end; how far it was tried stands above.

## Libraries

| Library | Repository | Files used |
|---|---|---|
| `IGBlueprint` | [`Imaginary-Geometry-dev`](https://github.com/nitromannitol/Imaginary-Geometry-dev) | 21,494 |
| `AllChargeCovariance` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 72 |
| `AlmostSureLFPP` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 389 |
| `BR1Bridges` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 1 |
| `BouRabeeGwynne` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 144 |
| `BrownianMotion` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 47 |
| `ChargeContinuity` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 446 |
| `ConformalDimension` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 44 |
| `CriticalCase` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 1 |
| `GMCTilings` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 209 |
| `GaussianLQG` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 169 |
| `GeodesicThickness` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 62 |
| `HigherDimLFPP` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 131 |
| `HigherDimLFPPAS` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 19 |
| `HigherDimLQGContinuity` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 17 |
| `HigherDimLQGMetric` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 988 |
| `InteractingSLE` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 8,530 |
| `LBMHigherDim` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 282 |
| `LFPPAnalyticity` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 10 |
| `LQGDimension` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 111 |
| `LQGMetric` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 2,362 |
| `MathFin` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 68 |
| `MinkowskiContent` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 14 |
| `NV1Evidence` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 1 |
| `NonposCharge` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 521 |
| `ParameterizedWalk` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 263 |
| `PositiveQMetric` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 2,105 |
| `QuantumZipper` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 2,219 |
| `ReflectedWalk` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 31 |
| `SLUFieldSupport` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 1 |
| `SLUMetricAPI` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 1 |
| `SLUMetricAPI2` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 1 |
| `SLUSupport` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 1 |
| `SmallGammaGeodesics` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 77 |
| `StrongConfluence` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 306 |
| `SubcriticalLimit` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 42 |
| `SupercriticalConformalCovariance` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 250 |
| `SupercriticalLFPPAS` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 100 |
| `SupercriticalLQGUniqueness` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 2,718 |
| `ThickPoints` | [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) | 356 |
| `MoT` | [`mating-of-trees-lean`](https://github.com/leobon12/mating-of-trees-lean) | 3,020 |
| `QLE` | [`quantum-loewner-evolution-lean`](https://github.com/leobon12/quantum-loewner-evolution-lean) | 34 |

The commits are in [`lake-manifest.json`](lake-manifest.json).

## No open statements

No Lean file of this repository contains `sorry`, an axiom, or anything else which goes around the kernel; `scripts/source_check.py` reads all files for this in seconds, and `Check.lean` asks Lean for the axioms below the three theorems.

Among the 47,657 library files, one has a `sorry`: the statement `n76_2` in `IGBlueprint/S76Quantum.lean`. The three theorems do not rest on it, as `Check.lean` shows.

## What the reader has to trust

Lean's kernel, the three axioms, and that the definitions and statements say what is meant. The statements of the three theorems were read against pages 2 to 5 of the paper by several AI agents, independently of those who wrote them. No person has refereed the comparison.
