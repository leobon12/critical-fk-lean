# The critical Liouville quantum sphere and FK maps at q = 4, in Lean 4

Take a random planar map with `n` edges, drawn on the sphere, together with a random set of its edges, chosen with the weight of the critical Fortuin–Kasteleyn (FK) model at `q = 4`.
Give the sphere the shape which the map itself prescribes, by gluing equilateral triangles. The paper

> *The critical Liouville quantum sphere and geometric limits of FK maps at q = 4*, by OpenAI, 24 September 2026
> ([github.com/openai/math](https://github.com/openai/math), Apache License 2.0)

says what this random surface looks like when `n` is large: its area, its graph distance and all its interfaces converge together to the critical Liouville quantum sphere with an independent nested CLE₄.
This repository has a proof of the main theorems of the paper, Theorem 1.1, Theorem 1.2 and Corollary 1.3, checked by the proof assistant Lean 4. Nothing is assumed: every theorem which the
paper takes from the literature is proved here or in the public libraries named below. The only axioms are Lean's three standard ones.

## The theorems

| Paper | What it says | Statement | Proof |
|---|---|---|---|
| **Theorem 1.1**, page 4 | As `γ ↑ 2`, the laws of the field and the area measure of the unit-area `γ`-quantum sphere, marked at three independent area points and suitably normalized, converge to one law, in `H⁻¹(S²) × P(S²)`. The limit is the critical quantum sphere: its area is the critical (derivative) chaos of its field, has no atoms and full support; three new area points give the same law; every deterministic normalization of the critical metric of Ding and Gwynne gives a finite continuous metric on the whole sphere, with the usual topology; area and metric are measurable functions of the field and obey the coordinate rules | [`ST4.T1_1_final`](CriticalFK/ST4Final.lean) | [`CriticalFK.theorem_1_1`](CriticalFK/Theorem11.lean) |
| **Theorem 1.2**, page 5 | There are deterministic `aₙ > 0` with `aₙ → 0` such that, through all `n`, the area measure, the whole graph of the distance function times `aₙ`, and all interfaces of the embedded FK map converge jointly in law to the area, the metric and an independent nested CLE₄ of the critical sphere; the largest triangle becomes small in probability | [`ST4.T1_2`](CriticalFK/ST4Convergence.lean) | [`CriticalFK.theorem_1_2`](CriticalFK/Theorem12.lean) |
| **Corollary 1.3**, page 5 | With the same `aₙ`, the map as a metric space with its degree measure converges to the critical sphere in the Gromov–Hausdorff–Prokhorov topology, jointly with the above | [`ST4.C1_3`](CriticalFK/ST4GHP.lean) | [`CriticalFK.corollary_1_3`](CriticalFK/Theorem12.lean) |

The heart of Theorem 1.2 in Lean, from [`CriticalFK/ST4Convergence.lean`](CriticalFK/ST4Convergence.lean):

```lean
def T1_2 : Prop :=
  T1_1 ∧ FiniteSetup ∧ JointUniversality ∧ MetricNormalizationRemark
```

`JointUniversality` is the convergence itself. `FiniteSetup` says that the finite model is what it should be: the conformal embedding exists and is unique, the interfaces are simple loops, everything is measurable.
Such facts stand among the conclusions, so that no definition can be true for an empty reason.

[`STATEMENTS.md`](STATEMENTS.md) lists the numbered results of the paper which the proof passes through, with their Lean names. [`CHANGES.md`](CHANGES.md) says where our statements differ from the text of the paper, and why.

**What is not here.** The loop ensemble CLE₄ is defined through the Gaussian free field, not through Brownian loop soups as in the reference of the paper; that both give the same law is a published theorem, which is not
proved here ([`CHANGES.md`](CHANGES.md), point 1). Results of the paper which its main theorems do not need are left out.

## What you have to trust

- Lean's kernel and the axioms `propext`, `Classical.choice`, `Quot.sound`;
- that the definitions and the three statements say what is meant. They are in the files [`ST1*`](CriticalFK), `ST2*`, `ST3*`, `ST4*`, with the free field and nested CLE₄ in [`S43Defs`](CriticalFK/S43Defs.lean), [`S10DefsField`](CriticalFK/S10DefsField.lean),
  [`S10DefsLayers`](CriticalFK/S10DefsLayers.lean) and the Gromov–Hausdorff–Prokhorov distance in [`F13Definitions`](CriticalFK/F13Definitions.lean); some words (the γ-quantum sphere, the LQG metric) come from the libraries.

You do not have to trust the libraries: Lean checks them in the same way.

**No `sorry`.** No Lean file of this repository contains `sorry` or an axiom. Among the library files used, one statement has no proof (`n76_2` in `IGBlueprint/S76Quantum.lean`); nothing here uses it: `Check.lean` would show the axiom `sorryAx` if the three theorems did.

## Build and check

Install [elan](https://github.com/leanprover/elan) and Git, then

```sh
python3 scripts/source_check.py   # seconds; reads the sources only
lake exe cache get                # compiled files of Mathlib only
bash scripts/build.sh             # runs lake build and deletes its large helper files
lake env lean Check.lean          # the three theorems, their statements and axioms
```

Use `scripts/build.sh` and not a plain `lake build`. Lake writes a file `*.setup.json` of several MB for each module and leaves it; without this they would take more than 500 GB.

The build compiles about 64,289 files: 16,632 here and 47,657 in the libraries. Expect several days on a small machine, 16 GB of memory at the least and about 45 GB of disk, plus 3.5 GB for Lean itself and Mathlib's downloads in the home folder.
With little memory compile fewer files at once: `LEAN_NUM_THREADS=3 bash scripts/build.sh`.

We have not run `lake build` itself from beginning to end; from a fresh clone we tried the downloads and the first modules. Our complete build used the same compiler and the same texts, but our own scheduler instead of Lake; which library files were compiled for it and which were taken over is in [`VERIFICATION.md`](VERIFICATION.md).
[`VERIFICATION.md`](VERIFICATION.md) says what was checked and how.

## Finding your way

The repository has 16,632 files with 2.2 million lines (123 MB). It was written by many AI agents side by side, and the names of the files show it:

- `ST1` to `ST4`: the statements of the three theorems and their definitions. **Start here.**
- `S01` to `S50`, `I01…`: definitions and statements of the steps of the proof, about in the order of the paper. A name such as `S01.L2_3` is Lemma 2.3, `P` a proposition, `E` a display, `U` a step without a number in the paper.
- `P1234…`, `F…`, `K…`, `H…`: proofs. The number is that of a work package and has no other meaning. `P1234Plan` cuts a statement into pieces, called gaps (`Gap1`, …); `P1234Final` puts the proved pieces together.
  The comments in a plan describe the day on which it was written: what is called missing, open or an obligation there is proved in another file, unless the theorems do not need it.
- `Theorem11`, `Theorem12`: the three theorems. `T11`, `K22Theorem12`, `K22Corollary13` put all steps together in order. Read from here to see on what a theorem rests.

## What it builds on

- **The paper**, by OpenAI. The mathematics of the main line is its. We follow its plan; in several places the proof takes another route.
- [`lean-formalizations`](https://github.com/leobon12/lean-formalizations): the LQG metric up to the critical point (after Ding, Gwynne, Miller and others), Gaussian multiplicative chaos, *Imaginary Geometry* I, the quantum zipper;
- [`mating-of-trees-lean`](https://github.com/leobon12/mating-of-trees-lean): quantum spheres, disks and cones, after Duplantier, Miller and Sheffield;
- [`Imaginary-Geometry-dev`](https://github.com/nitromannitol/Imaginary-Geometry-dev): *Imaginary Geometry* II to IV, after Miller and Sheffield;
- [`quantum-loewner-evolution-lean`](https://github.com/leobon12/quantum-loewner-evolution-lean): tools for the free field on the disk;
- `BrownianMotion` ([`brownian-motion`](https://github.com/RemyDegenne/brownian-motion), by Rémy Degenne, Etienne Marion and others) and `MathFin` ([`formal-mathfin`](https://github.com/formal-applied-math/formal-mathfin), by Raphael Coelho and others), as contained in `lean-formalizations`;
- [Mathlib](https://github.com/leanprover-community/mathlib4) and the packages which it uses.

The results from the literature which the proof needs are due to their authors: see the references of the paper. Two of them are proved here anew in the form that is needed: the uniqueness of the conformal welding at `κ = 4`
(McEnteggart, Miller and Qian, [arXiv:1809.02092](https://arxiv.org/abs/1809.02092)) and the re-rooting invariance of the quantum sphere (Duplantier, Miller and Sheffield, [arXiv:1409.7055](https://arxiv.org/abs/1409.7055), Proposition A.13).

## How this was made

Developed under the direction of Leonardo Bonanno. **The Lean code, the plans of the proof and these texts were written by AI agents**, using models from Anthropic (Claude) and OpenAI. The proofs are checked by Lean's kernel.
The kernel does not check that a Lean statement says what the paper says; this was compared by AI agents, who read the statements against the paper, clause by clause. No mathematician has refereed the paper, as far as we know, nor this formalization.

## License

Apache License 2.0, see [`LICENSE`](LICENSE). The paper is under the same license.
