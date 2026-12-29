import CriticalFK.P1630Rows
import CriticalFK.P596Plan
import CriticalFK.P553Plan

/-! P1630, plan for `P596.Gap3`: Lemma 7.11 (the lattice splits over the blocks, the retained coordinates are free) for the
maps with exactly n edges. `I01.U7_11a` cannot be used: it speaks of random size, and its own proof is open. So the
pieces below are stated for BOTH kinds of extraction (`Extr`), and they give `I01.U7_11a` as well (`U7_11a_plan`).
Proved here and in `P1630Install`, `P1630Defs`, `P1630Near`, `P1630Rows`: the second half of the target, short slices touch one
block only (`short_ev`), the passage from the chart law to one good sample, the elimination. Each piece may be proved
alone; the pieces are true as far as I can see on paper, they were not tested by a computation. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1630
open I01 P875

/-- No affine relation between the integers of a chart, at all large sizes. Divide by `p.scale j`: the discrepancies
are of smaller order (`RingMesh`, `RingBalance`), and the first coordinates converge to jump sizes, slice lengths, marks and
side changes of the limit tree. A linear form of these which is not zero vanishes with probability zero: expose
them in the order of the steps, each has a law without atoms given the earlier ones (jump sizes: jump counting;
side changes: Cauchy ends at an independent time; marks and cuts: uniform). Two requests with the same jump or the same cut give
equal coordinates; such charts are not `Compilable` (`Independent`) or break `MarksSeparate`. For exactly n edges
use `P1644.exact_has` and `P1160.exact_bound`; the latter must be written for SEVERAL nodes at once. Implies
`P881.Gap1` and `P878.Gap2`. -/
def Gap1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Extr p → ∀ c : FiniteChartCode, c.Compilable → ∀ bound : ℕ,
    ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), z ∈ stableChartEvent p c bound →
      ∀ (φ : IntVec c.key.schema.first.length →ₗ[ℤ] ℤ) (ψ : IntVec c.key.schema.chunks →ₗ[ℤ] ℤ) (k : ℤ), φ ≠ 0 →
        ∀ᶠ j in atTop, φ (P881.coordY p c z j) + ψ (P881.coordE p c z j) + k ≠ 0

/-- Terminal rows: finitely many formulas, one of which gives the size of the disk and counts its slots. Follow the
boundary of the caller from its birth (`P799.bridgeBoundaries_of`, `S08.bridgeSlots`, `S08.faceSlots`, `S08.lengthStep`):
a sweep adds its two side changes, a designated bridge takes its slots away, a designated ring adds its outer slices.
The birth size is a bridge number or the sum of the slices of a ring (inner side: with the discrepancies, and an
even weight has the same count on both sides). No step is left out, because the mosaic is complete
(`finiteMosaicAdmissible`, `P872Owner`, `P874Trace`). Slots glued by a jump, active and target slots are `Taboo`. The number
of formulas depends on the code only (order and sides of the requests of the callers). -/
def Gap2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Extr p → ∀ (B : ℕ) (b : S12.PrivateBuffers B ST1.Sphere),
    b.Separated → ∀ (c : FiniteChartCode) (bound : ℕ), ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), P878.Supported p b c bound z →
      ∃ F : Finset (P881.Expr c), ∀ᶠ j in atTop,
        RowsBy c (p.finite j z.1) (p.scale j) z.2 F fun q => ∃ t, q = .terminal t

/-- Transport and threshold rows (one reading, `P875.branchCount`): finitely many formulas, one of which gives the value
and counts the slots up to the matched slot in the two full side lists. Follow the distance of the matched slot from the
active slot from its creation to its use: a sweep changes it by its side change, a designated jump by its slices or its
bridge number, a birth by the source mark, a new target by the target mark (`I01.bridgeNext`, `S03.ringBase`, `I01.faceBase`). Both
bridge slots have consumer position 0. The reversed inner list starts at the root of the ring, which is `Taboo` for
marked births and for disks which are kept whole (`Root`). Terminals are indexed from the root of the disk, so the unrecorded
source of a `.start` terminal never enters. Use `P876.interface`, `I01.sideLabels`, `installed`. -/
def Gap3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Extr p → ∀ (B : ℕ) (b : S12.PrivateBuffers B ST1.Sphere),
    b.Separated → ∀ (c : FiniteChartCode) (bound : ℕ), ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), P878.Supported p b c bound z →
      ∃ F : Finset (P881.Expr c), ∀ᶠ j in atTop,
        RowsBy c (p.finite j z.1) (p.scale j) z.2 F fun q => ∃ s t rev r, q = .transport s t rev r ∨ q = .threshold s t rev r

/-- Locality (paper p.117); finite, no probability, no matrix. A slot is counted by a row only if a piece of the block of this
row contains it in its cell or star (newer slots are nearer to the active slot, so the slots in front of a matched
slot were made or used by the same piece). (1) A slot on no designated slice: its unit is an even weight; its rows lie
in one block by `P878.Apart`. (2) On one slice subtract consecutive slots of the merged list of outer and inner slots, without
those which are `Taboo` (sum of two neighbours of different sides, difference of two of one side); these generate all
even weights. The two slots lie on a slice of at most K outer bases, K larger than the number of `Taboo` slots, which the
code bounds; `Short` puts their rows in one block. One slot has entries at most 2, two have at most 4.
Use `P1230.sides_disjoint`, `P876.child_mem`. -/
def Gap4 : Prop :=
  ∃ K : FiniteChartCode → ℕ, ∀ (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m →
    P878.Apart c x P m → (∀ b b' i : ℕ, i ∈ c.groups[b]?.getD [] → i ∈ c.groups[b']?.getD [] → b = b') →
      Short (K c) c x P m → Local4 c x P m

/-- Outer slices. Weight 1 on an outer and on an inner slot of the SAME slice, both not `Taboo`: both are new at this
ring, so no other coordinate of at most its rank counts them. They exist from some size on: the slice has positive length
in the limit, so its numbers of outer and of inner slots tend to infinity (`P881.coordY` divided by the scale,
`RingBalance` in `ExplorationMesh`), and the number of `Taboo` slots is bounded by the code. Use `P875.sliceLabels`,
`I01.RingPanel.interface`, `S08.faceSlots`. -/
def Gap5 : Prop := OnRetained fun c x P m => Straddles c x P m 0

/-- Bridges: two slots, one detached and one not, which nothing earlier tells apart (`Uncut`; the weight is then made by
`straddles_of_uncut`). The places on the side of the active slot at which an earlier coordinate changes (ends of slices, ends of
sweeps, earlier jumps, marks) are finitely many levels of the limit path; almost surely the level to which the jump
goes is none of them (jump counting, P163). So a whole interval around it, with a number of slots of the order of the
scale, has one creator and one history; take `a`, `b` on its two sides, outside of the boundedly many `Taboo` slots.
Use `P876.child_mem`, `P875.bridge_left`, `P875.paired_distance`. -/
def Gap6 : Prop := OnRetained Uncut

/-- Fresh marks (paper p.117). For a target: weight 1 and -1 on two slots on its two sides. For a source: such a pair
around it and the same pair around every target of the SAME birth, because targets are counted from the source. The two
slots of a pair have one creator and no other mark between them: almost surely the finitely many marks and ends on the rim
of a birth are different in the limit (uniform seeds), so near each of them many slots are free. The active and the
root slot are `Taboo`, so take the nearest other slots. Use `I01.birthMarkValue`, `I01.freshCaller`, `P875.markCount`,
`P799.bridgeBoundaries_of`. -/
def Gap7 : Prop := OnRetained fun c x P m => Straddles c x P m 2

/-- Ends of sweeps. Weight 1 on a slot which the sweep makes by a jump that is not designated and which is still on the chosen side
at its end; it is on no earlier rim, on no designated slice and not on the other side. It exists from some size on:
almost surely the end value of each side is strictly above its minimum over the sweep (reversal of the
Cauchy path; also before a designated jump), and what is above the minimum was made by small jumps in part of
macroscopic length, while `Taboo` slots are boundedly many. One lemma for both sides. Use `P875.sideCount`,
`P1230.sides_disjoint`, X-CauchyRecords, `P1644.exact_has`. -/
def Gap8 : Prop := OnRetained fun c x P m => Straddles c x P m 3

section assembly
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- The finitely many relations of a finite set of formulas fail from some size on. -/
theorem unrelated_ev {c : FiniteChartCode} {z : Ω × MosaicMarks}
    (h : ∀ (φ : IntVec c.key.schema.first.length →ₗ[ℤ] ℤ) (ψ : IntVec c.key.schema.chunks →ₗ[ℤ] ℤ) (k : ℤ), φ ≠ 0 →
      ∀ᶠ j in atTop, φ (P881.coordY p c z j) + ψ (P881.coordE p c z j) + k ≠ 0) (F : Finset (P881.Expr c)) :
    ∀ᶠ j in atTop, Unrelated c F (p.finite j z.1) (p.scale j) z.2 := by
  refine (Finset.eventually_all F).2 fun e _ => eventually_all.2 fun b => eventually_all.2 fun i => ?_
  by_cases h0 : e.compile.first - ((compiledProgram c).row b i).compile.first = 0
  · exact .of_forall fun j hj => absurd h0 hj
  · exact (h _ (e.compile.discrepancy - ((compiledProgram c).row b i).compile.discrepancy)
      (e.compile.constant - ((compiledProgram c).row b i).compile.constant) h0).mono fun j hj _ => hj

/-- **Every coordinate unit is an integer combination of bounded vectors of one block**, for a chart whose law is not zero. -/
theorem units_of_law (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g7 : Gap7) (g8 : Gap8)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : Extr p) {B : ℕ}
    (b : S12.PrivateBuffers B ST1.Sphere) (hb : b.Separated) (k : ℕ) (hk : compiledChartLaw p b k ≠ 0) :
    ∀ i, Pi.single i (1 : ℤ) ∈ Submodule.span ℤ (P553.boundedPatchVectors (chartIndex k).1 fun _ => 4) := by
  obtain ⟨K, g4⟩ := g4
  have hc := P876.compilable_of_law p b k hk
  set c := (chartIndex k).1
  set bd := (chartIndex k).2
  obtain ⟨z, hz, q1, ⟨F, q2⟩, ⟨F', q3⟩, q4, q5, q6, q7, q8⟩ := exists_sample hp b k hk (Q := fun z =>
    (∀ (φ : IntVec c.key.schema.first.length →ₗ[ℤ] ℤ) (ψ : IntVec c.key.schema.chunks →ₗ[ℤ] ℤ) (k : ℤ), φ ≠ 0 →
      ∀ᶠ j in atTop, φ (P881.coordY p c z j) + ψ (P881.coordE p c z j) + k ≠ 0) ∧
    (∃ F : Finset (P881.Expr c), ∀ᶠ j in atTop,
      RowsBy c (p.finite j z.1) (p.scale j) z.2 F fun q => ∃ t, q = .terminal t) ∧
    (∃ F : Finset (P881.Expr c), ∀ᶠ j in atTop, RowsBy c (p.finite j z.1) (p.scale j) z.2 F
      fun q => ∃ s t rev r, q = .transport s t rev r ∨ q = .threshold s t rev r) ∧
    (∀ᶠ j in atTop, Short (K c) c (p.finite j z.1) (p.scale j) z.2) ∧
    (∀ᶠ j in atTop, Straddles c (p.finite j z.1) (p.scale j) z.2 0) ∧
    (∀ᶠ j in atTop, Uncut c (p.finite j z.1) (p.scale j) z.2) ∧
    (∀ᶠ j in atTop, Straddles c (p.finite j z.1) (p.scale j) z.2 2) ∧
    ∀ᶠ j in atTop, Straddles c (p.finite j z.1) (p.scale j) z.2 3) (by
      filter_upwards [g1 Ω p hp c hc bd, g2 Ω p hp B b hb c bd, g3 Ω p hp B b hb c bd, short_ev h1 h3 K Ω p hp B b hb c bd,
        g5 Ω p hp B b hb c bd, g6 Ω p hp B b hb c bd, g7 Ω p hp B b hb c bd, g8 Ω p hp B b hb c bd]
        with z a1 a2 a3 a4 a5 a6 a7 a8 hz
      exact ⟨a1 hz.2.1, a2 hz, a3 hz, a4 hz, a5 hz, a6 hz, a7 hz, a8 hz⟩)
  obtain ⟨j, r⟩ := (hz.2.1.and (hz.2.2.2.2.and ((unrelated_ev q1 F).and ((unrelated_ev q1 F').and (q2.and (q3.and
    (q4.and (q5.and (q6.and (q7.and q8)))))))))).exists
  obtain ⟨r0, rR, r1, r1', r2, r3, r4, r5, r6, r7, r8⟩ := r
  have hx := r0.2
  obtain ⟨hA, hG⟩ := P878.apart_of hb rR.1 rR.2.2
  refine units_of_sample c _ _ _ hc hx F F' r1 r1' r2 r3 (g4 c _ _ _ hx hA hG r4) ?_
  have hf : ∀ f : Fin 4, f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by decide
  intro f
  rcases hf f with rfl | rfl | rfl | rfl
  exacts [r5, straddles_of_uncut c _ _ _ hx r6, r7, r8]

end assembly

/-- **The target from the eight pieces.** -/
theorem Gap3_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g7 : Gap7) (g8 : Gap8)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P596.Gap3 := by
  intro n Ω _ p hp hl B b hb k hk
  exact ⟨split_of_units (units_of_law g1 g2 g3 g4 g5 g6 g7 g8 h1 h3 (.inr ⟨n, hp, hl⟩) b hb k hk),
    fun a z => P553.retained_surjective _ (P876.compilable_of_law p b k hk) a z⟩

/-- The same pieces give the open step for random size, so `P553.Gap1` to `P553.Gap4` are not needed. -/
theorem U7_11a_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g7 : Gap7) (g8 : Gap8)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.I01.U7_11a := by
  intro Ω _ p B b hb hp
  refine P553.atoms_of_unit_membership p b (fun _ => 4) fun k => ?_
  by_cases hk : compiledChartLaw p b k = 0
  · rw [hk]; simp
  · exact .of_forall fun _ => units_of_law g1 g2 g3 g4 g5 g6 g7 g8 h1 h3 (.inl hp) b hb k hk

end CriticalFK.P1630
#print axioms CriticalFK.P1630.Gap3_plan
#print axioms CriticalFK.P1630.U7_11a_plan
