import CriticalFK.P203Walls
import CriticalFK.P203Kernels

/-! A wall list represents a loop collection exactly when its nonconstant
loops form a sequence tending to the zero point in the loop-weight metric.
This includes lists with finite multiplicities and arbitrary constant slots. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical ZeroAtInfty

namespace CriticalFK.P203
open CriticalFK.S10

abbrev LoopPoint := P12.Pointed P12.loopWeight
abbrev LoopSequence := P12.Seq P12.loopWeight

def wallPoints (S : WallSystem) : ℕ → LoopPoint :=
  fun n => P12.Pointed.of P12.loopWeight (selectedWall S n).loop

theorem defaultWall_diameter : defaultWall.loop.diameter = 0 := by
  change (ST3.loopOf (ContinuousMap.const _ (pt 0))).diameter = 0
  rw [ST3.Loop.diameter, ST3.trace_loopOf]
  change Metric.diam (range fun _ : ST3.LoopCircle => pt 0) = 0
  rw [range_const, Metric.diam_singleton]

theorem wallPoints_fiber (S : WallSystem) (L : ST3.NonconstantLoop) :
    {n | wallPoints S n = P12.Pointed.some L} =
      {n | ∃ W, S n = some W ∧ W.loop = L.val} := by
  ext n
  cases hn : S n with
  | none =>
    simp [wallPoints, selectedWall, hn, P12.Pointed.of, P12.loopWeight,
      defaultWall_diameter]
  | some W =>
    simp only [mem_ofPred_eq, wallPoints, selectedWall, hn, Option.getD_some, Option.some.injEq]
    constructor
    · intro h
      unfold P12.Pointed.of at h
      split_ifs at h with hp
      exact ⟨W, rfl, congrArg Subtype.val (P12.Pointed.some.inj h)⟩
    · rintro ⟨V, hWV, hV⟩
      have h : W.loop = L.val := (congrArg Wall.loop hWV).trans hV
      have hp : 0 < P12.loopWeight.w W.loop := h ▸ L.property
      simp only [P12.Pointed.of, dite_eq_left hp]
      exact congrArg P12.Pointed.some (Subtype.ext h)

def sequenceCollection (f : LoopSequence) : ST3.LoopCollection :=
  P12.collectionEquiv.symm (P12.decode f)

theorem sequenceCollection_enumerates {S : WallSystem} (f : LoopSequence)
    (hf : (fun n => f n) = wallPoints S) : Enumerates S (sequenceCollection f) := by
  intro L
  change (Nat.card {n | f n = P12.Pointed.some L} : ℕ∞) = _
  have hfin := P12.seq_finite_fiber f L
  let : Finite {n | f n = P12.Pointed.some L} := hfin.to_subtype
  rw [← ENat.card_eq_coe_natCard]
  change ({n | f n = P12.Pointed.some L} : Set ℕ).encard = _
  have he : {n | f n = P12.Pointed.some L} =
      {n | wallPoints S n = P12.Pointed.some L} := by
    ext n
    exact ⟨fun h => (congrFun hf n).symm.trans h,
      fun h => (congrFun hf n).trans h⟩
  rw [he, wallPoints_fiber]

theorem enumerates_finite_slots {S : WallSystem} {Γ : ST3.LoopCollection}
    (hΓ : Enumerates S Γ) (ε : ℝ) (hε : 0 < ε) :
    {n | ε ≤ P12.Pointed.height P12.loopWeight (wallPoints S n)}.Finite := by
  let A := {L : ST3.NonconstantLoop | ε / 2 < L.val.diameter ∧ Γ.multiplicity L ≠ 0}
  have hA : A.Finite := Γ.locallyFinite (ε / 2) (by positivity)
  have hF (L : ST3.NonconstantLoop) :
      {n | ∃ W, S n = some W ∧ W.loop = L.val}.Finite := by
    apply encard_lt_top_iff.mp
    rw [← hΓ L]
    exact ENat.natCast_lt_top _
  apply (hA.biUnion (fun L _ => hF L)).subset
  intro n hn
  have hd : ε ≤ (selectedWall S n).loop.diameter := by
    simpa only [wallPoints, P12.Pointed.height_of, P12.loopWeight, mem_ofPred_eq] using hn
  let L : ST3.NonconstantLoop := ⟨(selectedWall S n).loop, hε.trans_le hd⟩
  have hnL : ∃ W, S n = some W ∧ W.loop = L.val := by
    cases hs : S n with
    | none =>
      have hz : (selectedWall S n).loop.diameter = 0 := by
        simpa only [selectedWall, hs, Option.getD_none] using defaultWall_diameter
      exact (hε.not_ge (hz ▸ hd)).elim
    | some W => exact ⟨W, rfl, by simp [L, selectedWall, hs]⟩
  have hm : Γ.multiplicity L ≠ 0 := by
    intro hz
    have he := hΓ L
    rw [hz, Nat.cast_zero] at he
    exact (encard_ne_zero_of_mem (s := {n | ∃ W, S n = some W ∧ W.loop = L.val})
      (a := n) hnL) he.symm
  exact mem_iUnion.2 ⟨L, mem_iUnion.2 ⟨⟨by dsimp [L]; linarith, hm⟩, hnL⟩⟩

theorem enumerates_sequence {S : WallSystem} {Γ : ST3.LoopCollection}
    (hΓ : Enumerates S Γ) :
    ∃ f : LoopSequence, (fun n => f n) = wallPoints S := by
  refine ⟨⟨⟨wallPoints S, continuous_of_discreteTopology⟩, ?_⟩, rfl⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  rw [Filter.cocompact_eq_cofinite]
  change {n | dist (wallPoints S n) 0 < ε} ∈ Filter.cofinite
  rw [Filter.mem_cofinite]
  simpa only [P12.Pointed.dist_zero, compl_ofPred, not_lt] using
    enumerates_finite_slots hΓ ε hε

theorem enumerates_iff_sequence (S : WallSystem) :
    (∃ Γ, Enumerates S Γ) ↔ ∃ f : LoopSequence, (fun n => f n) = wallPoints S := by
  constructor
  · rintro ⟨Γ, hΓ⟩
    exact enumerates_sequence hΓ
  · rintro ⟨f, hf⟩
    exact ⟨sequenceCollection f, sequenceCollection_enumerates f hf⟩

end CriticalFK.P203
