import CriticalFK.P207ValidRecords
import CriticalFK.P208Campbell
import CriticalFK.P209Loops
import CriticalFK.I01StatementsActualFamilies
import Mathlib.MeasureTheory.Measure.Continuity

/-! Measurable finite buffers and the probability reduction for whole walls. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped Classical

namespace CriticalFK.P706
open S10

def Fits (m R : ℕ) (W : S10.Wall) (s : Side) : Prop :=
  pt '' closedBall (0 : ℂ) m ⊆ W.side s ∧
    closure (W.side s) ⊆ pt '' closedBall (0 : ℂ) R

def Covered (m R : ℕ) (S : WallSystem) : Prop :=
  ∃ W s, Occurs S W ∧ Fits m R W s

theorem side_open_all (W : S10.Wall) (s : Side) : IsOpen (W.side s) := by
  cases s
  · exact P205.isOpen_left W
  · exact P206.isOpen_right W

theorem side_trace_closure {W : S10.Wall} (hW : W.Valid) (s : Side) :
    W.loop.trace ⊆ closure (W.side s) := by
  cases s
  · exact (P209.wall_sides hW).clA
  · exact (P209.wall_sides hW).clB

theorem measurableSet_fits (m R : ℕ) (s : Side) :
    MeasurableSet {W : S10.Wall | Fits m R W s} := by
  let K : Set Sph := pt '' closedBall (0 : ℂ) R
  have hK : IsClosed K := ((isCompact_closedBall 0 (R : ℝ)).image
    OnePoint.continuous_coe).isClosed
  have he : ∀ W : S10.Wall, closure (W.side s) ⊆ K ↔
      ∀ n : ℕ, TopologicalSpace.denseSeq Sph n ∈ W.side s →
        TopologicalSpace.denseSeq Sph n ∈ K := by
    intro W
    constructor
    · exact fun h n hn => h (subset_closure hn)
    · intro h
      apply hK.closure_subset_iff.2
      intro x hx
      by_contra hnx
      obtain ⟨n, hn, hnk⟩ := (TopologicalSpace.denseRange_denseSeq Sph).exists_mem_open
        ((side_open_all W s).inter hK.isOpen_compl) ⟨x, hx, hnx⟩
      exact hnk (h n hn)
  have hm : MeasurableSet {W : S10.Wall | closure (W.side s) ⊆ K} := by
    simp_rw [he, ofPred_forall]
    apply MeasurableSet.iInter
    intro n
    have hp : MeasurableSet {W : S10.Wall |
        TopologicalSpace.denseSeq Sph n ∈ W.side s} :=
      (measurable_id.prodMk measurable_const) (P207.measurableSet_point_mem_wall_side s)
    have heq : {W : S10.Wall | TopologicalSpace.denseSeq Sph n ∈ W.side s →
        TopologicalSpace.denseSeq Sph n ∈ K} =
        {W : S10.Wall | TopologicalSpace.denseSeq Sph n ∈ W.side s}ᶜ ∪
        {W : S10.Wall | TopologicalSpace.denseSeq Sph n ∈ K} := by
      ext W
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
    rw [heq]
    exact hp.compl.union (MeasurableSet.const _)
  have hi : MeasurableSet {W : S10.Wall | pt '' closedBall (0 : ℂ) m ⊆ W.side s} := by
    convert P206.measurableSet_side (isCompact_closedBall (0 : ℂ) (m : ℝ)) s using 1
    ext W
    change (pt '' closedBall (0 : ℂ) m ⊆ W.side s) ↔
      (closedBall (0 : ℂ) m ⊆ points (sideWindow W s))
    rw [P206.points_side]
    exact image_subset_iff
  exact hi.inter hm

theorem measurableSet_covered (m R : ℕ) : MeasurableSet {S | Covered m R S} := by
  have he : {S | Covered m R S} = ⋃ n : ℕ, ⋃ s : Side,
      {S : WallSystem | S n ≠ none} ∩ {S | Fits m R (selectedWall S n) s} := by
    ext S
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, Covered]
    constructor
    · rintro ⟨W, s, ⟨n, hn⟩, h⟩
      exact ⟨n, s, by simp [hn], by simpa [selectedWall, hn] using h⟩
    · rintro ⟨n, s, hn, h⟩
      obtain ⟨W, hW⟩ := Option.ne_none_iff_exists'.1 hn
      exact ⟨W, s, ⟨n, hW⟩, by simpa [selectedWall, hW] using h⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iUnion
  intro s
  have hon : MeasurableSet {S : WallSystem | S n ≠ none} :=
    (measurable_pi_apply n : Measurable (fun S : WallSystem => S n))
      (IGBlueprint.Lib.N34_2.measurableSet_option_ne_none S10.Wall)
  exact hon.inter ((P208.measurable_selectedWall n) (measurableSet_fits m R s))

theorem covered_mono (m : ℕ) {R T : ℕ} (hRT : R ≤ T) {S : WallSystem}
    (h : Covered m R S) : Covered m T S := by
  obtain ⟨W, s, hW, hi, ho⟩ := h
  exact ⟨W, s, hW, hi, ho.trans (image_mono (closedBall_subset_closedBall (by exact_mod_cast hRT)))⟩

theorem bounded_side_fits {W : S10.Wall} {s : Side} (hp : pole ∉ closure (W.side s))
    {m : ℕ} (hi : pt '' closedBall (0 : ℂ) m ⊆ W.side s) :
    ∃ R : ℕ, Fits m R W s := by
  have hc := ((OnePoint.isOpen_iff_of_mem (X := ℂ) hp).1
    isClosed_closure.isOpen_compl).2
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨R, hR⟩ := exists_nat_ge r
  refine ⟨R, hi, fun x hx => ?_⟩
  cases x using OnePoint.rec with
  | infty => exact (hp hx).elim
  | coe z =>
    exact ⟨z, (closedBall_subset_closedBall hR) (hr (by simpa using hx)), rfl⟩

theorem covered_whole {m R : ℕ} {J : AuxiliaryField}
    (hv : ValidSystem false (walls false J)) (hcov : Covered (m + 1) R (walls false J))
    (h : PlaneField) {B : Set ℂ} (hB : B ⊆ closedBall (0 : ℂ) m) :
    ∃ W b, S16.WholeWallAround (h, J) B
      ⟨ball 0 ((R : ℝ) + 1), isOpen_ball⟩ W b := by
  obtain ⟨W, s, hW, hi, ho⟩ := hcov
  have hvalid := (hv.1 W hW).1
  have hside : ∃ b : Bool, (if b then Side.left else Side.right) = s := by
    cases s
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  obtain ⟨b, hb⟩ := hside
  refine ⟨W, b, ?_⟩
  simp only [S16.WholeWallAround, hb]
  refine ⟨hW, hvalid, ?_, ?_, 1, zero_lt_one, ?_⟩
  · intro hp
    obtain ⟨z, _, hz⟩ := ho hp
    exact OnePoint.coe_ne_infty z hz
  · exact (union_subset ho ((side_trace_closure hvalid s).trans ho)).trans
      (image_mono (closedBall_subset_ball (by linarith)))
  · intro x hx z hz
    obtain ⟨y, hy, rfl⟩ := hz
    apply hi
    refine ⟨y, ?_, rfl⟩
    have hyx : dist y x ≤ 1 := hy
    have hx0 : dist x 0 ≤ (m : ℝ) := hB hx
    have htri := dist_triangle y x 0
    rw [mem_closedBall, Nat.cast_add, Nat.cast_one]
    linarith

/-- Only measurable, countably indexed buffers enter continuity of probability.
The compact set in the target may be nonmeasurable and need not be closed. -/
theorem exhaustion_of_ae_enclosure (hh : S10.U6_1h)
    (henclose : ∀ m : ℕ, ∀ᵐ J ∂auxiliaryLaw, ∃ W s,
      Occurs (walls false J) W ∧ pole ∉ closure (W.side s) ∧
        pt '' closedBall (0 : ℂ) m ⊆ W.side s) : I01.WholeWallExhaustion := by
  intro h B hB
  obtain ⟨r, hr⟩ := hB.subset_closedBall (0 : ℂ)
  obtain ⟨m, hm⟩ := exists_nat_ge r
  have hBm : B ⊆ closedBall (0 : ℂ) m := hr.trans (closedBall_subset_closedBall hm)
  let A : ℕ → Set AuxiliaryField := fun R => {J | ¬ Covered (m + 1) R (walls false J)}
  have hmeas : ∀ R, MeasurableSet (A R) := fun R =>
    (((hh false).1.1) (measurableSet_covered (m + 1) R)).compl
  have hanti : Antitone A := fun R T hRT J hJ hR => hJ (covered_mono (m + 1) hRT hR)
  have hzero : auxiliaryLaw (⋂ R, A R) = 0 := by
    apply measure_mono_null (t := {J | ¬ ∃ R, Covered (m + 1) R (walls false J)})
    · intro J hJ hC
      obtain ⟨R, hR⟩ := hC
      exact (mem_iInter.1 hJ R) hR
    · apply ae_iff.1
      filter_upwards [henclose (m + 1)] with J hJ
      obtain ⟨W, s, hW, hp, hi⟩ := hJ
      obtain ⟨R, hR⟩ := bounded_side_fits hp hi
      exact ⟨R, W, s, hW, hR⟩
  have ht := tendsto_measure_iInter_atTop (fun R => (hmeas R).nullMeasurableSet) hanti
    ⟨0, measure_ne_top auxiliaryLaw (A 0)⟩
  rw [hzero] at ht
  let bad : ℕ → Set AuxiliaryField := fun R => {J | ¬ ∃ W b,
    S16.WholeWallAround (h, J) B ⟨ball 0 R, isOpen_ball⟩ W b}
  have hbound : ∀ R, auxiliaryLaw (bad (R + 1)) ≤ auxiliaryLaw (A R) := by
    intro R
    apply measure_mono_ae
    filter_upwards [(hh false).1.2.2] with J hv hbad hcov
    apply hbad
    simpa only [Nat.cast_add, Nat.cast_one] using covered_whole hv hcov h hBm
  have hz : Tendsto (fun R => auxiliaryLaw (bad (R + 1))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) hbound
  exact (tendsto_add_atTop_iff_nat 1).1 hz

#print axioms exhaustion_of_ae_enclosure
end CriticalFK.P706
