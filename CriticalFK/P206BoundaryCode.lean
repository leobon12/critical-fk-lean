import CriticalFK.P206PointRead

/-! A countable, measurable description of uniform boundary vanishing.
Continuity is used only after the sample has been fixed. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
namespace CriticalFK.P206

def BoundaryZeroCode (O : Set ℂ) (d u : ℂ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, ∀ j : ℕ,
    TopologicalSpace.denseSeq ℂ j ∈ O →
    d (TopologicalSpace.denseSeq ℂ j) < 1 / ((n : ℝ) + 1) →
    |u (TopologicalSpace.denseSeq ℂ j)| ≤ 1 / ((k : ℝ) + 1)

def BoundaryZero (O : Set ℂ) (d u : ℂ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z ∈ O, d z < δ → |u z| < ε

theorem measurableSet_boundaryZeroCode {X : Type} [MeasurableSpace X]
    {O : X → Set ℂ} {d u : X → ℂ → ℝ}
    (hO : ∀ z, MeasurableSet {x | z ∈ O x})
    (hd : ∀ z, Measurable (fun x => d x z))
    (hu : ∀ z, Measurable (fun x => u x z)) :
    MeasurableSet {x | BoundaryZeroCode (O x) (d x) (u x)} := by
  simp only [BoundaryZeroCode, setOf_forall, setOf_exists]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n =>
    MeasurableSet.iInter fun j => ?_
  convert (hO (TopologicalSpace.denseSeq ℂ j)).compl.union
    ((measurableSet_lt (hd (TopologicalSpace.denseSeq ℂ j))
      (measurable_const (a := 1 / ((n : ℝ) + 1)))).compl.union
      (measurableSet_le (hu _).abs measurable_const)) using 1
  ext x
  simp only [mem_iInter, mem_union, mem_compl_iff, mem_setOf_eq]
  tauto

theorem boundaryZeroCode_congr {O : Set ℂ} {d u v : ℂ → ℝ}
    (he : EqOn u v O) : BoundaryZeroCode O d u ↔ BoundaryZeroCode O d v := by
  constructor <;> intro h k <;> obtain ⟨n, hn⟩ := h k <;>
    refine ⟨n, fun j hj hd => ?_⟩
  · rw [← he hj]; exact hn j hj hd
  · rw [he hj]; exact hn j hj hd

theorem bound_of_dense_readings {O : Set ℂ} (hO : IsOpen O)
    {d u : ℂ → ℝ} (hd : Continuous d) (hu : ContinuousOn u O)
    {δ ε : ℝ}
    (hb : ∀ j : ℕ, TopologicalSpace.denseSeq ℂ j ∈ O →
      d (TopologicalSpace.denseSeq ℂ j) < δ →
      |u (TopologicalSpace.denseSeq ℂ j)| ≤ ε) :
    ∀ z ∈ O, d z < δ → |u z| ≤ ε := by
  intro z hz hdz
  by_contra h
  have hu' := (hu z hz).continuousAt (hO.mem_nhds hz)
  have he : {w | w ∈ O ∧ d w < δ ∧ ε < |u w|} ∈ 𝓝 z := by
    filter_upwards [hO.mem_nhds hz, hd.continuousAt.eventually_lt_const hdz,
      hu'.abs.eventually_const_lt (lt_of_not_ge h)] with w hw hdw huw
    exact ⟨hw, hdw, huw⟩
  obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).mem_nhds he
  exact (not_lt_of_ge (hb j hj.1 hj.2.1)) hj.2.2

theorem boundaryZeroCode_iff {O : Set ℂ} (hO : IsOpen O)
    {d u : ℂ → ℝ} (hd : Continuous d) (hu : ContinuousOn u O) :
    BoundaryZeroCode O d u ↔ BoundaryZero O d u := by
  constructor
  · intro h ε hε
    obtain ⟨k, hk⟩ :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε).exists
    obtain ⟨n, hn⟩ := h k
    exact ⟨1 / ((n : ℝ) + 1), by positivity, fun z hz hdz =>
      (bound_of_dense_readings hO hd hu hn z hz hdz).trans_lt hk⟩
  · intro h k
    obtain ⟨δ, hδ, hb⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨n, hn⟩ :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ).exists
    exact ⟨n, fun j hj hdj => (hb _ hj (hdj.trans hn)).le⟩

/-- Only the readings on the harmonicity domain matter. In particular the
arbitrary value of `limUnder` for divergent probes is never used. -/
theorem boundaryZeroCode_pointRead {O : Set ℂ} (hO : IsOpen O)
    {T : PlaneField} {m c d : ℂ → ℝ}
    (hm : Harmonic O m) (hr : Represents T O m)
    (hd : Continuous d) (hc : ContinuousOn c O) :
    BoundaryZeroCode O d (fun z => pointRead T z - c z) ↔
      BoundaryZero O d (fun z => m z - c z) := by
  rw [boundaryZeroCode_congr (show EqOn (fun z => pointRead T z - c z)
    (fun z => m z - c z) O from fun z hz => by
      dsimp only; rw [pointRead_eq hO hm hr hz])]
  exact boundaryZeroCode_iff hO hd
    ((show ContinuousOn m O from fun z hz =>
      (hm z hz).1.continuousAt.continuousWithinAt).sub hc)

end CriticalFK.P206
