import CriticalFK.F04ReturnEstimate

/-! # Countable observation of excursions between two finite times. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

def Excursion (z : ℝ × ℝ) (ε : ℝ) (s t : ℝ≥0) (w : CadlagPath) : Prop :=
  ∃ u, s ≤ u ∧ u < t ∧ ε < pathPerimeter z u w

lemma excursion_iff_dense (z : ℝ × ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (s t : ℝ≥0) (w : CadlagPath) :
    Excursion z ε s t w ↔ ∃ k : ℕ, s ≤ TopologicalSpace.denseSeq ℝ≥0 k ∧
      TopologicalSpace.denseSeq ℝ≥0 k < t ∧
      ε < pathPerimeter z (TopologicalSpace.denseSeq ℝ≥0 k) w := by
  let X : ℝ≥0 → Unit → ℝ := fun u _ => pathPerimeter z u w
  let σ : Unit → ℝ≥0 := fun _ => s
  have hc : ∀ ω : Unit, IsRightContinuous (fun u => X u ω) := fun _ => perimeter_rightContinuous z w
  have he (u : ℝ≥0) : ε < afterStop X σ u () ↔ s ≤ u ∧ ε < pathPerimeter z u w := by
    by_cases hs : s ≤ u
    · simp [afterStop, σ, hs, X]
    · simp [afterStop, σ, hs, not_lt_of_ge hε]
  have hd := Entrance.dense_hit_iff (afterStop_rightContinuous hc σ)
    (isOpen_Ioi (a := ε)) () t
  simp only [mem_Ioi, he] at hd
  simpa only [Excursion, and_left_comm] using hd

lemma measurableSet_excursion {Ω : Type*} [MeasurableSpace Ω] (z : ℝ × ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) {s t : Ω → ℝ≥0} {w : Ω → CadlagPath}
    (hs : Measurable s) (ht : Measurable t) (hw : Measurable w) :
    MeasurableSet {ω | Excursion z ε (s ω) (t ω) (w ω)} := by
  have he : {ω | Excursion z ε (s ω) (t ω) (w ω)} =
      ⋃ k : ℕ, {ω | s ω ≤ TopologicalSpace.denseSeq ℝ≥0 k ∧
        TopologicalSpace.denseSeq ℝ≥0 k < t ω ∧
        ε < pathPerimeter z (TopologicalSpace.denseSeq ℝ≥0 k) (w ω)} := by
    ext ω
    simp only [mem_iUnion, mem_setOf_eq, excursion_iff_dense z hε]
  rw [he]
  apply MeasurableSet.iUnion
  intro k
  have hv : Measurable (fun ω => pathPerimeter z (TopologicalSpace.denseSeq ℝ≥0 k) (w ω)) := by
    have hm := ((measurable_pi_apply (TopologicalSpace.denseSeq ℝ≥0 k)).comp
      measurable_subtype_coe).comp hw
    exact (measurable_const.add hm.fst).add (measurable_const.add hm.snd)
  exact (measurableSet_le hs measurable_const).inter
    ((measurableSet_lt measurable_const ht).inter (measurableSet_lt measurable_const hv))

lemma excursion_stopPath {z : ℝ × ℝ} {ε : ℝ} {s t ρ : ℝ≥0} {w : CadlagPath}
    (ht : t ≤ ρ) : Excursion z ε s t (stopPath ρ w) ↔ Excursion z ε s t w := by
  constructor <;> rintro ⟨u, hsu, hut, hu⟩ <;> refine ⟨u, hsu, hut, ?_⟩
  · simpa only [pathPerimeter, stopPath_apply, min_eq_left (hut.le.trans ht)] using hu
  · simpa only [pathPerimeter, stopPath_apply, min_eq_left (hut.le.trans ht)] using hu

#print axioms measurableSet_excursion

end CriticalFK.F04.Localization
