import CriticalFK.P96Circle
import IGBlueprint.Lib.N79_1ImageAe

/-! P96. Null measurability of the raw events and transfer from the pinned law to the plane. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P96
open CriticalFK.S04

instance : IsProbabilityMeasure S01.wholePlaneLaw := P40.ReferenceObjects_of.1

theorem pinned_continuous :
    ∀ᵐ h ∂pinnedLaw, Continuous (fun p : ℝ × ℝ => semicircleAverage h p.1 p.2) := by
  obtain ⟨H, hH⟩ := exists_version
  have h1 : ∀ᵐ g ∂S01.wholePlaneLaw.map T4, ∃ h : PlaneField,
      (∀ t x, semicircleAverage (T4 h) t x = semi H t x h) ∧ T4 h = g := by
    apply IGBlueprint.Lib.N79_1Image.ae_map_of_standard measurable_T4.aemeasurable
    exact (ae_semi hH).mono fun h hh => ⟨h, hh, rfl⟩
  rw [pinnedLaw_eq]
  filter_upwards [h1] with g hg
  obtain ⟨h, hh, rfl⟩ := hg
  simp only [hh]
  exact continuous_semi hH h

theorem countable_dense_in (K : Set ℝ) : ∃ s ⊆ K, s.Countable ∧ K ⊆ closure s :=
  (TopologicalSpace.IsSeparable.of_separableSpace K).exists_countable_dense_subset

lemma exists_lt_iff_dense {K s : Set ℝ} (hs : s ⊆ K) (hK : K ⊆ closure s) {f : ℝ → ℝ}
    (hf : Continuous f) (u : ℝ) : (∃ z ∈ K, u < f z) ↔ ∃ z ∈ s, u < f z := by
  constructor
  · rintro ⟨z, hz, hu⟩
    obtain ⟨w, hw, hws⟩ := mem_closure_iff.1 (hK hz) _ (isOpen_lt continuous_const hf) hu
    exact ⟨w, hws, hw⟩
  · rintro ⟨z, hz, hu⟩
    exact ⟨z, hs hz, hu⟩

/-! ## The barrier -/

theorem barrier_compl_ae (y : ℝ) : ∃ S : Set PlaneField, MeasurableSet S ∧
    (barrier y)ᶜ =ᵐ[pinnedLaw] S := by
  obtain ⟨s, hs, hsc, hd⟩ := countable_dense_in enlargedInterval
  refine ⟨⋃ n : ℕ, ⋃ _ : 1 ≤ n, ⋃ z ∈ s, {h | 2 * (n : ℝ) + y < semicircleAverage h n z}, ?_, ?_⟩
  · exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      MeasurableSet.biUnion hsc fun z _ =>
        measurableSet_lt measurable_const (measurable_semicircle _ _)
  · filter_upwards [pinned_continuous] with h hh
    have hc : ∀ n : ℕ, Continuous fun z : ℝ => semicircleAverage h n z := fun n =>
      hh.comp (by fun_prop : Continuous fun z : ℝ => ((n : ℝ), z))
    apply propext
    change h ∉ barrier y ↔ h ∈ _
    simp only [barrier, mem_ofPred_eq, mem_iUnion, exists_prop, not_forall, not_le]
    exact exists_congr fun n => and_congr_right fun _ =>
      (by simpa only [exists_prop] using exists_lt_iff_dense hs hd (hc n) _)

theorem barrier_null (y : ℝ) : NullMeasurableSet (barrier y) pinnedLaw := by
  obtain ⟨S, hS, he⟩ := barrier_compl_ae y
  exact NullMeasurableSet.compl_iff.1 (hS.nullMeasurableSet.congr he.symm)

/-! ## The oscillation -/

/-- the window of centres -/
def oscWin (A : ℝ) (n : ℕ) (x : ℝ) : Set ℝ :=
  enlargedInterval ∩ Icc (x - A * Real.exp (-(n : ℝ))) (x + A * Real.exp (-(n : ℝ)))

theorem mem_oscWin {A : ℝ} (hA : 0 < A) (n : ℕ) {x : ℝ} (hx : x ∈ enlargedInterval) :
    x ∈ oscWin A n x := by
  have := mul_pos hA (Real.exp_pos (-(n : ℝ)))
  exact ⟨hx, by constructor <;> linarith⟩

theorem isCompact_oscWin (A : ℝ) (n : ℕ) (x : ℝ) : IsCompact (oscWin A n x) :=
  isCompact_Icc.inter isCompact_Icc

lemma lt_osc_iff {A : ℝ} (hA : 0 < A) (n : ℕ) {x : ℝ} (hx : x ∈ enlargedInterval) {h : PlaneField}
    (hc : Continuous fun z : ℝ => semicircleAverage h n z) (u : ℝ) :
    u < oscillation A n x h ↔
      ∃ z ∈ oscWin A n x, u < |semicircleAverage h n z - semicircleAverage h n x| := by
  have hf : Continuous fun z => |semicircleAverage h n z - semicircleAverage h n x| :=
    (hc.sub continuous_const).abs
  change u < sSup ((fun z => |semicircleAverage h n z - semicircleAverage h n x|) ''
    oscWin A n x) ↔ _
  rw [lt_csSup_iff ((isCompact_oscWin A n x).image hf).bddAbove
    ⟨_, mem_image_of_mem _ (mem_oscWin hA n hx)⟩]
  exact exists_mem_image

theorem osc_ae {A : ℝ} (hA : 0 < A) (n : ℕ) {x : ℝ} (hx : x ∈ enlargedInterval) (u : ℝ) :
    ∃ s ⊆ oscWin A n x, s.Countable ∧
      {h | u < oscillation A n x h} =ᵐ[pinnedLaw]
        ⋃ z ∈ s, {h | u < |semicircleAverage h n z - semicircleAverage h n x|} := by
  obtain ⟨s, hs, hsc, hd⟩ := countable_dense_in (oscWin A n x)
  refine ⟨s, hs, hsc, ?_⟩
  filter_upwards [pinned_continuous] with h hh
  have hc : Continuous fun z : ℝ => semicircleAverage h n z :=
    hh.comp (by fun_prop : Continuous fun z : ℝ => ((n : ℝ), z))
  apply propext
  change u < oscillation A n x h ↔ h ∈ _
  have hf : Continuous fun z => |semicircleAverage h n z - semicircleAverage h n x| :=
    (hc.sub continuous_const).abs
  rw [lt_osc_iff hA n hx hc, exists_lt_iff_dense hs hd hf]
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq]

theorem measurable_oscS (n : ℕ) (x u : ℝ) {s : Set ℝ} (hsc : s.Countable) :
    MeasurableSet (⋃ z ∈ s,
      {h : PlaneField | u < |semicircleAverage h n z - semicircleAverage h n x|}) :=
  MeasurableSet.biUnion hsc fun _ _ => measurableSet_lt measurable_const
    (continuous_abs.measurable.comp
      ((measurable_semicircle _ _).sub (measurable_semicircle _ _)))

/-! ## Integrals -/

theorem integral_pinned {H : ℝ → ℂ → PlaneField → ℝ} (hH : Version H) (n t x x' : ℝ) :
    ∫ h, (semicircleAverage h n x - semicircleAverage h t x') ^ 2 ∂pinnedLaw =
      ∫ h, (semi H n x h - semi H t x' h) ^ 2 ∂S01.wholePlaneLaw := by
  have hm : Measurable fun h => (semicircleAverage h n x - semicircleAverage h t x') ^ 2 :=
    ((measurable_semicircle _ _).sub (measurable_semicircle _ _)).pow_const 2
  rw [pinnedLaw_eq, integral_map measurable_T4.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_semi hH] with h hh
  simp only [hh]

theorem averageVariance_eq {H : ℝ → ℂ → PlaneField → ℝ} (hH : Version H) (t x : ℝ) :
    averageVariance t x = ∫ h, (semi H t x h) ^ 2 ∂S01.wholePlaneLaw := by
  unfold averageVariance
  rw [pinnedLaw_eq, integral_map measurable_T4.aemeasurable
    ((measurable_semicircle _ _).pow_const 2).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_semi hH] with h hh
  simp only [hh]

end CriticalFK.P96
