import CriticalFK.F04ExitMeasurability

/-! A maximal inequality for the corner transform, from its prefix laws alone:
split the event by the last of finitely many times. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P751
open F04

/-- Some time of `J` before death has a prefix in the prescribed set. -/
def cornerHit (B : ℝ≥0 → Set CoordinatePath) (J : Set ℝ≥0) : Set LifetimePath :=
  {v | ∃ t ∈ J, (t : ℝ≥0∞) < v.1 ∧ stoppedPrefix t v.2.val ∈ B t}

def rawHit (z : ℝ × ℝ) (B : ℝ≥0 → Set CoordinatePath) (J : Set ℝ≥0) : Set CadlagPath :=
  {w | ∃ t ∈ J, (t : ℝ≥0∞) < quadrantExit (translatedPath z w) ∧
    stoppedPrefix t (translatedPath z w) ∈ B t}

theorem stoppedPrefix_le {s t : ℝ≥0} (h : s ≤ t) (w : CoordinatePath) :
    stoppedPrefix s (stoppedPrefix t w) = stoppedPrefix s w :=
  funext fun r => congrArg w (min_eq_left ((min_le_right r s).trans h))

/-- The prefix law, read on one event. -/
theorem prefix_event {P : Measure CadlagPath} {z : ℝ × ℝ} {Q : Measure LifetimePath}
    (hQ : IsCornerTransform P z Q) (t : ℝ≥0) {A : Set CoordinatePath} (hA : MeasurableSet A) :
    Q {v | (t : ℝ≥0∞) < v.1 ∧ stoppedPrefix t v.2.val ∈ A} =
      ∫⁻ w in {w | stoppedPrefix t (translatedPath z w) ∈ A}, survivingDensity z t w ∂P := by
  have h := congrArg (fun μ : Measure CoordinatePath => μ A) (hQ.2.2.2 t)
  have hm : Measurable (fun w => stoppedPrefix t (translatedPath z w)) :=
    (measurable_stoppedPrefix t).comp (measurable_translatedPath z)
  have hl := measurable_lifetime_prefix t
  rw [Measure.map_apply hl hA, Measure.map_apply hm hA,
    Measure.restrict_apply (hl hA), withDensity_apply _ (hm hA)] at h
  rw [show {v : LifetimePath | (t : ℝ≥0∞) < v.1 ∧ stoppedPrefix t v.2.val ∈ A} =
    (fun v : LifetimePath => stoppedPrefix t v.2.val) ⁻¹' A ∩ {v | (t : ℝ≥0∞) < v.1} from
      Set.ext fun v => and_comm]
  exact h

theorem nullMeasurable_survive (P : Measure CadlagPath) [SFinite P] (z : ℝ × ℝ) (t : ℝ≥0)
    {A : Set CoordinatePath} (hA : MeasurableSet A) :
    NullMeasurableSet {w | (t : ℝ≥0∞) < quadrantExit (translatedPath z w) ∧
      stoppedPrefix t (translatedPath z w) ∈ A} P :=
  (nullMeasurableSet_lt aemeasurable_const (aemeasurable_quadrantExit P z)).inter
    (((measurable_stoppedPrefix t).comp (measurable_translatedPath z)) hA).nullMeasurableSet

theorem single_le {P : Measure CadlagPath} [SFinite P] {z : ℝ × ℝ} {Q : Measure LifetimePath}
    (hQ : IsCornerTransform P z Q) (t : ℝ≥0) {A : Set CoordinatePath} (hA : MeasurableSet A)
    {C : ℝ≥0∞} (hC : ∀ f ∈ A, ENNReal.ofReal ((z.1 + z.2) ^ 2 * cornerH (f t)) ≤ C) :
    Q {v | (t : ℝ≥0∞) < v.1 ∧ stoppedPrefix t v.2.val ∈ A} ≤
      C * P {w | (t : ℝ≥0∞) < quadrantExit (translatedPath z w) ∧
        stoppedPrefix t (translatedPath z w) ∈ A} := by
  have hm : MeasurableSet {w | stoppedPrefix t (translatedPath z w) ∈ A} :=
    ((measurable_stoppedPrefix t).comp (measurable_translatedPath z)) hA
  rw [prefix_event hQ t hA, ← lintegral_indicator hm,
    ← lintegral_indicator_const₀ (nullMeasurable_survive P z t hA)]
  refine lintegral_mono fun w => ?_
  by_cases h1 : stoppedPrefix t (translatedPath z w) ∈ A
  · by_cases h2 : (t : ℝ≥0∞) < quadrantExit (translatedPath z w)
    · have h := hC _ h1
      simp only [stoppedPrefix, min_self] at h
      simpa [indicator, h1, h2, survivingDensity] using h
    · simp [indicator, h1, h2, survivingDensity]
  · simp [indicator, h1]

theorem maximal_finset {P : Measure CadlagPath} [SFinite P] {z : ℝ × ℝ}
    {Q : Measure LifetimePath} (hQ : IsCornerTransform P z Q)
    {B : ℝ≥0 → Set CoordinatePath} (hB : ∀ t, MeasurableSet (B t)) {C : ℝ≥0∞}
    (hC : ∀ t, ∀ f ∈ B t, ENNReal.ofReal ((z.1 + z.2) ^ 2 * cornerH (f t)) ≤ C)
    (J : Finset ℝ≥0) : Q (cornerHit B J) ≤ C * P (rawHit z B J) := by
  induction J using Finset.induction_on_max with
  | empty => simp [cornerHit]
  | insert m J hm ih =>
    let A : Set CoordinatePath := B m ∩ ⋂ t ∈ J, stoppedPrefix t ⁻¹' (B t)ᶜ
    have hA : MeasurableSet A := (hB m).inter
      (J.measurableSet_biInter fun t _ => measurable_stoppedPrefix t (hB t).compl)
    have h1 : cornerHit B (insert m J : Finset ℝ≥0) ⊆ cornerHit B J ∪
        {v | (m : ℝ≥0∞) < v.1 ∧ stoppedPrefix m v.2.val ∈ A} := by
      rintro v ⟨t, ht, hv, hb⟩
      by_cases hJ : v ∈ cornerHit B J
      · exact .inl hJ
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 ht) with rfl | ht
      · refine .inr ⟨hv, hb, mem_iInter₂.2 fun s hs => ?_⟩
        intro hh
        rw [stoppedPrefix_le (hm s hs).le] at hh
        exact hJ ⟨s, hs, (ENNReal.coe_lt_coe.2 (hm s hs)).trans hv, hh⟩
      · exact .inl ⟨t, ht, hv, hb⟩
    let N : Set CadlagPath := {w | (m : ℝ≥0∞) < quadrantExit (translatedPath z w) ∧
      stoppedPrefix m (translatedPath z w) ∈ A}
    have hd : Disjoint (rawHit z B J) N := by
      rw [disjoint_left]
      rintro w ⟨t, ht, -, hb⟩ ⟨-, -, hw⟩
      have := mem_iInter₂.1 hw t ht
      apply this
      rwa [stoppedPrefix_le (hm t ht).le]
    have h2 : rawHit z B J ∪ N ⊆ rawHit z B (insert m J : Finset ℝ≥0) := by
      rintro w (⟨t, ht, hw⟩ | ⟨hw, hb, -⟩)
      · exact ⟨t, Finset.mem_coe.2 (Finset.mem_insert_of_mem ht), hw⟩
      · exact ⟨m, Finset.mem_coe.2 (Finset.mem_insert_self m J), hw, hb⟩
    calc Q (cornerHit B (insert m J : Finset ℝ≥0))
        ≤ Q (cornerHit B J) + Q {v | (m : ℝ≥0∞) < v.1 ∧ stoppedPrefix m v.2.val ∈ A} :=
          (measure_mono h1).trans (measure_union_le _ _)
      _ ≤ C * P (rawHit z B J) + C * P N :=
          add_le_add ih (single_le hQ m hA fun f hf => hC m f hf.1)
      _ = C * P (rawHit z B J ∪ N) := by
          rw [measure_union₀ (nullMeasurable_survive P z m hA) hd.aedisjoint, mul_add]
      _ ≤ _ := by gcongr

/-- The maximal inequality along any sequence of times. -/
theorem maximal_range {P : Measure CadlagPath} [SFinite P] {z : ℝ × ℝ}
    {Q : Measure LifetimePath} (hQ : IsCornerTransform P z Q)
    {B : ℝ≥0 → Set CoordinatePath} (hB : ∀ t, MeasurableSet (B t)) {C : ℝ≥0∞}
    (hC : ∀ t, ∀ f ∈ B t, ENNReal.ofReal ((z.1 + z.2) ^ 2 * cornerH (f t)) ≤ C)
    (q : ℕ → ℝ≥0) : Q (cornerHit B (range q)) ≤ C * P (rawHit z B (range q)) := by
  have he : cornerHit B (range q) =
      ⋃ n : ℕ, cornerHit B ((Finset.range n).image q : Finset ℝ≥0) := by
    ext v
    rw [mem_iUnion]
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, h⟩
      exact ⟨n + 1, q n, Finset.mem_coe.2 (Finset.mem_image_of_mem q
        (Finset.mem_range.2 n.lt_succ_self)), h⟩
    · rintro ⟨n, t, ht, h⟩
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
      exact ⟨_, ⟨k, rfl⟩, h⟩
  have hmono : Monotone fun n : ℕ => cornerHit B ((Finset.range n).image q : Finset ℝ≥0) := by
    rintro n m hnm v ⟨t, ht, h⟩
    refine ⟨t, ?_, h⟩
    exact Finset.mem_coe.2 (Finset.image_subset_image (Finset.range_mono hnm)
      (Finset.mem_coe.1 ht))
  rw [he, hmono.measure_iUnion]
  refine iSup_le fun n => (maximal_finset hQ hB hC _).trans ?_
  gcongr
  rintro w ⟨t, ht, h⟩
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
  exact ⟨_, ⟨k, rfl⟩, h⟩

end CriticalFK.P751
