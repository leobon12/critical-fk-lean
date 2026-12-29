import CriticalFK.P495ObservationCoupling

/-! P495: a side-preserving point coupling certifies the area inequalities. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495

section Transport
variable {X Y : Type} [MeasurableSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

theorem coupling_area_bound {Q : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (h₀ : Q.map Prod.fst = μ) (h₁ : Q.map Prod.snd = ν)
    {f : X → Y} (hf : Measurable f) {S : Set Y} (hS : MeasurableSet S)
    {ε : ℝ} {δ : ℝ≥0∞} {B : Set (X × Y)} (hb : Q B ≤ δ)
    (hgood : ∀ᵐ p ∂Q, p ∉ B → f p.1 ∈ S → p.2 ∈ S ∧ dist (f p.1) p.2 < ε) :
    ∀ A, IsClosed A → μ.map f (A ∩ S) ≤ ν (Metric.thickening ε A ∩ S) + δ := by
  intro A hA
  have hm := hf (hA.measurableSet.inter hS)
  have hn : MeasurableSet (Metric.thickening ε A ∩ S) :=
    Metric.isOpen_thickening.measurableSet.inter hS
  have hsub : {p : X × Y | f p.1 ∈ A ∩ S} ≤ᵐ[Q]
      Prod.snd ⁻¹' (Metric.thickening ε A ∩ S) ∪ B := by
    filter_upwards [hgood] with p hp hfp
    by_cases hpB : p ∈ B
    · exact Or.inr hpB
    · obtain ⟨hs, hd⟩ := hp hpB hfp.2
      exact Or.inl ⟨Metric.mem_thickening_iff.2 ⟨f p.1, hfp.1, by rwa [dist_comm]⟩, hs⟩
  calc
    μ.map f (A ∩ S) = Q {p | f p.1 ∈ A ∩ S} := by
      rw [Measure.map_apply hf (hA.measurableSet.inter hS), ← h₀,
        Measure.map_apply measurable_fst hm]
      rfl
    _ ≤ Q (Prod.snd ⁻¹' (Metric.thickening ε A ∩ S) ∪ B) := measure_mono_ae hsub
    _ ≤ Q (Prod.snd ⁻¹' (Metric.thickening ε A ∩ S)) + Q B := measure_union_le _ _
    _ = ν (Metric.thickening ε A ∩ S) + Q B := by
      rw [← Measure.map_apply measurable_snd hn, h₁]
    _ ≤ _ := add_le_add le_rfl hb

theorem colorNear_first {ε : ℝ} {S : Set Y} {f g : X → Y} {p : X × Y}
    (h : colorNear ε S f g p) (hp : f p.1 ∈ S) :
    p.2 ∈ S ∧ dist (f p.1) p.2 < ε := by
  refine ⟨h.1.mp hp, ?_⟩
  simpa only [splitMap, hp, ↓reduceIte] using h.2

theorem colorNear_second {ε : ℝ} {S T : Set Y} (hcover : S ∪ T = univ)
    {f g : X → Y} (hsame : ∀ x, f x ∈ T ↔ g x ∈ T) {p : X × Y}
    (hn : f p.1 ∉ S ∩ T) (h : colorNear ε S f g p) (hp : g p.1 ∈ T) :
    p.2 ∈ T ∧ dist (g p.1) p.2 < ε := by
  have hfs : f p.1 ∉ S := fun hs => hn ⟨hs, (hsame _).2 hp⟩
  have hps : p.2 ∉ S := fun hs => hfs (h.1.mpr hs)
  have hu : p.2 ∈ S ∪ T := hcover.symm ▸ mem_univ _
  refine ⟨hu.resolve_left hps, ?_⟩
  simpa only [splitMap, hfs, ↓reduceIte] using h.2

theorem color_coupling_area_bounds {Q : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (h₀ : Q.map Prod.fst = μ) (h₁ : Q.map Prod.snd = ν)
    {S T : Set Y} (hS : MeasurableSet S) (hT : MeasurableSet T) (hcover : S ∪ T = univ)
    {f g : X → Y} (hf : Measurable f) (hg : Measurable g)
    (hsame : ∀ x, f x ∈ T ↔ g x ∈ T) (hnull : μ (f ⁻¹' (S ∩ T)) = 0)
    {ε : ℝ} {δ : ℝ≥0∞} (hb : Q {p | ¬ colorNear ε S f g p} ≤ δ) :
    (∀ A, IsClosed A → μ.map f (A ∩ S) ≤ ν (Metric.thickening ε A ∩ S) + δ) ∧
    (∀ A, IsClosed A → μ.map g (A ∩ T) ≤ ν (Metric.thickening ε A ∩ T) + δ) := by
  constructor
  · apply coupling_area_bound h₀ h₁ hf hS hb
    exact ae_of_all _ fun p hp hs => colorNear_first (not_not.mp hp) hs
  · apply coupling_area_bound h₀ h₁ hg hT hb
    have hn : ∀ᵐ x ∂μ, f x ∉ S ∩ T := measure_eq_zero_iff_ae_notMem.1 hnull
    have hqn : ∀ᵐ p ∂Q, f p.1 ∉ S ∩ T :=
      ae_of_ae_map measurable_fst.aemeasurable (h₀.symm ▸ hn)
    filter_upwards [hqn] with p hp hgood hs
    exact colorNear_second hcover hsame hp (not_not.mp hgood) hs

end Transport
#print axioms coupling_area_bound
#print axioms color_coupling_area_bounds
end CriticalFK.P495
