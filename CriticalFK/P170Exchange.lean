import CriticalFK.P65SamplingIntegrals
import CriticalFK.P46ChartReads
import CriticalFK.P49ResamplingAlgebra
import CriticalFK.P49Sampling
import CriticalFK.S33StatementsEnds
import CriticalFK.ST3Sphere

/-! P170: two fresh area samples of the sphere state may be taken as two of its marks. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P170
open ST2

/-- A function of the area read after the three marks are put at the standard places. -/
def marked (U : SphereProbability → ℝ≥0∞) (μ : SphereProbability) (p : Fin 3 → Sphere) : ℝ≥0∞ :=
  if DistinctMarks p then U (reembeddedArea (normalizingMap p) μ) else 0

theorem ae_three {μ : Measure Sphere} [IsProbabilityMeasure μ] {Q : (Fin 3 → Sphere) → Prop}
    (h : ∀ᵐ p ∂threeAreaMarks μ, Q p) : ∀ᵐ r ∂μ, ∀ᵐ x ∂μ, ∀ᵐ z ∂μ, Q ![x, z, r] := by
  have h3 : Measurable (fun q : Sphere × (Sphere × Sphere) => ![q.1, q.2.1, q.2.2]) :=
    P65.measurable_triple_map measurable_fst measurable_snd.fst measurable_snd.snd
  have h1 := ae_of_ae_map h3.aemeasurable h
  have hs : MeasurePreserving (fun q : Sphere × (Sphere × Sphere) => (q.2.1, (q.2.2, q.1)))
      (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
    (measurePreserving_prodAssoc μ μ μ).comp Measure.measurePreserving_swap
  have h2 := hs.quasiMeasurePreserving.ae h1
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with r hr
  exact Measure.ae_ae_of_ae_prod hr

theorem marked_comp {U : SphereProbability → ℝ≥0∞} {μ : SphereProbability} {f : Sphere ≃ₜ Sphere}
    (hf : IsMobius f) (q : Fin 3 → Sphere) :
    marked U (reembeddedArea f μ) q = marked U μ (fun i => f (q i)) := by
  unfold marked
  rw [P65.distinctMarks_comp_iff]
  split_ifs with hq
  · rw [P46.normalizingMap_comp f hf hq, P49.reembeddedArea_comp]
  · rfl

/-- Integration of a marked function over two samples from a transported measure. -/
theorem marked_two {U : SphereProbability → ℝ≥0∞} {μ : SphereProbability} {f : Sphere ≃ₜ Sphere}
    (hf : IsMobius f) {r : Sphere} (hr : f pole = r) :
    ∫⁻ x, ∫⁻ y, marked U (reembeddedArea f μ) ![x, y, pole] ∂(reembeddedArea f μ : Measure Sphere)
        ∂(reembeddedArea f μ : Measure Sphere) =
      ∫⁻ x, ∫⁻ y, marked U μ ![x, y, r] ∂(μ : Measure Sphere) ∂(μ : Measure Sphere) := by
  have hm (g : Sphere → ℝ≥0∞) : ∫⁻ x, g x ∂(reembeddedArea f μ : Measure Sphere) =
      ∫⁻ x, g (f.symm x) ∂(μ : Measure Sphere) := by
    rw [P49.reembeddedArea_exact]
    exact lintegral_map_equiv g f.symm.toMeasurableEquiv
  rw [hm]
  refine lintegral_congr fun x => ?_
  rw [hm]
  refine lintegral_congr fun y => ?_
  rw [marked_comp hf]
  congr 1
  funext i
  fin_cases i <;> simp [hr]

theorem measurable_marked {U : SphereProbability → ℝ≥0∞} (hU : Measurable U) :
    Measurable (fun x : State × (Fin 3 → Sphere) => marked U x.1.2 x.2) := by
  have h2 : Measurable (fun s : State => s.2) := continuous_snd.measurable
  exact Measurable.ite (measurable_snd P11.measurableSet_distinct)
    (hU.comp (h2.comp P46.measurable_resampledState)) measurable_const

theorem measurable_two {U : SphereProbability → ℝ≥0∞} (hU : Measurable U) :
    Measurable (fun s : State => ∫⁻ x, ∫⁻ y, marked U s.2 ![x, y, pole]
      ∂(s.2 : Measure Sphere) ∂(s.2 : Measure Sphere)) := by
  let κ : Kernel State Sphere := ⟨fun s => (s.2 : Measure Sphere),
    P48.measurable_probability_coe.comp continuous_snd.measurable⟩
  have : IsMarkovKernel κ := ⟨fun s => s.2.prop⟩
  have h1 : Measurable (fun q : (State × Sphere) × Sphere => marked U q.1.1.2 ![q.1.2, q.2, pole]) :=
    (measurable_marked hU).comp (measurable_fst.fst.prodMk
      (P65.measurable_triple_map measurable_fst.snd measurable_snd measurable_const))
  have h2 : Measurable (fun q : State × Sphere => ∫⁻ y, marked U q.1.2 ![q.2, y, pole] ∂κ q.1) := by
    simpa only [Kernel.comap_apply] using h1.lintegral_kernel_prod_right'
      (κ := κ.comap Prod.fst measurable_fst)
  exact h2.lintegral_kernel_prod_right' (κ := κ)

variable {γ : ℝ}

/-- Two samples put at the first two places. -/
def pairInt (γ : ℝ) (Ψ : SubcriticalSample → ℝ≥0∞) (q : PlaneField × Sphere) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ z, Ψ (q.1, ![x, z, q.2]) ∂P65.normalizedArea γ q.1 ∂P65.normalizedArea γ q.1

theorem measurable_pairInt {Ψ : SubcriticalSample → ℝ≥0∞} (hΨ : Measurable Ψ) :
    Measurable (pairInt γ Ψ) := by
  have hm : Measurable (fun q : ((PlaneField × Sphere) × Sphere) × Sphere =>
      Ψ (q.1.1.1, ![q.1.2, q.2, q.1.1.2])) :=
    hΨ.comp (measurable_fst.fst.fst.prodMk
      (P65.measurable_triple_map measurable_fst.snd measurable_snd measurable_fst.fst.snd))
  have hm1 : Measurable (fun q : (PlaneField × Sphere) × Sphere =>
      ∫⁻ z, Ψ (q.1.1, ![q.2, z, q.1.2]) ∂P65.normalizedArea γ q.1.1) := by
    simpa only [Kernel.comap_apply] using hm.lintegral_kernel_prod_right'
      (κ := (P65.normalizedArea γ).comap (fun q : (PlaneField × Sphere) × Sphere => q.1.1)
        measurable_fst.fst)
  have hm2 : Measurable (fun q : PlaneField × Sphere => ∫⁻ x, ∫⁻ z, Ψ (q.1, ![x, z, q.2])
      ∂P65.normalizedArea γ q.1 ∂P65.normalizedArea γ q.1) := by
    simpa only [Kernel.comap_apply] using hm1.lintegral_kernel_prod_right'
      (κ := (P65.normalizedArea γ).comap Prod.fst measurable_fst)
  exact hm2

instance three_prob (μ : Measure Sphere) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (threeAreaMarks μ) :=
  (Measure.isProbabilityMeasure_map_iff (P65.measurable_triple_map measurable_fst
    measurable_snd.fst measurable_snd.snd).aemeasurable).2 inferInstance

theorem samples_lintegral (hS : SubcriticalSetup γ) {Ψ : SubcriticalSample → ℝ≥0∞}
    (hΨ : Measurable Ψ) : ∫⁻ s, Ψ s ∂subcriticalSamples γ =
      ∫⁻ f, ∫⁻ r, pairInt γ Ψ (f, r) ∂originalArea γ f ∂ordinarySphere γ := by
  have h : ∫⁻ s, Ψ s ∂subcriticalSamples γ = ∫⁻ f, ∫⁻ s, Ψ s
      ∂(threeAreaMarks (originalArea γ f)).map (fun p => (f, p)) ∂ordinarySphere γ :=
    Measure.lintegral_bind hS.mark_kernel_measurable.aemeasurable hΨ.aemeasurable
  rw [h]
  refine lintegral_congr_ae ?_
  filter_upwards [hS.raw_area_one] with f hf
  have : IsProbabilityMeasure (originalArea γ f) := ⟨hf⟩
  have hm : Measurable (fun p : Fin 3 → Sphere => Ψ (f, p)) := hΨ.comp measurable_prodMk_left
  rw [lintegral_map hΨ measurable_prodMk_left, P65.lintegral_threeAreaMarks_reordered _ hm]
  simp only [pairInt]
  rw [P65.normalizedArea_at_one hf]

/-- In a sample, the first two marks may be drawn again. -/
theorem samples_pair (hS : SubcriticalSetup γ) {Ψ : SubcriticalSample → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ s, pairInt γ Ψ (s.1, s.2 2) ∂subcriticalSamples γ = ∫⁻ s, Ψ s ∂subcriticalSamples γ := by
  have hJ' : Measurable (fun s : SubcriticalSample => pairInt γ Ψ (s.1, s.2 2)) :=
    (measurable_pairInt hΨ).comp (measurable_fst.prodMk ((measurable_pi_apply 2).comp measurable_snd))
  rw [samples_lintegral hS hJ', samples_lintegral hS hΨ]
  refine lintegral_congr_ae ?_
  filter_upwards [hS.raw_area_one] with f hf
  have : IsProbabilityMeasure (P65.normalizedArea γ f) := by
    rw [P65.normalizedArea_at_one hf]; exact ⟨hf⟩
  refine lintegral_congr fun r => ?_
  have e : ∀ x z : Sphere, (![x, z, r] : Fin 3 → Sphere) 2 = r := fun _ _ => rfl
  conv_lhs => rw [pairInt]
  simp only [e, lintegral_const, measure_univ, mul_one]

/-- The unit area of a sample as a probability. -/
def rawArea (γ : ℝ) (h : PlaneField) : SphereProbability := probabilityVersion (originalArea γ h)

theorem rawArea_coe {h : PlaneField} (hh : originalArea γ h univ = 1) :
    (rawArea γ h : Measure Sphere) = originalArea γ h := by
  have : IsProbabilityMeasure (originalArea γ h) := ⟨hh⟩
  exact P49.probabilityVersion_exact _ this

theorem samples_raw (hS : SubcriticalSetup γ) :
    ∀ᵐ s ∂subcriticalSamples γ, originalArea γ s.1 univ = 1 := by
  have hm : MeasurableSet {f : PlaneField | originalArea γ f univ = 1} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp (P65.measurable_originalArea γ))
      (measurableSet_singleton 1)
  refine P11.ae_bind_of_measurable hS.mark_kernel_measurable.aemeasurable (measurable_fst hm) ?_
  filter_upwards [hS.raw_area_one] with f hf
  have : IsProbabilityMeasure (originalArea γ f) := ⟨hf⟩
  exact MoT.S15O3.ae_map_law measurable_prodMk_left.aemeasurable (ae_of_all _ fun _ => hf)

theorem state_area (hS : SubcriticalSetup γ) : ∀ᵐ s ∂subcriticalSamples γ,
    (subcriticalState γ s).2 = reembeddedArea (normalizingMap s.2) (rawArea γ s.1) := by
  filter_upwards [hS.exact_area, hS.measure_identity, samples_raw hS] with s h1 h2 h3
  refine Subtype.ext ?_
  change ((subcriticalState γ s).2 : Measure Sphere) = (reembeddedArea _ _ : Measure Sphere)
  rw [h1, h2.2, P49.reembeddedArea_exact, rawArea_coe h3]

/-- **Two samples of the state replace the two finite marks.** -/
theorem exchange (hS : SubcriticalSetup γ) {U : SphereProbability → ℝ≥0∞} (hU : Measurable U) :
    ∫⁻ s, ∫⁻ x, ∫⁻ y, marked U s.2 ![x, y, pole] ∂(s.2 : Measure Sphere)
        ∂(s.2 : Measure Sphere) ∂(subcriticalLaw γ : Measure State) =
      ∫⁻ s, U s.2 ∂(subcriticalLaw γ : Measure State) := by
  have h2 : Measurable (fun s : State => s.2) := continuous_snd.measurable
  have hst := P65.measurable_subcriticalState γ
  set Ψ : SubcriticalSample → ℝ≥0∞ := fun s =>
    if DistinctMarks s.2 then U (subcriticalState γ s).2 else 0 with hΨd
  have hΨ : Measurable Ψ := Measurable.ite (measurable_snd P11.measurableSet_distinct)
    (hU.comp (h2.comp hst)) measurable_const
  -- the marked function agrees with its measurable version off a null set
  have hV : ∀ᵐ s ∂subcriticalSamples γ, marked U (rawArea γ s.1) s.2 = Ψ s := by
    filter_upwards [state_area hS] with s h1
    unfold marked
    rw [hΨd]
    simp only [h1]
  set N := toMeasurable (subcriticalSamples γ) {s | ¬ marked U (rawArea γ s.1) s.2 = Ψ s}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : subcriticalSamples γ N = 0 := by rw [measure_toMeasurable]; exact hV
  have hind : Measurable (N.indicator (1 : SubcriticalSample → ℝ≥0∞)) := measurable_one.indicator hN
  have h3 := samples_pair hS hind
  rw [lintegral_indicator_one hN, hN0] at h3
  have hpair : Measurable (fun s : SubcriticalSample =>
      pairInt γ (N.indicator (1 : SubcriticalSample → ℝ≥0∞)) (s.1, s.2 2)) :=
    (measurable_pairInt hind).comp
      (measurable_fst.prodMk ((measurable_pi_apply 2).comp measurable_snd))
  have h4 := (lintegral_eq_zero_iff hpair).1 h3
  have h5 : ∀ᵐ s ∂subcriticalSamples γ,
      ∫⁻ x, ∫⁻ y, marked U (subcriticalState γ s).2 ![x, y, pole]
        ∂((subcriticalState γ s).2 : Measure Sphere) ∂((subcriticalState γ s).2 : Measure Sphere) =
      pairInt γ Ψ (s.1, s.2 2) := by
    filter_upwards [h4, state_area hS, samples_raw hS, hS.fresh_marks_distinct] with s k1 k2 k3 k4
    rw [k2, marked_two (normalizingMap_spec k4).1 ((normalizingMap_spec k4).2 2), rawArea_coe k3,
      pairInt, P65.normalizedArea_at_one k3]
    have hm1 : Measurable (fun q : Sphere × Sphere =>
        N.indicator (1 : SubcriticalSample → ℝ≥0∞) (s.1, ![q.1, q.2, s.2 2])) :=
      hind.comp (measurable_const.prodMk
        (P65.measurable_triple_map measurable_fst measurable_snd measurable_const))
    have : IsProbabilityMeasure (originalArea γ s.1) := ⟨k3⟩
    change ∫⁻ x, ∫⁻ z, N.indicator (1 : SubcriticalSample → ℝ≥0∞) (s.1, ![x, z, s.2 2])
      ∂P65.normalizedArea γ s.1 ∂P65.normalizedArea γ s.1 = 0 at k1
    rw [P65.normalizedArea_at_one k3, lintegral_eq_zero_iff hm1.lintegral_prod_right'] at k1
    refine lintegral_congr_ae ?_
    filter_upwards [k1] with x hx
    have hx' := (lintegral_eq_zero_iff (hm1.comp measurable_prodMk_left)).1 hx
    refine lintegral_congr_ae ?_
    filter_upwards [hx'] with z hz
    by_contra hne
    have : (s.1, ![x, z, s.2 2]) ∈ N := subset_toMeasurable _ _ hne
    simp [indicator_of_mem this] at hz
  have hU2 : Measurable (fun s : State => U s.2) := hU.comp h2
  rw [hS.exact_law, lintegral_map (measurable_two hU) hst, lintegral_map hU2 hst,
    lintegral_congr_ae h5, samples_pair hS hΨ]
  refine lintegral_congr_ae ?_
  filter_upwards [hS.fresh_marks_distinct] with s hs
  rw [hΨd]
  simp only [hs, ite_true]

end CriticalFK.P170
