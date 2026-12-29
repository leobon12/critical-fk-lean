import CriticalFK.P208MarkedBound
import CriticalFK.P208Normalize

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped ENNReal
namespace CriticalFK.P208
open S10

/-- A field readout on a weighted law is measurable on the original law
after its value at zero weight has been fixed. -/
theorem aemeasurable_density_mask {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {d : X → ℝ≥0∞} (hd : Measurable d) {f : X → Y}
    (hf : AEMeasurable f (μ.withDensity d)) (y₀ : Y) :
    AEMeasurable (fun x => if d x = 0 then y₀ else f x) μ := by
  classical
  have hzero : MeasurableSet {x | d x = 0} :=
    measurableSet_eq_fun hd measurable_const
  have hmeas : Measurable (fun x => if d x = 0 then y₀ else hf.mk f x) :=
    measurable_const.piecewise hzero hf.measurable_mk
  refine hmeas.aemeasurable.congr ?_
  have he := (ae_withDensity_iff hd).mp hf.ae_eq_mk
  filter_upwards [he] with x hx
  by_cases h : d x = 0
  · simp [h]
  · simp [h, hx h]

theorem aestronglyMeasurable_density_smul {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X}
    {d : X → ℝ≥0∞} (hd : Measurable d) (hdt : ∀ x, d x ≠ ∞)
    {f : X → E} (hf : AEStronglyMeasurable f (μ.withDensity d)) :
    AEStronglyMeasurable (fun x => (d x).toReal • f x) μ := by
  have he : (fun x => ((d x).toNNReal : ℝ≥0∞)) = d :=
    funext fun x => ENNReal.coe_toNNReal (hdt x)
  have hf' : AEStronglyMeasurable f
      (μ.withDensity fun x => ((d x).toNNReal : ℝ≥0∞)) := by rwa [he]
  exact (aestronglyMeasurable_withDensity_iff hd.ennreal_toNNReal).mp hf'

/-- The compact exterior estimate for a finite local counting intensity.
The zero-intensity case is included; normalization does not create any
additional observations in this inequality. -/
theorem finite_kernel_exterior_bound {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z]
    {B U : Window} (hB : ZBAdmissible B)
    (hBU : Disjoint (closure (points B)) (points U)) (hU : (points U).Nonempty)
    (κ : Kernel (LocalAuxiliaryField U) Z) [IsFiniteKernel κ]
    {F : AuxiliaryField × Z → ℂ} {ℓ : AuxiliaryField × Z → PlaneField}
    (hF : AEStronglyMeasurable F
      (auxiliaryLaw.compProd (κ.comap (localField U) (localField_measurable U))))
    (hℓ : AEMeasurable ℓ
      (auxiliaryLaw.compProd (κ.comap (localField U) (localField_measurable U))))
    {C : ℝ} (hC : ∀ᵐ x ∂auxiliaryLaw.compProd
      (κ.comap (localField U) (localField_measurable U)), ‖F x‖ ≤ C)
    {G : Set (AuxiliaryField × Z)} (hG : ∀ᵐ x ∂auxiliaryLaw.compProd
      (κ.comap (localField U) (localField_measurable U)), x ∈ G)
    (hlift : ∀ x ∈ G, F x ≠ 0 → reduceField commonPeriod (ℓ x) = x.1)
    (hloc : ∀ z J J', (J, z) ∈ G → (J', z) ∈ G →
      localField U J = localField U J' → F (J, z) = F (J', z) ∧
        (F (J, z) ≠ 0 → ∀ χ : PlaneTest, tsupport χ ⊆ points U →
          ℓ (J, z) χ = ℓ (J', z) χ))
    (φ : PlaneTest) :
    ‖∫ x, F x * cis (ℓ x φ) ∂auxiliaryLaw.compProd
      (κ.comap (localField U) (localField_measurable U))‖ ≤
      Real.exp (-(P209.cutVar B φ) / 2) * ∫ x, ‖F x‖ ∂auxiliaryLaw.compProd
        (κ.comap (localField U) (localField_measurable U)) := by
  classical
  let z₀ : Z := Classical.choice inferInstance
  let ρ := probabilityKernel κ z₀
  let μ := auxiliaryLaw.compProd (ρ.comap (localField U) (localField_measurable U))
  let d : AuxiliaryField × Z → ℝ≥0∞ := fun x => κ (localField U x.1) univ
  have hd : Measurable d := (κ.measurable_coe MeasurableSet.univ).comp
    ((localField_measurable U).comp measurable_fst)
  have hdt : ∀ x, d x ≠ ∞ := fun _ => measure_ne_top _ _
  have hde : auxiliaryLaw.compProd (κ.comap (localField U) (localField_measurable U)) =
      μ.withDensity d := by
    have hρ : probabilityKernel
        (κ.comap (localField U) (localField_measurable U)) z₀ =
        ρ.comap (localField U) (localField_measurable U) := by
      ext J A hA
      rfl
    simpa only [hρ, μ, d, Kernel.comap_apply] using compProd_probabilityKernel auxiliaryLaw
      (κ.comap (localField U) (localField_measurable U)) z₀
  rw [hde] at hF hℓ hC hG ⊢
  let F' : AuxiliaryField × Z → ℂ := fun x => (d x).toReal • F x
  let ℓ' : AuxiliaryField × Z → PlaneField := fun x => if d x = 0 then 0 else ℓ x
  let G' : Set (AuxiliaryField × Z) := {x | d x ≠ 0 → x ∈ G}
  have hF' : AEStronglyMeasurable F' μ := aestronglyMeasurable_density_smul hd hdt hF
  have hℓ' : AEMeasurable ℓ' μ := aemeasurable_density_mask hd hℓ 0
  have hG' : ∀ᵐ x ∂μ, x ∈ G' := (ae_withDensity_iff hd).mp hG
  have hC' : ∀ᵐ x ∂μ, ‖F' x‖ ≤ κ.bound.toReal * max C 0 := by
    filter_upwards [(ae_withDensity_iff hd).mp hC] with x hx
    dsimp only [F']
    rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    by_cases hz : d x = 0
    · simp only [hz, ENNReal.toReal_zero, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _)
    · exact mul_le_mul
        (ENNReal.toReal_mono κ.bound_lt_top.ne (κ.measure_le_bound _ _))
        ((hx hz).trans (le_max_left _ _)) (norm_nonneg _) ENNReal.toReal_nonneg
  have hlift' : ∀ x ∈ G', F' x ≠ 0 → reduceField commonPeriod (ℓ' x) = x.1 := by
    intro x hx hne
    have hd0 : d x ≠ 0 := by
      intro hz
      apply hne
      simp [F', hz]
    have hF0 : F x ≠ 0 := by
      intro hz
      apply hne
      simp [F', hz]
    simpa only [ℓ', if_neg hd0] using hlift x (hx hd0) hF0
  have hloc' : ∀ z J J', (J, z) ∈ G' → (J', z) ∈ G' →
      localField U J = localField U J' → F' (J, z) = F' (J', z) ∧
        (F' (J, z) ≠ 0 → ∀ χ : PlaneTest, tsupport χ ⊆ points U →
          ℓ' (J, z) χ = ℓ' (J', z) χ) := by
    intro z J J' hJ hJ' he
    have hdJ : d (J, z) = d (J', z) := by simp only [d, he]
    by_cases hz : d (J, z) = 0
    · have hz' := hdJ.symm.trans hz
      simp [F', hz, hz']
    · have hz' : d (J', z) ≠ 0 := by rwa [← hdJ]
      obtain ⟨h1, h2⟩ := hloc z J J' (hJ hz) (hJ' hz') he
      refine ⟨by simp only [F', hdJ, h1], ?_⟩
      intro hne χ hχ
      have hF0 : F (J, z) ≠ 0 := by
        intro h0
        apply hne
        simp [F', h0]
      simpa only [ℓ', if_neg hz, if_neg hz'] using h2 hF0 χ hχ
  have hb := local_kernel_exterior_bound hB hBU hU ρ hF' hℓ' hC' hG' hlift' hloc' φ
  rw [integral_withDensity_eq_integral_toReal_smul hd
      (ae_of_all _ fun x => (hdt x).lt_top),
    integral_withDensity_eq_integral_toReal_smul hd
      (ae_of_all _ fun x => (hdt x).lt_top)]
  have he1 : (fun x => (d x).toReal • (F x * cis (ℓ x φ))) =
      (fun x => F' x * cis (ℓ' x φ)) := by
    funext x
    by_cases hz : d x = 0
    · simp [F', ℓ', hz]
    · simp only [F', ℓ', if_neg hz, smul_mul_assoc]
  have he2 : (fun x => (d x).toReal • ‖F x‖) = (fun x => ‖F' x‖) := by
    funext x
    simp only [F', norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, smul_eq_mul]
  rw [he1, he2]
  exact hb

end CriticalFK.P208
