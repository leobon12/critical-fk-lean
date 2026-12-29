import CriticalFK.P209Markov
import Mathlib.Probability.Distributions.Gaussian.Real

/-! P209: the exterior bound. If the observable `F` and the lift `ℓ` are read off `B`,
then `|∫ F cis(ℓ φ)| ≤ exp(-G_B(φ,φ)/2) ∫ |F|`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric
open scoped ENNReal
namespace CriticalFK.P209

/-- Green variance in `B` of a plane test cut off at the boundary of `B`. -/
def cutVar (B : Window) (φ : PlaneTest) : ℝ :=
  QuantumZipper.zeroGFFTestCov B ((B : Set ℂ).indicator φ) ((B : Set ℂ).indicator φ)

theorem integral_cis_ext {B : Window} {Q : Measure PlaneField} [IsProbabilityMeasure Q]
    (hQ : CONF.IsZBExtField B (fun X : PlaneField => X) Q) (φ : PlaneTest) :
    0 ≤ cutVar B φ ∧ ∫ X, cis (X φ) ∂Q = Real.exp (-(cutVar B φ) / 2) := by
  have hev : Measurable fun X : PlaneField => X φ := GFFInv.measurable_pair φ
  have hg : HasGaussianLaw (fun X : PlaneField => X φ) Q := hQ.gaussian.hasGaussianLaw_eval φ
  have hv : Var[fun X : PlaneField => X φ; Q] = cutVar B φ := by
    rw [← covariance_self hev.aemeasurable]
    exact hQ.covariance_eq φ φ
  have hn : 0 ≤ cutVar B φ := hv ▸ variance_nonneg _ _
  refine ⟨hn, ?_⟩
  have hl := hg.map_eq_gaussianReal
  rw [hQ.centered φ, hv] at hl
  have h1 := charFun_gaussianReal (μ := 0) (v := (cutVar B φ).toNNReal) 1
  rw [← hl, charFun_apply_real,
    integral_map hev.aemeasurable (by fun_prop)] at h1
  have e : (fun X : PlaneField => cis (X φ)) =
      fun X => Complex.exp (((1 : ℝ) : ℂ) * ((X φ : ℝ) : ℂ) * Complex.I) := by
    funext X; simp [cis]
  rw [e, h1]
  rw [Real.coe_toNNReal _ hn]
  congr 1
  push_cast
  ring

theorem measurable_cis : Measurable cis := by unfold cis; fun_prop

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := by
  unfold cis; exact Complex.norm_exp_ofReal_mul_I x

/-- The bound at one deterministic window. The locality hypothesis is pointwise on a
conull set of fields. -/
theorem exterior_bound {B U : Window} (hB : ZBAdmissible B)
    (hBU : Disjoint (closure (points B)) (points U)) (hU : (points U).Nonempty)
    {F : S10.AuxiliaryField → ℂ} {ℓ : S10.AuxiliaryField → PlaneField}
    (hF : AEStronglyMeasurable F S10.auxiliaryLaw) (hℓ : AEMeasurable ℓ S10.auxiliaryLaw)
    {C : ℝ} (hC : ∀ᵐ J ∂S10.auxiliaryLaw, ‖F J‖ ≤ C)
    {G : Set S10.AuxiliaryField} (hG : ∀ᵐ J ∂S10.auxiliaryLaw, J ∈ G)
    (hlift : ∀ J ∈ G, F J ≠ 0 → reduceField S10.commonPeriod (ℓ J) = J)
    (hloc : ∀ J ∈ G, ∀ J' ∈ G, S10.localField U J = S10.localField U J' → F J = F J' ∧
      (F J ≠ 0 → ∀ χ : PlaneTest, tsupport χ ⊆ points U → ℓ J χ = ℓ J' χ))
    (φ : PlaneTest) :
    ‖∫ J, F J * cis (ℓ J φ) ∂S10.auxiliaryLaw‖ ≤
      Real.exp (-(cutVar B φ) / 2) * ∫ J, ‖F J‖ ∂S10.auxiliaryLaw := by
  obtain ⟨ρ, hρ, hρU⟩ := exists_unit_test hU
  obtain ⟨Q₁, Q₂, h1, h2, hlaw, hX, hX0⟩ := exists_resample hB hBU hU
  set r := S10.commonPeriod with hr
  have hr0 : 0 < r := S10.commonPeriod_pos
  let S : PlaneField × PlaneField → S10.AuxiliaryField := fun p => reduceField r (p.1 + p.2)
  have hS : Measurable S := (IGBlueprint.Lib.N21_2.measurable_reduce r).comp
    (GFFInv.measurable_distC_iff.2 fun φ =>
      ((GFFInv.measurable_pair φ).comp measurable_fst).add
        ((GFFInv.measurable_pair φ).comp measurable_snd))
  have hmp : MeasurePreserving S (Q₁.prod Q₂) S10.auxiliaryLaw := ⟨hS, hlaw⟩
  let Φ : PlaneField × PlaneField → ℂ := fun p => F (S p) * cis (ℓ (S p) φ - p.2 φ)
  have hFS : AEStronglyMeasurable (fun p => F (S p)) (Q₁.prod Q₂) :=
    hF.comp_measurePreserving hmp
  have hℓS : AEMeasurable (fun p => ℓ (S p) φ) (Q₁.prod Q₂) :=
    (GFFInv.measurable_pair φ).comp_aemeasurable (hℓ.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)
  have hsnd : Measurable fun p : PlaneField × PlaneField => p.2 φ :=
    (GFFInv.measurable_pair φ).comp measurable_snd
  have hΦ : AEStronglyMeasurable Φ (Q₁.prod Q₂) :=
    hFS.mul (measurable_cis.comp_aemeasurable (hℓS.sub hsnd.aemeasurable)).aestronglyMeasurable
  have hbound : ∀ᵐ p ∂Q₁.prod Q₂, ‖F (S p)‖ ≤ C := hmp.quasiMeasurePreserving.ae hC
  have hGS : ∀ᵐ p ∂Q₁.prod Q₂, S p ∈ G := hmp.quasiMeasurePreserving.ae hG
  -- the exterior part does not see the second coordinate
  have hsame : ∀ R X X' : PlaneField, S (R, X) ∈ G → S (R, X') ∈ G →
      (∀ χ : PlaneTest, tsupport χ ⊆ points U → X χ = 0) →
      (∀ χ : PlaneTest, tsupport χ ⊆ points U → X' χ = 0) →
      Φ (R, X) = Φ (R, X') ∧ F (S (R, X)) = F (S (R, X')) := by
    intro R X X' hg hg' hx hx'
    have hU1 : ∃ ψ : Test U, mass ψ = 1 := IGBlueprint.Lib.N21_2Fin.exists_mass_one (V := U) hU
    have hT1 : ∃ ψ : PlaneTest, mass ψ = 1 := ⟨ρ, hρ⟩
    have htest : ∀ ψ : Test U, tsupport (asTest (⊤ : Window) ψ) ⊆ points U := fun ψ => by
      have e : (asTest (⊤ : Window) ψ : ℂ → ℝ) = ψ := by
        rw [IGBlueprint.Lib.N2_3R.asTest_eq le_top]
        funext z
        simp [IGBlueprint.Lib.N2_3R.incl, TestFunction.monoCLM_apply]
      rw [e]; exact ψ.tsupport_subset
    have hloceq : S10.localField U (S (R, X)) = S10.localField U (S (R, X')) := by
      show (reduceField r (R + X)).part U = (reduceField r (R + X')).part U
      rw [IGBlueprint.Lib.N21_2.part_reduce hr0 le_top hρ,
        IGBlueprint.Lib.N21_2.part_reduce hr0 le_top hρ]
      congr 1
      refine DFunLike.ext _ _ fun ψ => ?_
      rw [IGBlueprint.Lib.N2_3R.restrictField_apply le_top,
        IGBlueprint.Lib.N2_3R.restrictField_apply le_top]
      show R _ + X _ = R _ + X' _
      rw [hx _ (htest ψ), hx' _ (htest ψ)]
    obtain ⟨hFF, hℓℓ⟩ := hloc _ hg _ hg' hloceq
    refine ⟨?_, hFF⟩
    by_cases h0 : F (S (R, X)) = 0
    · simp only [Φ]; rw [← hFF, h0, zero_mul, zero_mul]
    have h0' : F (S (R, X')) ≠ 0 := hFF ▸ h0
    obtain ⟨j, hj⟩ := IGBlueprint.Lib.N21_2.reduce_eq_iff_window.1 (hlift _ hg h0).symm
    obtain ⟨j', hj'⟩ := IGBlueprint.Lib.N21_2.reduce_eq_iff_window.1 (hlift _ hg' h0').symm
    have a1 : ∀ χ : PlaneTest, ℓ (S (R, X)) χ = R χ + X χ + j * r * mass χ := fun χ => by
      rw [hj, IGBlueprint.Lib.N21_2.shift_apply_window]; rfl
    have a2 : ∀ χ : PlaneTest, ℓ (S (R, X')) χ = R χ + X' χ + j' * r * mass χ := fun χ => by
      rw [hj', IGBlueprint.Lib.N21_2.shift_apply_window]; rfl
    have hjj : (j : ℝ) * r = j' * r := by
      have := hℓℓ h0 ρ hρU
      rw [a1, a2, hx ρ hρU, hx' ρ hρU, hρ] at this
      linarith
    simp only [Φ]
    rw [hFF, a1, a2, hjj]
    congr 2
    ring
  have hsec : ∀ᵐ R ∂Q₁, ‖∫ X, F (S (R, X)) * cis (ℓ (S (R, X)) φ) ∂Q₂‖ ≤
      Real.exp (-(cutVar B φ) / 2) * ∫ X, ‖F (S (R, X))‖ ∂Q₂ := by
    filter_upwards [Measure.ae_ae_of_ae_prod hGS] with R hR
    have hgood := hR.and hX0
    obtain ⟨X', hX'⟩ := hgood.exists
    have e1 : (fun X => F (S (R, X)) * cis (ℓ (S (R, X)) φ)) =ᵐ[Q₂]
        fun X => Φ (R, X') * cis (X φ) := by
      filter_upwards [hgood] with X hx
      rw [← (hsame R X X' hx.1 hX'.1 hx.2 hX'.2).1]
      simp only [Φ]
      rw [mul_assoc, ← IGBlueprint.Lib.N21_2.cis_add, sub_add_cancel]
    have e2 : (fun X => ‖F (S (R, X))‖) =ᵐ[Q₂] fun _ => ‖F (S (R, X'))‖ := by
      filter_upwards [hgood] with X hx
      rw [(hsame R X X' hx.1 hX'.1 hx.2 hX'.2).2]
    rw [integral_congr_ae e1, integral_congr_ae e2, integral_const_mul,
      (integral_cis_ext hX φ).2, integral_const, norm_mul]
    simp only [Φ, norm_mul, norm_cis, mul_one, probReal_univ, one_smul]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_comm _ _).le
  have iF : Integrable (fun p => ‖F (S p)‖) (Q₁.prod Q₂) :=
    (Integrable.of_bound hFS C hbound).norm
  have iZ : Integrable (fun p => F (S p) * cis (ℓ (S p) φ)) (Q₁.prod Q₂) := by
    refine Integrable.of_bound (hFS.mul
      (measurable_cis.comp_aemeasurable hℓS).aestronglyMeasurable) C ?_
    filter_upwards [hbound] with p hp
    rwa [norm_mul, norm_cis, mul_one]
  have t1 : ∫ J, F J * cis (ℓ J φ) ∂S10.auxiliaryLaw =
      ∫ p, F (S p) * cis (ℓ (S p) φ) ∂Q₁.prod Q₂ := by
    rw [← hlaw]
    exact integral_map hS.aemeasurable (hlaw ▸ hF.mul (measurable_cis.comp_aemeasurable
      ((GFFInv.measurable_pair φ).comp_aemeasurable hℓ)).aestronglyMeasurable)
  have t2 : ∫ J, ‖F J‖ ∂S10.auxiliaryLaw = ∫ p, ‖F (S p)‖ ∂Q₁.prod Q₂ := by
    rw [← hlaw]
    exact integral_map hS.aemeasurable (hlaw ▸ hF.norm)
  rw [t1, t2, integral_prod _ iZ, integral_prod _ iF, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact integral_mono_ae iZ.integral_prod_left.norm (iF.integral_prod_left.const_mul _) hsec

end CriticalFK.P209
