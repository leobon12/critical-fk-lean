import CriticalFK.P1205Defs
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N25_2FieldBasics

/-! P1205: a distribution is determined inside a window by countably many cut-off tests; and
adding a recorded variable to conditional Gaussian characters. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1205
open S10 IGBlueprint.Lib.N21_2

/-- Multiplication by a smooth function is continuous on tests. -/
def mulL (χ : PlaneTest) : PlaneTest →L[ℝ] PlaneTest :=
  TestFunction.limitCLM ℝ (fun φ => cutT φ χ)
    (fun _ hK => (TestFunction.ofSupportedInCLM ℝ hK).comp
      (ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) χ.contDiff))
    (fun _ _ _ => by ext; rfl)

theorem mulL_apply (χ φ : PlaneTest) : mulL χ φ = cutT φ χ := rfl

theorem cutT_apply {U : Window} (φ : Test U) (χ : PlaneTest) (z : ℂ) :
    cutT φ χ z = φ z * χ z := rfl

theorem cutT_smul {U : Window} (a : ℝ) (φ : Test U) (χ : PlaneTest) :
    cutT (a • φ) χ = a • cutT φ χ := by
  refine TestFunction.ext fun z => ?_
  show a * φ z * χ z = a * (φ z * χ z)
  ring

theorem cutT_eq {U : Window} {φ : Test U} {χ : PlaneTest} (h : ∀ z ∈ tsupport φ, χ z = 1) :
    cutT φ χ = φ := by
  refine TestFunction.ext fun z => ?_
  rw [cutT_apply]
  by_cases hz : z ∈ tsupport φ
  · rw [h z hz, mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

theorem tsupport_cutT {U : Window} (φ : Test U) (χ : PlaneTest) : tsupport (cutT φ χ) ⊆ tsupport χ :=
  tsupport_mul_subset_right

/-- Inside `D` the inner part of a field is the field. -/
theorem inn_eq {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ) {D U : Window}
    (hD : Bornology.IsBounded (points D)) {φ : Test U} (hφ : tsupport φ ⊆ points D) (h : Fld U) :
    inn χ D φ h = h φ := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [hχ.compact D hD _ φ.hasCompactSupport.isCompact hφ] with k hk
  rw [cutT_eq hk]

/-- Countably many tests determine a density inside `D`. -/
theorem fld_dense {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ) {D : Window}
    (hD : Bornology.IsBounded (points D)) {T : PlaneField} {u : ℂ → ℝ} (hu : LocallyIntegrable u)
    (h : ∀ j k, T (cutT (LQGMetric.comb ⊤ j) (χ k D)) =
      ∫ z, u z * cutT (LQGMetric.comb ⊤ j) (χ k D) z)
    {φ : PlaneTest} (hφ : tsupport φ ⊆ points D) : T φ = ∫ z, u z * φ z := by
  obtain ⟨k, hk⟩ := (hχ.compact D hD _ φ.hasCompactSupport.isCompact hφ).exists
  obtain ⟨c, hc⟩ := exists_comb_tendsto_all φ
  have h1 := ((mulL (χ k D)).continuous.tendsto φ).comp hc
  rw [mulL_apply, cutT_eq hk] at h1
  have hR (ψ : PlaneTest) : regular ⊤ u ψ = ∫ z, u z * ψ z :=
    Lib.N25_2.regular_apply (hu.locallyIntegrableOn _) ψ
  have hT := (T.continuous.tendsto φ).comp h1
  have h2 := ((regular ⊤ u).continuous.tendsto φ).comp h1
  rw [← hR φ]
  refine tendsto_nhds_unique hT (h2.congr fun n => ?_)
  exact (hR _).trans (h (c n) k).symm

/-- Equal integrals on all events give equal integrals against all bounded weights. -/
theorem integral_weight {Ω : Type} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0) {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g : Ω → ℂ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hgm : StronglyMeasurable[m] g)
    (he : ∀ E : Set Ω, MeasurableSet[m] E → (∫ x in E, f x ∂μ) = ∫ x in E, g x ∂μ)
    {G : Ω → ℂ} (hG : StronglyMeasurable[m] G) {C : ℝ} (hC : ∀ x, ‖G x‖ ≤ C) :
    ∫ x, G x * f x ∂μ = ∫ x, G x * g x ∂μ := by
  have h1 : g =ᵐ[μ] μ[f | m] := ae_eq_condExp_of_forall_setIntegral_eq hm hf
    (fun _ _ _ => hg.integrableOn) (fun s hs _ => (he s hs).symm) hgm.aestronglyMeasurable
  have hGf : Integrable (fun x => G x * f x) μ :=
    hf.bdd_mul (hG.mono hm).aestronglyMeasurable (ae_of_all _ hC)
  have h2 := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hG hGf hf
  rw [← integral_condExp hm (f := fun x => G x * f x)]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with x h3 h4
  rw [h3]
  exact h4

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem charGaussian_add (y a v : ℝ) : charGaussian (y + a) v = cis y * charGaussian a v := by
  unfold cis charGaussian
  rw [← Complex.exp_add]
  push_cast
  ring_nf

/-- A recorded variable may be added to a variable with conditional Gaussian characters. -/
theorem char_add {X : Type} {ℰ : MeasurableSpace X} [mX : MeasurableSpace X] (hℰ : ℰ ≤ mX)
    {M : Measure X} {V Y a v : X → ℝ} (hV : Measurable V) (hY : Measurable[ℰ] Y)
    (ha : Measurable[ℰ] a) (hv : Measurable[ℰ] v) (hv0 : ∀ᵐ x ∂M, 0 ≤ v x)
    (h : ∀ F : Set X, MeasurableSet[ℰ] F → M F < ∞ →
      (∫ x in F, cis (V x) ∂M) = ∫ x in F, charGaussian (a x) (v x) ∂M)
    {E : Set X} (hE : MeasurableSet[ℰ] E) (hf : M E < ∞) :
    (∫ x in E, cis (Y x + V x) ∂M) = ∫ x in E, charGaussian (Y x + a x) (v x) ∂M := by
  have : IsFiniteMeasure (M.restrict E) := ⟨by rw [Measure.restrict_apply_univ]; exact hf⟩
  have hc : Measurable cis := Lib.N27_1Fin.cis_cont.measurable
  have hg : Measurable[ℰ] fun x => charGaussian (a x) (v x) :=
    P201.charG_cont.measurable.comp (ha.prodMk hv)
  simp only [cis_add, charGaussian_add]
  refine integral_weight hℰ (f := fun x => cis (V x)) (G := fun x => cis (Y x))
    (g := fun x => charGaussian (a x) (v x)) ?_ ?_ (Measurable.stronglyMeasurable hg)
    (fun F hF => ?_) (Measurable.stronglyMeasurable (hc.comp hY)) (C := 1)
    (fun x => (Lib.N27_1Fin.norm_cis_one _).le)
  · exact Integrable.of_bound (hc.comp hV).aestronglyMeasurable 1
      (ae_of_all _ fun x => (Lib.N27_1Fin.norm_cis_one _).le)
  · refine Integrable.of_bound (hg.mono hℰ le_rfl).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_of_ae hv0] with x hx
    exact P201.norm_charG hx
  · rw [Measure.restrict_restrict (hℰ _ hF)]
    exact h _ (hF.inter hE) ((measure_mono inter_subset_right).trans_lt hf)

end CriticalFK.P1205
