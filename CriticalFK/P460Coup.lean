import CriticalFK.P25Cpl

/-! P460: `P25.Rgn.coupling` (its proof) for a given kernel, because the same kernel gives the first line. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal
open SupercriticalConformalCovariance.BiLip.PortRev (inverse_conformal confPushTest_inverse_right)
open QuantumZipper (zeroGFFTestCov)
open LQGMetric (measurable_distOn_iff measurable_distOn_apply)
open scoped ENNReal Classical
namespace CriticalFK.P460
open S10 P25

variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))
  (hU : BoundedDisk U) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {a b : ℝ} {D : Ω → Set ℂ} {m : Ω → ℂ → ℝ}
include hφ hU

/-- `P25.Rgn.coupling` with its proof, for a given kernel with the Gaussian characters. -/
theorem coupling_of (hR : Rgn P a b D m) (c : ℝ) {N : Kernel Ω HField} (hN : IsMarkovKernel N)
    (hNc : ∀ ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂N ω = gc (D ω) (m ω) Φ) :
    TwoValuedCoupling U c a b
      ((P ⊗ₘ N).map fun q => (fU hφ c q.2, mkL U φ c (D q.1) (m q.1))) := by
  obtain ⟨B, hB⟩ := hR.bd
  have hmm : ∀ ω, Measurable (m ω) := fun ω => hR.mm.comp measurable_prodMk_left
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i2 : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have i3 : StandardBorelSpace Layer := P223.layer_standardBorel
  have hL := hR.measL hφ c
  have hX : Measurable fun q : Ω × HField => fU hφ c q.2 := (measurable_fU hφ c).comp measurable_snd
  have hf : Measurable fun q : Ω × HField => (fU hφ c q.2, mkL U φ c (D q.1) (m q.1)) :=
    hX.prodMk (hL.comp measurable_fst)
  have hcm : ∀ θ : Test U, Measurable fun T : Fld U => cis (T θ) := fun θ =>
    Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply θ)
  have hcis : ∀ u : ℝ, ‖cis u‖ ≤ 1 := fun u => (Complex.norm_exp_ofReal_mul_I u).le
  -- the characters over the events of the first coordinate
  have key : ∀ (θ : Test U) {S : Set Ω}, MeasurableSet S →
      ∫ q in S ×ˢ (univ : Set HField), cis (fU hφ c q.2 θ) ∂(P ⊗ₘ N) =
        ∫ ω in S, cis (∫ z, c * θ z) * gc (D ω) (m ω) (tH hφ θ) ∂P := by
    intro θ S hS
    have hi : Integrable (fun q : Ω × HField => cis (fU hφ c q.2 θ)) (P ⊗ₘ N) :=
      (integrable_const (1 : ℝ)).mono' ((hcm θ).comp hX).aestronglyMeasurable (ae_of_all _ fun q => hcis _)
    rw [Measure.setIntegral_compProd hS MeasurableSet.univ hi.integrableOn]
    refine setIntegral_congr_fun hS fun ω _ => ?_
    show ∫ u in univ, cis (fU hφ c u θ) ∂N ω = _
    rw [Measure.restrict_univ, ← hNc ω, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    show cis (fU hφ c u θ) = cis (∫ z, c * θ z) * Complex.exp (Complex.I * (u (tH hφ θ) : ℂ))
    rw [fU_apply]; unfold cis
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hadm := LQGMetric.zbAdmissible_of_isBounded hU.2
  refine ⟨inferInstance, ?_, ?_, fun S hS θ => ?_⟩
  · rw [Measure.map_map measurable_fst hf]
    show (P ⊗ₘ N).map (fun q => fU hφ c q.2) = _
    have p1 : IsProbabilityMeasure ((P ⊗ₘ N).map fun q => fU hφ c q.2) := inferInstance
    have p2 := P202.isProbability_gff hadm c
    refine InteractingSLE.Restart.ext_of_integral_cexp_ratComb fun k => ?_
    set θ : Test U := InteractingSLE.Restart.ratComb U k
    have ec : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) = cis x := fun x => by unfold cis; rw [mul_comm]
    simp only [ec]
    rw [P202.gff_char_const hadm c θ, integral_map hX.aemeasurable (hcm θ).aestronglyMeasurable]
    have h1 := key θ MeasurableSet.univ
    rw [univ_prod_univ, Measure.restrict_univ, Measure.restrict_univ, integral_const_mul, hR.id] at h1
    rw [h1]
    have h2 : greenCov (points U) θ θ = zeroGFFTestCov H (tH hφ θ) (tH hφ θ) := by
      have h := green_tH hφ (D := H) QuantumZipper.isOpen_H subset_rfl θ
      rwa [show φ '' H = points U from hφ.2.image_eq] at h
    rw [h2, ← integral_const_mul]
    unfold charGaussian cis gc
    rw [← Complex.exp_add]
    congr 1; simp only [zero_mul, integral_zero]; push_cast; ring
  · refine ae_map_of_ae hf ?_
    have h1 : ∀ᵐ q ∂(P ⊗ₘ N), volume (H \ D q.1) = 0 ∧ NI H (D q.1) := by
      have h2 : ∀ᵐ ω ∂(P ⊗ₘ N).map Prod.fst, volume (H \ D ω) = 0 ∧ NI H (D ω) := by
        rw [show (P ⊗ₘ N).map Prod.fst = P from Measure.fst_compProd P N]
        exact hR.full.and hR.ni
      exact ae_of_ae_map measurable_fst.aemeasurable h2
    filter_upwards [h1] with q hq
    exact ⟨mkL_valid hφ (hR.op _) (hR.sub _), mkL_null hφ (hR.op _) (hR.sub _) hq.1,
      mkL_conn hφ (hR.op _) (hR.sub _) hU hq.2, mkL_two hφ (hR.op _) (hR.sub _) (hR.two _)⟩
  · have hS' : MeasurableSet ((fun ω => mkL U φ c (D ω) (m ω)) ⁻¹' S) := hL hS
    have hv : Measurable fun A : Layer => greenCov (points U \ A.trace) θ θ := by
      have := measurable_greenH hφ (tH hφ θ)
      simp only [← greenH_eq hφ, tH_eq] at this
      exact this
    have hgm : Measurable fun A : Layer => charGaussian (∫ z, layerMean U A z * θ z)
        (greenCov (points U \ A.trace) θ θ) := by
      have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
      exact hcc.measurable.comp ((P202.measurable_mean θ).prodMk hv)
    rw [setIntegral_map (hS.preimage measurable_snd)
      (by exact ((hcm θ).comp measurable_fst).aestronglyMeasurable) hf.aemeasurable,
      setIntegral_map (hS.preimage measurable_snd)
      (by exact (hgm.comp measurable_snd).aestronglyMeasurable) hf.aemeasurable]
    have e : (fun q : Ω × HField => (fU hφ c q.2, mkL U φ c (D q.1) (m q.1))) ⁻¹' (Prod.snd ⁻¹' S) =
        ((fun ω => mkL U φ c (D ω) (m ω)) ⁻¹' S) ×ˢ (univ : Set HField) := by
      ext q; simp
    rw [e]
    have h1 := key θ hS'
    rw [show (∫ q in ((fun ω => mkL U φ c (D ω) (m ω)) ⁻¹' S) ×ˢ (univ : Set HField),
      cis ((fU hφ c q.2, mkL U φ c (D q.1) (m q.1)).1 θ) ∂(P ⊗ₘ N)) = _ from h1]
    have hv0 : ∀ A : Layer, 0 ≤ greenCov (points U \ A.trace) θ θ := fun A => by
      have := greenH_nonneg hφ A (tH hφ θ)
      rwa [← greenH_eq hφ, tH_eq] at this
    have hi : Integrable (fun q : Ω × HField => charGaussian
        (∫ z, layerMean U (mkL U φ c (D q.1) (m q.1)) z * θ z)
        (greenCov (points U \ (mkL U φ c (D q.1) (m q.1)).trace) θ θ)) (P ⊗ₘ N) :=
      (integrable_const (1 : ℝ)).mono' (hgm.comp (hL.comp measurable_fst)).aestronglyMeasurable
        (ae_of_all _ fun q => P202.norm_charGaussian_le _ (hv0 _))
    rw [show (∫ q in ((fun ω => mkL U φ c (D ω) (m ω)) ⁻¹' S) ×ˢ (univ : Set HField), charGaussian
        (∫ z, layerMean U (fU hφ c q.2, mkL U φ c (D q.1) (m q.1)).2 z * θ z)
        (greenCov (points U \ (fU hφ c q.2, mkL U φ c (D q.1) (m q.1)).2.trace) θ θ) ∂(P ⊗ₘ N)) = _ from
        Measure.setIntegral_compProd hS' MeasurableSet.univ hi.integrableOn]
    refine setIntegral_congr_ae hS' ?_
    filter_upwards [hR.full] with ω hω _
    simp only [Measure.restrict_univ, integral_const, probReal_univ, one_smul]
    exact (char_layer hφ (hR.op ω) (hR.sub ω) (hmm ω) (hB ω) (hR.two ω) (hR.lc ω) hω c θ).symm

end CriticalFK.P460
