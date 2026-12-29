import CriticalFK.P25MeasL
import CriticalFK.P25Ker

/-! P25, existence: the coupling of the field with the layer of a random open set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal
open SupercriticalConformalCovariance.BiLip.PortRev (inverse_conformal confPushTest_inverse_right)
open QuantumZipper (zeroGFFTestCov)
open LQGMetric (measurable_distOn_iff measurable_distOn_apply)
open scoped ENNReal Classical
namespace CriticalFK.P25
open S10

section
variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))

/-- The test of the domain, seen in the half-plane. -/
def tH (θ : Test U) : HTest := confPushTest (inverse_conformal hφ) θ

theorem tH_eq (θ : Test U) : confPushTest hφ (tH hφ θ) = θ := confPushTest_inverse_right hφ θ

/-- The field of the domain from the field of the half-plane. -/
def fU (c : ℝ) (u : HField) : Fld U := distPullback (inverse_conformal hφ) u + regular U fun _ => c

theorem fU_apply (c : ℝ) (u : HField) (θ : Test U) : fU hφ c u θ = u (tH hφ θ) + ∫ z, c * θ z := by
  show u (confPushTest (inverse_conformal hφ) θ) + regular U (fun _ => c) θ = _
  rw [Lib.N25_2.regular_apply (P202.locInt_const c _)]; rfl

theorem measurable_fU (c : ℝ) : Measurable (fU hφ c) := by
  refine measurable_distOn_iff.2 fun θ => ?_
  simp only [fU_apply]
  exact (measurable_distOn_apply _).add_const _

theorem green_tH {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) (θ : Test U) :
    greenCov (φ '' D) θ θ = zeroGFFTestCov D (tH hφ θ) (tH hφ θ) := by
  have h := Lib.N4_1.greenCov_subdomain_transport hφ hDH hD (image_open hφ hD hDH) rfl
    (tH hφ θ) (tH hφ θ)
  rw [tH_eq] at h; exact h

theorem mean_tH {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) (m : ℂ → ℝ) (θ : Test U) :
    ∫ z in φ '' D, m (ig φ z) * θ z = ∫ z in D, m z * tH hφ θ z := by
  have hE := image_open hφ hD hDH
  rw [← integral_indicator hE.measurableSet, ← integral_indicator hD.measurableSet]
  have h := integral_mul_confPushTest hφ (tH hφ θ) ((φ '' D).indicator fun z => m (ig φ z))
  rw [tH_eq] at h
  have h1 : ∀ z, (φ '' D).indicator (fun z => m (ig φ z) * θ z) z =
      (φ '' D).indicator (fun z => m (ig φ z)) z * θ z := fun z => by
    by_cases hz : z ∈ φ '' D
    · rw [indicator_of_mem hz, indicator_of_mem hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
  simp_rw [h1]
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show (φ '' D).indicator (fun z => m (ig φ z)) (φ x) * tH hφ θ x = D.indicator (fun z => m z * tH hφ θ z) x
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx, indicator_of_mem (mem_image_of_mem _ hx), ig_left hφ (hDH hx)]
  · rw [indicator_of_notMem hx]
    by_cases hxH : x ∈ H
    · rw [indicator_of_notMem, zero_mul]
      rintro ⟨y, hy, e⟩
      exact hx (hφ.2.injOn (hDH hy) hxH e ▸ hy)
    · rw [image_eq_zero_of_notMem_tsupport fun h => hxH ((tH hφ θ).tsupport_subset h), mul_zero]

/-- **The character of the layer.** -/
theorem char_layer {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) {m : ℂ → ℝ} (hm : Measurable m) {B : ℝ}
    (hB : ∀ z, |m z| ≤ B) {a b : ℝ} (hv : ∀ z ∈ D, m z = -a ∨ m z = b) (hc : ContinuousOn m D)
    (h0 : volume (H \ D) = 0) (c : ℝ) (θ : Test U) :
    charGaussian (∫ z, layerMean U (mkL U φ c D m) z * θ z)
      (greenCov (points U \ (mkL U φ c D m).trace) θ θ) =
      cis (∫ z, c * θ z) * gc D m (tH hφ θ) := by
  have hθ : Integrable (θ : ℂ → ℝ) := θ.continuous.integrable_of_hasCompactSupport θ.hasCompactSupport
  have hE := image_open hφ hD hDH
  have hn := mkL_null hφ hD hDH h0 (m := m) (c := c)
  have e1 : ∫ z, layerMean U (mkL U φ c D m) z * θ z = (∫ z, c * θ z) + ∫ z in D, m z * tH hφ θ z := by
    rw [← mean_tH hφ hD hDH, ← integral_indicator hE.measurableSet, ← integral_add (hθ.const_mul c)]
    · refine integral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hn] with z hz
      by_cases hzU : z ∈ points U
      · have hzD : z ∈ φ '' D := by
          rw [← mkL_off hφ hD hDH (m := m) (c := c)]; exact ⟨hzU, fun h => hz ⟨h, hzU⟩⟩
        rw [indicator_of_mem hzD]
        obtain ⟨x, hx, rfl⟩ := hzD
        rw [mkL_mean hφ hD hDH hv hc hx, ig_left hφ (hDH hx)]; ring
      · have h1 : θ z = 0 := θ.zero_on_compl hzU
        rw [indicator_of_notMem fun h => hzU (img_sub hφ hD hDH h), h1]; ring
    · refine IntegrableOn.integrable_indicator ?_ hE.measurableSet
      have hgm : AEStronglyMeasurable (fun z => m (ig φ z)) (volume.restrict (φ '' D)) :=
        (hm.comp_aemeasurable (((ig_diff hφ).continuousOn.mono (img_sub hφ hD hDH)).aemeasurable
          hE.measurableSet)).aestronglyMeasurable
      exact hθ.integrableOn.bdd_mul (c := B) hgm (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact hB _)
  rw [e1, mkL_off hφ hD hDH, green_tH hφ hD hDH]
  unfold charGaussian cis gc
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

end

section
variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))
  (hU : BoundedDisk U) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {a b : ℝ} {D : Ω → Set ℂ} {m : Ω → ℂ → ℝ}
include hφ hU

/-- **The coupling** of the field with the layer of a random open set, with the characters of the
kernel. -/
theorem Rgn.coupling' (hR : Rgn P a b D m) (c : ℝ) : ∃ (N : Kernel Ω HField),
    IsMarkovKernel N ∧ (∀ ω (Φ : HTest),
      ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂N ω = gc (D ω) (m ω) Φ) ∧ TwoValuedCoupling U c a b
      ((P ⊗ₘ N).map fun q => (fU hφ c q.2, mkL U φ c (D q.1) (m q.1))) := by
  obtain ⟨B, hB⟩ := hR.bd
  have hmm : ∀ ω, Measurable (m ω) := fun ω => hR.mm.comp measurable_prodMk_left
  obtain ⟨N, hN, hNc⟩ := exists_kernel (fun ω => ⟨hR.op ω, hR.sub ω⟩) hmm hB hR.mgc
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
  refine ⟨N, hN, hNc, ⟨inferInstance, ?_, ?_, fun S hS θ => ?_⟩⟩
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

theorem Rgn.coupling (hR : Rgn P a b D m) (c : ℝ) : ∃ (N : Kernel Ω HField),
    IsMarkovKernel N ∧ TwoValuedCoupling U c a b
      ((P ⊗ₘ N).map fun q => (fU hφ c q.2, mkL U φ c (D q.1) (m q.1))) := by
  obtain ⟨N, h1, -, h2⟩ := hR.coupling' hφ hU c
  exact ⟨N, h1, h2⟩

end
end CriticalFK.P25
