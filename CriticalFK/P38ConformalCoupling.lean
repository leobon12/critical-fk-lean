import CriticalFK.P38ConformalCells
import CriticalFK.P38ConformalTopology

/-! Conformal covariance of the full two-valued coupling. The characteristic
identity tests through the closed set, so this also transports thinness. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped Classical

namespace CriticalFK.P38
open S10

theorem measurableSet_twoValued_support {U : Window}
    (hU : Bornology.IsBounded (points U)) (c a b : ℝ) :
    MeasurableSet {A : Layer | ValidLayer U A ∧
      volume (A.trace ∩ points U) = 0 ∧ IsConnected (A.trace ∪ (points U)ᶜ) ∧
      ∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b} := by
  have hr : MeasurableSet {A : Layer | P201.Reg U A} := by
    simpa only [preimage_ofPred_eq, id_eq, le_refl, true_and] using
      ((measurable_const (a := U)).prodMk (measurable_id (α := Layer))) (P201.meas_reg hU)
  have hl : MeasurableSet {A : Layer |
      ∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b} := by
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro n
    exact (((measurable_const (a := U)).prodMk measurable_id)
      (P202.measurableSet_cellIndex n)).imp
        ((measurableSet_eq_fun (P201.meas_lab n) measurable_const).union
          (measurableSet_eq_fun (P201.meas_lab n) measurable_const))
  convert hr.inter hl using 1
  ext A
  simp only [mem_ofPred_eq, mem_inter_iff, P201.Reg, P201.validLayer_iff]
  tauto

def conformalPullCoupling {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (x : Fld V × Layer) : Fld U × Layer :=
  (distPullback hf x.1, conformalPullLayer U V f x.2)

theorem measurable_conformalPullCoupling {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) : Measurable (conformalPullCoupling hf) :=
  ((measurable_distPullback hf).comp measurable_fst).prodMk
    ((measurable_conformalPullLayer hf).comp measurable_snd)

theorem aestronglyMeasurable_layer_char {U : Window}
    (P : Measure (Fld U × Layer)) (φ : Test U) :
    AEStronglyMeasurable (fun x : Fld U × Layer =>
      charGaussian (∫ z, layerMean U x.2 z * φ z)
        (greenCov (points U \ x.2.trace) φ φ)) P := by
  have hc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
    unfold charGaussian
    fun_prop
  have hm := hc.measurable.comp_aemeasurable
    ((P202.measurable_mean φ).aemeasurable.prodMk
      (P202.aemeasurable_off (P.map Prod.snd) φ))
  exact (hm.comp_measurable measurable_snd).aestronglyMeasurable

theorem twoValuedCoupling_conformal {U V : Window}
    (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V)
    (f : ST3.Sphere ≃ₜ ST3.Sphere)
    (hf : IsUniformization f (onSphere U) (onSphere V))
    {c a b : ℝ} {P : Measure (Fld V × Layer)} (hP : TwoValuedCoupling V c a b P) :
    TwoValuedCoupling U c a b (P.map (conformalPullCoupling (conformal_localCoord hf))) := by
  let hc := conformal_localCoord hf
  let T := conformalPullCoupling hc
  have hT : Measurable T := measurable_conformalPullCoupling hc
  have hL := measurable_conformalPullLayer hc
  have : IsProbabilityMeasure P := hP.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance,
    ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hT]
    change P.map (distPullback hc ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_distPullback hc) measurable_fst, hP.2.1,
      gff_map_distPullback_const (P202.admissible_of_dirichlet (Or.inl hU))
        (P202.admissible_of_dirichlet (Or.inl hV)) hc c]
  · apply (ae_map_iff hT.aemeasurable
      (measurable_snd (measurableSet_twoValued_support hU.2 c a b))).2
    filter_upwards [hP.2.2.1] with x hx
    exact ⟨conformalPullLayer_valid _ _ _ _, conformalPullLayer_null hc hx.2.1,
      conformalPullLayer_connected hU.2 hV.2 f hf hx.2.2.1,
      conformalPullLayer_labels hc hx.2.2.2⟩
  · intro B hB φ
    have hm : Measurable fun x : Fld U × Layer => cis (x.1 φ) :=
      (Lib.N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply φ)).comp
        measurable_fst
    rw [setIntegral_map (measurable_snd hB) hm.aestronglyMeasurable hT.aemeasurable,
      setIntegral_map (measurable_snd hB)
        (aestronglyMeasurable_layer_char (P.map T) φ) hT.aemeasurable]
    change (∫ x in Prod.snd ⁻¹' ((conformalPullLayer U V (localCoord f)) ⁻¹' B),
        cis (x.1 (confPushTest hc φ)) ∂P) =
      ∫ x in Prod.snd ⁻¹' ((conformalPullLayer U V (localCoord f)) ⁻¹' B),
        charGaussian (∫ z, layerMean U (conformalPullLayer U V (localCoord f) x.2) z * φ z)
          (greenCov (points U \ (conformalPullLayer U V (localCoord f) x.2).trace) φ φ) ∂P
    simp_rw [conformalPullLayer_mean_integral hc, conformalPullLayer_green hc]
    exact hP.2.2.2 _ (hL hB) (confPushTest hc φ)

theorem s43_twoValued_conformal (h : S43.U6_1a)
    {U V : Window} (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V)
    (f : ST3.Sphere ≃ₜ ST3.Sphere)
    (hf : IsUniformization f (onSphere U) (onSphere V))
    (c a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b) :
    ∀ᵐ k ∂gffLaw V (fun _ => c),
      (twoValued U c a b (distPullback (conformal_localCoord hf) k)).trace =
        (conformalPullLayer U V (localCoord f) (twoValued V c a b k)).trace ∧
      ∀ n, CellIndex U (conformalPullLayer U V (localCoord f) (twoValued V c a b k)) n →
        (twoValued U c a b (distPullback (conformal_localCoord hf) k)).label n =
          (conformalPullLayer U V (localCoord f) (twoValued V c a b k)).label n := by
  let hc := conformal_localCoord hf
  have hF := (h.2.1 V (Or.inl hV) c a b ha hb hab).1
  have hP := twoValuedCoupling_conformal hU hV f hf hF.2
  have hu := (h.2.1 U (Or.inl hU) c a b ha hb hab).2 _ hP
  have hu' := ae_of_ae_map (measurable_conformalPullCoupling hc).aemeasurable hu
  have hu'' := ae_of_ae_map (measurable_id.prodMk hF.1).aemeasurable hu'
  filter_upwards [hu''] with k hk
  exact ⟨hk.1.symm, fun n hn => (hk.2 n hn).symm⟩

#print axioms twoValuedCoupling_conformal
#print axioms s43_twoValued_conformal

end CriticalFK.P38
