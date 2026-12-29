import CriticalFK.P38ConformalCoupling
import CriticalFK.P201TrConn
import CriticalFK.P201Dir

/-! Transport through a conformal bijection of open domains. No extension
of the chart to their boundaries or to the whole sphere is required. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped Classical

namespace CriticalFK.P38
open S10

theorem conformalPullLayer_connected_plane {U V : Window}
    (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V) {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {A : Layer}
    (hc : IsConnected (A.trace ∪ (points V)ᶜ)) :
    IsConnected ((conformalPullLayer U V f A).trace ∪ (points U)ᶜ) := by
  let g := Function.invFunOn f (points U)
  have hg := Reversal.inverse_conformal hf
  have hgf (z : ℂ) (hz : z ∈ points U) : g (f z) = z :=
    hf.2.injOn.leftInvOn_invFunOn hz
  have hfg (z : ℂ) (hz : z ∈ points V) : f (g z) = z :=
    Function.invFunOn_eq (hf.2.surjOn hz)
  have H : P201.Ch V U V U g f :=
    ⟨le_rfl, le_rfl, hg, hf, hfg, hgf, fun _ hn => hn,
      fun C _ hC hCU => by rwa [inter_eq_left.2 hCU], by simp⟩
  have he : g '' (A.trace ∩ points V) = points U ∩ f ⁻¹' A.trace := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hg.2.mapsTo hw.2, by
        change f (g w) ∈ A.trace
        rw [hfg w hw.2]
        exact hw.1⟩
    · rintro ⟨hz, hA⟩
      exact ⟨f z, ⟨hA, hf.2.mapsTo hz⟩, hgf z hz⟩
  have ht : (P201.tr V U V U g f A).trace =
      (conformalPullLayer U V f A).trace := by
    change closure (g '' (A.trace ∩ points V)) ∪ frontier (points U) =
      frontier (points U) ∪ closure (points U ∩ f ⁻¹' A.trace)
    rw [he]
    exact union_comm _ _
  rw [← ht]
  exact P201.tr_conn H (fun _ hs hn => absurd hs hn)
    (hU.2.closure.subset (P201.tr_valid H).2) hc
    ((P201.dirichlet_iff1.1 hV).2.2.nonempty) ((P201.dirichlet_iff1.1 hU).2.2)

theorem twoValuedCoupling_conformal_plane {U V : Window}
    (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V) {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V)
    {c a b : ℝ} {P : Measure (Fld V × Layer)} (hP : TwoValuedCoupling V c a b P) :
    TwoValuedCoupling U c a b (P.map (conformalPullCoupling hf)) := by
  let T := conformalPullCoupling hf
  have hT : Measurable T := measurable_conformalPullCoupling hf
  have hL := measurable_conformalPullLayer hf
  have : IsProbabilityMeasure P := hP.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance,
    ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hT]
    change P.map (distPullback hf ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_distPullback hf) measurable_fst, hP.2.1,
      gff_map_distPullback_const (P202.admissible_of_dirichlet (Or.inl hU))
        (P202.admissible_of_dirichlet (Or.inl hV)) hf c]
  · apply (ae_map_iff hT.aemeasurable
      (measurable_snd (measurableSet_twoValued_support hU.2 c a b))).2
    filter_upwards [hP.2.2.1] with x hx
    exact ⟨conformalPullLayer_valid _ _ _ _, conformalPullLayer_null hf hx.2.1,
      conformalPullLayer_connected_plane hU hV hf hx.2.2.1,
      conformalPullLayer_labels hf hx.2.2.2⟩
  · intro B hB φ
    have hm : Measurable fun x : Fld U × Layer => cis (x.1 φ) :=
      (Lib.N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply φ)).comp
        measurable_fst
    rw [setIntegral_map (measurable_snd hB) hm.aestronglyMeasurable hT.aemeasurable,
      setIntegral_map (measurable_snd hB)
        (aestronglyMeasurable_layer_char (P.map T) φ) hT.aemeasurable]
    change (∫ x in Prod.snd ⁻¹' ((conformalPullLayer U V f) ⁻¹' B),
        cis (x.1 (confPushTest hf φ)) ∂P) =
      ∫ x in Prod.snd ⁻¹' ((conformalPullLayer U V f) ⁻¹' B),
        charGaussian (∫ z, layerMean U (conformalPullLayer U V f x.2) z * φ z)
          (greenCov (points U \ (conformalPullLayer U V f x.2).trace) φ φ) ∂P
    simp_rw [conformalPullLayer_mean_integral hf, conformalPullLayer_green hf]
    exact hP.2.2.2 _ (hL hB) (confPushTest hf φ)

theorem s43_twoValued_conformal_plane (h : S43.U6_1a)
    {U V : Window} (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V) {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V)
    (c a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b) :
    ∀ᵐ k ∂gffLaw V (fun _ => c),
      (twoValued U c a b (distPullback hf k)).trace =
        (conformalPullLayer U V f (twoValued V c a b k)).trace ∧
      ∀ n, CellIndex U (conformalPullLayer U V f (twoValued V c a b k)) n →
        (twoValued U c a b (distPullback hf k)).label n =
          (conformalPullLayer U V f (twoValued V c a b k)).label n := by
  have hF := (h.2.1 V (Or.inl hV) c a b ha hb hab).1
  have hP := twoValuedCoupling_conformal_plane hU hV hf hF.2
  have hu := (h.2.1 U (Or.inl hU) c a b ha hb hab).2 _ hP
  have hu' := ae_of_ae_map (measurable_conformalPullCoupling hf).aemeasurable hu
  have hu'' := ae_of_ae_map (measurable_id.prodMk hF.1).aemeasurable hu'
  filter_upwards [hu''] with k hk
  exact ⟨hk.1.symm, fun n hn => (hk.2 n hn).symm⟩

#print axioms conformalPullLayer_connected_plane
#print axioms twoValuedCoupling_conformal_plane
#print axioms s43_twoValued_conformal_plane

end CriticalFK.P38
