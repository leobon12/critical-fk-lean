import CriticalFK.P612DiskBoundary
import CriticalFK.P612Conjugate

/-! P612: equality of annular marks and the commuting physical charts. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
namespace CriticalFK.P612
open S49 ST3

theorem chart_root_norm {r : ℝ} {L : Loop} {p : ℂ} {a : ℂ → ℂ} {U : Set ℂ}
    (hs : L.trace ⊆ pt '' points pWin) (ha : RingChart r U (flat L.trace) p a) : ‖p‖ < 1 := by
  have hp : p ∈ flat L.trace := by
    rw [← ha.root, ← ha.edge]
    exact mem_image_of_mem a (by simp [S04.boundaryCircle])
  obtain ⟨z, hz, he⟩ := hs hp
  have he' := OnePoint.coe_injective he
  exact he' ▸ ((P615.points_ringWin 0) ▸ hz).2

theorem disk_rim_geometry {x y : Decor} {K K' : Set ℂ} {ξ ξ' w w' : ℂ} {φ : ℂ → ℂ}
    (Hh : FineLengths x.1) (Hk : FineLengths y.1)
    (hc : IsCompact K) (hs : K ⊆ H) (hc' : IsCompact K') (hs' : K' ⊆ H)
    (hw : w ∈ interior K) (hw' : w' ∈ interior K') (M : DMatch x y K K' ξ ξ' φ)
    {L L' : Loop} {p p' q q' : ℂ} {a b : ℂ → ℂ}
    (hL : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    (hL' : L'.IsSimple) (hsub' : L'.trace ⊆ pt '' points pWin) (h0' : S08.surroundsZero L')
    (hfr : rootH w '' flat L.trace = frontier K) (hfr' : rootH w' '' flat L'.trace = frontier K')
    (hp : rootH w p = ξ) (hp' : rootH w' p' = ξ')
    (ha : P615.FullChart ‖q‖ (outside pWin L) (flat L.trace) p a)
    (hb : P615.FullChart ‖q'‖ (outside pWin L') (flat L'.trace) p' b)
    (hbi : InjOn b (P615.cring ‖q'‖)) (hqa : a q = 1) (hqb : b q' = 1) :
    q = q' ∧ EqOn (fun z => φ (rootH w (a z))) (fun z => rootH w' (b z)) (ring ‖q‖) := by
  let F := diskCompare w w' (hs (interior_subset hw)) (hs' (interior_subset hw')) φ
  let f := localCoord F
  have hF := diskCompare_bij M.surf Hh Hk hc hs hw hc' hs' hw'
    hL hsub h0 hL' hsub' h0' hfr hfr'
  have hFdisc := fun z hz => diskCompare_disc_iff M.surf Hh Hk hc hs hw
    (hs' (interior_subset hw')) hL hsub h0 hfr (z := z) hz
  have hf := (plane_bij_of_sphere
    (restrict_disk_bij hL hsub h0 hL' hsub' h0' hF hFdisc)).1
  have hfc := plane_cont_of_sphere hF.mapsTo (diskCompare_cont M.surf Hh Hk hc hs hw
    (hs' (interior_subset hw')) hL hsub h0 hfr)
  have hfd := diskCompare_hol M.surf hc hs hw (hs' (interior_subset hw')) hL hsub h0 hfr
  have hfe := comparison_circle hL hsub hF hFdisc
  have hft := diskCompare_root M.surf hc hs hw (hs' (interior_subset hw')) hL hsub h0 hfr
    (chart_root_norm hsub ha.toRingChart) (chart_root_norm hsub' hb.toRingChart) hp hp' M.root.1
  have hat : Tendsto a (𝓝[ring ‖q‖] 1) (𝓝[outside pWin L] p) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, ?_⟩
    · rw [← ha.root]
      exact (ha.cont 1 (Or.inr (by simp [S04.boundaryCircle]))).mono subset_union_left
    · filter_upwards [self_mem_nhdsWithin] with z hz using ha.image ▸ mem_image_of_mem a hz
  have hfc' : ContinuousOn f (outside pWin L ∪ sphere 0 1) :=
    hfc.mono (union_subset (outside_sub_diskOutside L) (circle_outside hL hsub))
  obtain ⟨hr, he⟩ := normalized_annular_comparison ha hb hbi hfd hf hfc' hfe (hft.comp hat)
  have hq : q = q' := by
    apply hbi ⟨hr.ge, hr.le.trans hb.radius.2.le⟩ ⟨le_rfl, hb.radius.2.le⟩
    have hqcircle : q ∈ sphere (0 : ℂ) ‖q‖ := by simp
    rw [← he (Or.inr hqcircle)]
    change localCoord (diskCompare w w' (hs (interior_subset hw)) (hs' (interior_subset hw')) φ) (a q) = b q'
    rw [hqa, hqb]
    exact diskCompare_one M.surf Hh Hk hs _ _
  refine ⟨hq, fun z hz => ?_⟩
  have haz : a z ∈ outside pWin L := ha.image ▸ mem_image_of_mem a hz
  have hbz : b z ∈ outside pWin L' := by
    apply hb.image ▸ mem_image_of_mem b
    rwa [← hr]
  have hfa : F (pt (a z)) = pt (b z) :=
    ((plane_bij_of_sphere hF).2 (a z) (outside_sub_diskOutside L haz)).symm.trans
      (congrArg pt (he (Or.inl hz)))
  have hh := congrArg (rootChart w' (hs' (interior_subset hw'))) hfa
  change (diskChart w' _).symm (diskChart w' _ (atInfinity φ (rootChart w _ (pt (a z))))) =
    rootChart w' _ (pt (b z)) at hh
  rw [Homeomorph.symm_apply_apply,
    rootChart_pt _ (((P615.points_ringWin 0) ▸ haz.1).2),
    rootChart_pt _ (((P615.points_ringWin 0) ▸ hbz.1).2)] at hh
  exact OnePoint.coe_injective hh

end CriticalFK.P612
