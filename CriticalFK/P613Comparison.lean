import CriticalFK.P613Data

/-! P613: the conformal comparison outside the inner loop. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49 ST3 InteractingSLE.WangWu

theorem glue_comparison {W : Window} (hW : W = pWin ∨ W = deletedPlane)
    {ρ : Sph} {h h' : Fld W} {Γ Γ' : LoopCollection}
    {L L' M M' N N' : Loop} {p p' q q' : ℂ} {O U : Rim} {I I' V V' : Core}
    (H : LoopHole W ρ h Γ L p O I) (H' : LoopHole W ρ h' Γ' L' p' O I')
    (J : LoopHole pWin (pt 1) I.1 I.2 M q U V)
    (J' : LoopHole pWin (pt 1) I'.1 I'.2 M' q' U V')
    (hC : Charted I.1) (hC' : Charted I'.1)
    (hN : N.IsSimple) (hNs : N.trace ⊆ pt '' points W) (hN0 : S08.surroundsZero N)
    (hN' : N'.IsSimple) (hNs' : N'.trace ⊆ pt '' points W) (hN0' : S08.surroundsZero N')
    {a a' b b' c c' : ℂ → ℂ}
    (ha : RingChart 0 (inside L) (flat L.trace) p a)
    (ha' : RingChart 0 (inside L') (flat L'.trace) p' a')
    (hac : ContinuousOn a (P615.cring 0)) (hai : InjOn a (P615.cring 0))
    (hac' : ContinuousOn a' (P615.cring 0)) (hai' : InjOn a' (P615.cring 0))
    (he : N.trace = pt '' (a '' flat M.trace)) (he' : N'.trace = pt '' (a' '' flat M'.trace))
    (hb : P615.FullChart ‖U.1‖ (outside pWin M) (flat M.trace) q b)
    (hb' : P615.FullChart ‖U.1‖ (outside pWin M') (flat M'.trace) q' b')
    (hbi : InjOn b (P615.cring ‖U.1‖)) (hbi' : InjOn b' (P615.cring ‖U.1‖))
    (hbq : b U.1 = 1) (hbq' : b' U.1 = 1)
    (hbf : rimFields b U.1 I.1 = rimFields b' U.1 I'.1)
    (hc : RingChart ‖O.1‖ (outside W L) (flat L.trace) p c)
    (hc' : RingChart ‖O.1‖ (outside W L') (flat L'.trace) p' c')
    (hrem : S41.PairRem univ (flat L.trace) (flat L'.trace)) :
    let f := annularChange ‖U.1‖ b b'
    let F := pushMap a a' f
    let g := edgeChange ‖O.1‖ c c'
    let T := seamGlue (jordanIn (flat L.trace)) F g
    BandMap (outside W N) (flat L.trace) (flat N.trace)
      (outside W N') (flat L'.trace) (flat N'.trace) T ∧
    T (a q) = a' q' ∧
    EqOn T g (outside W L ∪ flat L.trace) ∧
    EqOn T F (a '' outside pWin M ∪ flat N.trace) := by
  dsimp only
  let f := annularChange ‖U.1‖ b b'
  let F := pushMap a a' f
  let g := edgeChange ‖O.1‖ c c'
  let T := seamGlue (jordanIn (flat L.trace)) F g
  have hn := flat_image_pt he
  have hn' := flat_image_pt he'
  have hf : BandMap (outside pWin M) S04.boundaryCircle (flat M.trace)
      (outside pWin M') S04.boundaryCircle (flat M'.trace) f := annular_band hb hb' hbi hbi'
  have hF := push_band ha ha' (inverse_edge_inner H.simple (pole_not_trace H.sub) H.around ha)
    hf (by rw [← P615.points_ringWin 0]; exact inter_subset_left)
    (by rw [← P615.points_ringWin 0]; exact trace_in_window J.sub)
    (by rw [← P615.points_ringWin 0]; exact inter_subset_left)
    (by rw [← P615.points_ringWin 0]; exact trace_in_window J'.sub)
  rw [← hn, ← hn'] at hF
  have hg := chart_sideMap hc hc' (inverse_edge_outer hW H.simple H.sub H.around hc)
  have hlabels := ring_labels J.simple J.sub hb hb' hbi hbi' hbq hbq' hbf hC hC'
    H.finite.1.1 H.finite.1.2.1 H.finite.2 H'.finite.2
  have hseam := seam_labels H H' ha ha' hc hc' hlabels
  have hFg : EqOn F g (flat L.trace) := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := ha.edge.symm ▸ hz
    obtain ⟨w, hw, huw, hew⟩ := hseam u hu
    rw [show F (a u) = a' (f u) from pushMap_apply ha.inj (Or.inr hu), hew, huw]
    exact (edgeChange_apply hc.inj (Or.inr hw)).symm
  have S := nested_split hW H.simple H.sub J.simple J.sub J.around
    hN (pole_not_trace hNs) hN0 ha hac hai he
  have S' := nested_split hW H'.simple H'.sub J'.simple J'.sub J'.around
    hN' (pole_not_trace hNs') hN0' ha' hac' hai' he'
  have hti : EqOn T F (a '' outside pWin M ∪ flat N.trace) := seamGlue_inner S
  refine ⟨seamGlue_band S S' hF hg hFg hrem, ?_, seamGlue_outer S, hti⟩
  have hq : q ∈ flat M.trace := chart_root_mem hb.toRingChart
  have haq : a q ∈ flat N.trace := hn.symm ▸ mem_image_of_mem a hq
  change T (a q) = a' q'
  rw [hti (Or.inr haq), show F (a q) = a' (f q) from
    pushMap_apply ha.inj (Or.inl (by rw [← P615.points_ringWin 0]; exact trace_in_window J.sub hq))]
  congr 1
  rw [← hb.root]
  exact (annularChange_apply hbi (show (1 : ℂ) ∈ P615.cring ‖U.1‖ from
    ⟨by simpa using hb.radius.2.le, by simp⟩)).trans hb'.root

#print axioms glue_comparison
end CriticalFK.P613
