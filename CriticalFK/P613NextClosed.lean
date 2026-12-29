import CriticalFK.P613BoundaryMark
import CriticalFK.P613ComparisonLoops

/-! P613: assembly of the two-loop comparison with closed inside charts. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49 ST3 InteractingSLE.WangWu

theorem annularChange_eq_edge {r : ℝ} {U K : Set ℂ} {p : ℂ} {a b : ℂ → ℂ}
    (ha : P615.FullChart r U K p a) (hi : InjOn a (P615.cring r)) :
    EqOn (annularChange r a b) (edgeChange r a b) U := by
  rintro z hz
  obtain ⟨u, hu, rfl⟩ := ha.image.symm ▸ hz
  rw [annularChange_apply hi ⟨hu.1.le, hu.2.le⟩, edgeChange_apply ha.inj (Or.inl hu)]

theorem next_closed {W : Window} {ρ : Sph}
    (hWρ : (W = pWin ∧ ρ = pt 1) ∨ (W = deletedPlane ∧ ρ = pole))
    {h h' : Fld W} {Γ Γ' : LoopCollection}
    {L L' M M' N N' : Loop} {p p' q q' : ℂ} {O U U₁ U₁' : Rim} {I I' V V' V₁ V₁' : Core}
    (H : LoopHole W ρ h Γ L p O I) (H' : LoopHole W ρ h' Γ' L' p' O I')
    (J : LoopHole pWin (pt 1) I.1 I.2 M q U V)
    (J' : LoopHole pWin (pt 1) I'.1 I'.2 M' q' U V')
    (hC : Charted I.1) (hC' : Charted I'.1)
    (hiL : ∃ i : Occurrence Γ, occurrenceLoop i = L)
    (hiL' : ∃ i : Occurrence Γ', occurrenceLoop i = L')
    (hs : Γ.IsSimpleDisjoint) (hs' : Γ'.IsSimpleDisjoint)
    (hrem : S41.PairRem univ (flat L.trace) (flat L'.trace))
    (hthin : S15O1.IsThin W (flat L.trace))
    (hh : NegSobolev (1 / 8) h) (hh' : NegSobolev (1 / 8) h')
    {a a' : ℂ → ℂ}
    (ha : RingChart 0 (inside L) (flat L.trace) p a)
    (ha' : RingChart 0 (inside L') (flat L'.trace) p' a')
    (hac : ContinuousOn a (P615.cring 0)) (hai : InjOn a (P615.cring 0))
    (hac' : ContinuousOn a' (P615.cring 0)) (hai' : InjOn a' (P615.cring 0))
    (he : N.trace = pt '' (a '' flat M.trace)) (he' : N'.trace = pt '' (a' '' flat M'.trace))
    (HN : LoopHole W ρ h Γ N (a q) U₁ V₁)
    (HN' : LoopHole W ρ h' Γ' N' (a' q') U₁' V₁') : U₁ = U₁' := by
  have hW : W = pWin ∨ W = deletedPlane := hWρ.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left)
  obtain ⟨b, hb, hbi, hbq, hbf, hbl⟩ := closed_outer J
  obtain ⟨b', hb', hbi', hbq', hbf', hbl'⟩ := closed_outer J'
  obtain ⟨c, hc, -, hcf, hcl, -⟩ := H.outer
  obtain ⟨c', hc', -, hcf', hcl', -⟩ := H'.outer
  let f := annularChange ‖U.1‖ b b'
  let F := pushMap a a' f
  let g := edgeChange ‖O.1‖ c c'
  let T := seamGlue (jordanIn (flat L.trace)) F g
  have hbfEq := hbf.symm.trans hbf'
  have hcfEq := hcf.symm.trans hcf'
  obtain ⟨hT, hroot, hTo, hTi⟩ := glue_comparison hW H H' J J' hC hC'
    HN.simple HN.sub HN.around HN'.simple HN'.sub HN'.around ha ha' hac hai hac' hai' he he'
    hb hb' hbi hbi' hbq hbq' hbfEq hc hc' hrem
  change BandMap _ _ _ _ _ _ T at hT
  change T (a q) = a' q' at hroot
  change EqOn T g _ at hTo
  change EqOn T F _ at hTi
  have S := nested_split hW H.simple H.sub J.simple J.sub J.around HN.simple
    (pole_not_trace HN.sub) HN.around ha hac hai he
  have S' := nested_split hW H'.simple H'.sub J'.simple J'.sub J'.around HN'.simple
    (pole_not_trace HN'.sub) HN'.around ha' hac' hai' he'
  have hoM := outside_open (W := pWin) J.simple (pole_not_trace J.sub)
  have hv : outside pWin M ⊆ ring 0 := by rw [← P615.points_ringWin 0]; exact inter_subset_left
  have hv' : outside pWin M' ⊆ ring 0 := by rw [← P615.points_ringWin 0]; exact inter_subset_left
  have hf := annular_band hb hb' hbi hbi'
  have hIf := rimFields_determine (ringChart_conf hb.toRingChart inter_subset_left)
    (ringChart_conf hb'.toRingChart inter_subset_left) hbfEq
  have heV : restrictField (win (outside pWin M)) I.1 = chg 2 (win (outside pWin M)) f I'.1 := by
    apply (edgeChange_field hb.toRingChart hb'.toRingChart hoM inter_subset_left inter_subset_left hIf).trans
    apply S03S2.chg_congr'
    rw [show points (win (outside pWin M)) = outside pWin M from hoM.interior_eq]
    exact (annularChange_eq_edge hb hbi).symm
  have hOf := rimFields_determine (ringChart_conf hc inter_subset_left)
    (ringChart_conf hc' inter_subset_left) hcfEq
  have heA : restrictField (win (outside W L)) h = chg 2 (win (outside W L)) T h' := by
    apply (edgeChange_field hc hc' S.open_outer inter_subset_left inter_subset_left hOf).trans
    apply S03S2.chg_congr'
    rw [show points (win (outside W L)) = outside W L from S.open_outer.interior_eq]
    exact (hTo.mono subset_union_left).symm
  have hI := inner_data H ha
  have hI' := inner_data H' ha'
  have hcT := band_conf hT S.open_domain (show outside W N' ⊆ points W from inter_subset_left)
  have hBD : win (a '' outside pWin M) ≤ win (outside W N) := by
    intro z hz
    change z ∈ points (win (outside W N))
    rw [show points (win (outside W N)) = outside W N from S.open_domain.interior_eq]
    have hpB : points (win (a '' outside pWin M)) = a '' outside pWin M := S.open_band.interior_eq
    exact (S.inner_mem (hpB ▸ (show z ∈ points (win (a '' outside pWin M)) from hz))).1
  have heB := pull_inner_field ha ha' (inner_in_window hW H.simple H.sub)
    (inner_in_window hW H'.simple H'.sub) hoM S.open_band hv hv' hf
    (show Conf T (win (a '' outside pWin M)) W from
      ⟨hcT.diff.mono hBD, hcT.inj.mono hBD, hcT.maps.mono_left hBD⟩)
    (show EqOn (T ∘ a) (a' ∘ f) (outside pWin M) from fun z hz =>
      (hTi (Or.inl (mem_image_of_mem a hz))).trans (pushMap_apply ha.inj (Or.inl (hv hz))))
    hI.1 hI'.1 heV
  have heField := paste_fields S hT inter_subset_left inter_subset_left hthin hh hh' heA heB
  obtain ⟨i₀, hi₀⟩ := hiL
  obtain ⟨j₀, hj₀⟩ := hiL'
  have hm := matching_annularChange hb hbi hbl hbl'
  have hmg := matching_edgeChange hc hcl hcl'
  have heLoops := comparison_loops ha ha' hI.2 hI'.2 hv hv' S S'
    (flat_inner_eq H.simple (pole_not_trace H.sub)).symm
    (flat_inner_eq H'.simple (pole_not_trace H'.sub)).symm hm hmg hT
    (hTo.mono subset_union_left) (hTi.mono subset_union_left) hs hs' i₀ j₀ hi₀ hj₀
    (pole_not_trace H.sub) (pole_not_trace H'.sub)
  have hmark : U₁.1 = U₁'.1 := by
    rcases hWρ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact disk_mark_eq HN HN' hT hroot
        (comparison_tendsto_one H H' hc hc' (hTo.mono subset_union_left))
    · obtain ⟨d, hd, -⟩ := HN.outer
      obtain ⟨d', hd', -⟩ := HN'.outer
      have hz := norm_eq_zero.mp (inverse_edge_sphere HN.simple (pole_not_trace HN.sub) HN.around hd).1
      have hz' := norm_eq_zero.mp (inverse_edge_sphere HN'.simple (pole_not_trace HN'.sub) HN'.around hd').1
      exact hz.trans hz'.symm
  exact rim_transport hW HN HN' hT hroot hmark heField heLoops

#print axioms next_closed
end CriticalFK.P613
