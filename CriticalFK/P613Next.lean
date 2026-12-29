import CriticalFK.P613NextClosed
import CriticalFK.S49Statements2

/-! P613: the official deterministic two-loop statement. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49 ST3

theorem E2_next_of : CriticalFK.S49.E2_next := by
  intro W ρ hWρ h h' Γ Γ' L L' M M' N N' p p' q q' O U U₁ U₁' I I' V V' V₁ V₁' a a'
    H H' J J' hC hC' hiL hiL' hs hs' hrem hthin _ hh hh' ha ha' he he' HN HN'
  obtain ⟨b, hb, hbc, hbi, hab⟩ := closed_inner_data H ha
  obtain ⟨b', hb', hbc', hbi', hab'⟩ := closed_inner_data H' ha'
  have hM : flat M.trace ⊆ ring 0 := by
    rw [← P615.points_ringWin 0]
    exact trace_in_window J.sub
  have hM' : flat M'.trace ⊆ ring 0 := by
    rw [← P615.points_ringWin 0]
    exact trace_in_window J'.sub
  have hq : q ∈ ring 0 := by
    obtain ⟨d, hd, -⟩ := J.inner
    exact hM (chart_root_mem hd)
  have hq' : q' ∈ ring 0 := by
    obtain ⟨d, hd, -⟩ := J'.inner
    exact hM' (chart_root_mem hd)
  have heN : N.trace = pt '' (b '' flat M.trace) :=
    he.trans (congrArg (fun A => pt '' A) (image_congr (hab.mono (hM.trans subset_union_left))))
  have heN' : N'.trace = pt '' (b' '' flat M'.trace) :=
    he'.trans (congrArg (fun A => pt '' A) (image_congr (hab'.mono (hM'.trans subset_union_left))))
  rw [hab (Or.inl hq)] at HN
  rw [hab' (Or.inl hq')] at HN'
  exact next_closed hWρ H H' J J' hC hC' hiL hiL' hs hs' hrem hthin hh hh'
    hb hb' hbc hbi hbc' hbi' heN heN' HN HN'

#print axioms E2_next_of
end CriticalFK.P613
