import CriticalFK.P612Pull
import CriticalFK.P612DiskRim

/-! P612: transport the complete outside loop collection, including multiplicities. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT
namespace CriticalFK.P612
open S49 ST3

theorem pull_matching {x y : Decor} {K K' : Set ℂ} {ξ ξ' w w' : ℂ} {φ : ℂ → ℂ}
    (Hh : FineLengths x.1) (Hk : FineLengths y.1)
    (hx : x.2.IsSimpleDisjoint) (hy : y.2.IsSimpleDisjoint)
    (hxh : ∀ i : Occurrence x.2, (occurrenceLoop i).trace ⊆ half)
    (hyh : ∀ i : Occurrence y.2, (occurrenceLoop i).trace ⊆ half)
    (hc : IsCompact K) (hs : K ⊆ H) (hc' : IsCompact K') (hs' : K' ⊆ H)
    (hw : w ∈ interior K) (hw' : w' ∈ interior K') (M : DMatch x y K K' ξ ξ' φ)
    {L L' : Loop}
    (hL : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    (hL' : L'.IsSimple) (hsub' : L'.trace ⊆ pt '' points pWin) (h0' : S08.surroundsZero L')
    (hfr : rootH w '' flat L.trace = frontier K) (hfr' : rootH w' '' flat L'.trace = frontier K') :
    P613.LoopMatching (pull w x.2) (pull w' y.2) (pt '' outside pWin L) (pt '' outside pWin L')
      (diskCompare w w' (hs (interior_subset hw)) (hs' (interior_subset hw')) φ) := by
  have hP := pull_spec (hs (interior_subset hw)) hx hxh
  have hP' := pull_spec (hs' (interior_subset hw')) hy hyh
  have hV : pt '' outside pWin L ⊆ disc := by rw [outside_sphere hL hsub h0]; exact inter_subset_left
  have hV' : pt '' outside pWin L' ⊆ disc := by rw [outside_sphere hL' hsub' h0']; exact inter_subset_left
  have hm := P613.matching_restrict_chart hP (rootChart _ _).injective.injOn
    (mapsTo_univ _ _) hV
  have hm' := P613.matching_restrict_chart hP' (rootChart _ _).injective.injOn
    (mapsTo_univ _ _) hV'
  rw [rootChart_open_image hc hs hw hL hsub h0 hfr] at hm
  rw [rootChart_open_image hc' hs' hw' hL' hsub' h0' hfr'] at hm'
  have hm'i := P613.matching_inverse (G := diskChart w' (hs' (interior_subset hw'))) hm'
    (fun z _ => (rootChart w' (hs' (interior_subset hw'))).symm_apply_apply z)
  exact P613.matching_comp (P613.matching_comp hm (matching_half M Hh Hk hc hs hxh hyh)) hm'i

theorem rimLoops_disk_compare {x y : Decor} {K K' : Set ℂ} {ξ ξ' w w' q p p' : ℂ} {φ a b : ℂ → ℂ}
    (Hh : FineLengths x.1) (Hk : FineLengths y.1)
    (hx : x.2.IsSimpleDisjoint) (hy : y.2.IsSimpleDisjoint)
    (hxh : ∀ i : Occurrence x.2, (occurrenceLoop i).trace ⊆ half)
    (hyh : ∀ i : Occurrence y.2, (occurrenceLoop i).trace ⊆ half)
    (hc : IsCompact K) (hs : K ⊆ H) (hc' : IsCompact K') (hs' : K' ⊆ H)
    (hw : w ∈ interior K) (hw' : w' ∈ interior K') (M : DMatch x y K K' ξ ξ' φ)
    {L L' : Loop} {Δ Δ' : LoopCollection}
    (hL : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    (hL' : L'.IsSimple) (hsub' : L'.trace ⊆ pt '' points pWin) (h0' : S08.surroundsZero L')
    (hfr : rootH w '' flat L.trace = frontier K) (hfr' : rootH w' '' flat L'.trace = frontier K')
    (ha : RingChart ‖q‖ (outside pWin L) (flat L.trace) p a)
    (hb : RingChart ‖q‖ (outside pWin L') (flat L'.trace) p' b)
    (hΔ : LoopsThrough a (ring ‖q‖) (pt '' outside pWin L) (pull w x.2) Δ)
    (hΔ' : LoopsThrough b (ring ‖q‖) (pt '' outside pWin L') (pull w' y.2) Δ')
    (he : EqOn (fun z => φ (rootH w (a z))) (fun z => rootH w' (b z)) (ring ‖q‖)) : Δ = Δ' := by
  have hm := pull_matching Hh Hk hx hy hxh hyh hc hs hc' hs' hw hw' M
    hL hsub h0 hL' hsub' h0' hfr hfr'
  have ht := loopsBy_transport hΔ hm
  have hEq : EqOn (diskCompare w w' (hs (interior_subset hw)) (hs' (interior_subset hw')) φ ∘
      atInfinity a) (atInfinity b) (pt '' ring ‖q‖) := by
    rintro _ ⟨z, hz, rfl⟩
    have haz : a z ∈ outside pWin L := ha.image ▸ mem_image_of_mem a hz
    have hbz : b z ∈ outside pWin L' := hb.image ▸ mem_image_of_mem b hz
    change diskChart w' _ (atInfinity φ (rootChart w _ (pt (a z)))) = pt (b z)
    rw [rootChart_pt _ (((P615.points_ringWin 0) ▸ haz.1).2)]
    change diskChart w' _ (pt (φ (rootH w (a z)))) = pt (b z)
    have hez : φ (rootH w (a z)) = rootH w' (b z) := he hz
    rw [hez]
    exact diskChart_rootH _ (((P615.points_ringWin 0) ▸ hbz.1).2)
  exact loopsBy_unique (atInfinity_injOn (hb.inj.mono subset_union_left)) (loopsBy_congr hEq ht) hΔ'

end CriticalFK.P612
