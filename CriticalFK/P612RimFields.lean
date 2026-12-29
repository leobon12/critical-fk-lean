import CriticalFK.P612DiskHol
import CriticalFK.P613CollarFields

/-! P612: the commuting physical charts give identical fields on every rim collar. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT
namespace CriticalFK.P612
open S49 ST3

theorem rimFields_disk_compare {w w' q p p' : ℂ} {K K' : Set ℂ} {L L' : Loop}
    {h k : HField} {φ a b : ℂ → ℂ} (M : S41.OutsideMatch h k K K' φ)
    (hw : w ∈ H) (hw' : w' ∈ H)
    (ha : RingChart ‖q‖ (outside pWin L) (flat L.trace) p a)
    (hb : RingChart ‖q‖ (outside pWin L') (flat L'.trace) p' b)
    (hm : MapsTo (rootH w) (outside pWin L) (H \ K))
    (he : EqOn (fun z => φ (rootH w (a z))) (fun z => rootH w' (b z)) (ring ‖q‖)) :
    rimFields a q (chg 2 pWin (rootH w) h) = rimFields b q (chg 2 pWin (rootH w') k) := by
  funext n
  unfold rimFields
  split_ifs with hn
  · let U := win (H \ K)
    have hU : points U = H \ K := (P439.open_diff M).interior_eq
    have hUH : U ≤ hWin := fun z hz => (interior_subset hz).1
    have hsub : ring (radius n) ⊆ ring ‖q‖ := fun z hz => ⟨hn.trans_lt hz.1, hz.2⟩
    have hac : Conf a (ringWin (radius n)) pWin := by
      refine ⟨?_, ?_, ?_⟩
      · rw [P615.points_ringWin]; exact ha.hol.mono hsub
      · rw [P615.points_ringWin]; exact ha.inj.mono (hsub.trans subset_union_left)
      · rw [P615.points_ringWin]
        exact fun z hz => (show a z ∈ outside pWin L from ha.image ▸ mem_image_of_mem a (hsub hz)).1
    have hbc : Conf b (ringWin (radius n)) pWin := by
      refine ⟨?_, ?_, ?_⟩
      · rw [P615.points_ringWin]; exact hb.hol.mono hsub
      · rw [P615.points_ringWin]; exact hb.inj.mono (hsub.trans subset_union_left)
      · rw [P615.points_ringWin]
        exact fun z hz => (show b z ∈ outside pWin L' from hb.image ▸ mem_image_of_mem b (hsub hz)).1
    have hrc := (P603.conf_rootH hw).comp hac
    have hru : Conf (rootH w ∘ a) (ringWin (radius n)) U := by
      refine ⟨hrc.diff, hrc.inj, ?_⟩
      rw [hU, P615.points_ringWin]
      exact fun z hz => hm (ha.image ▸ mem_image_of_mem a (hsub hz))
    have hφ : Conf φ U hWin := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hU]; exact M.conf.1
      · rw [hU]; exact M.bij.injOn.mono (P439.sub_closed K)
      · rw [hU]; exact M.conf.2
    calc
      chg 2 (ringWin (radius n)) a (chg 2 pWin (rootH w) h) =
          chg 2 (ringWin (radius n)) (rootH w ∘ a) h := chg_comp 2 (P603.conf_rootH hw) hac h
      _ = chg 2 (ringWin (radius n)) (rootH w ∘ a) (restrictField U h) :=
        (S03S2.chg_rest 2 hru hUH h).symm
      _ = chg 2 (ringWin (radius n)) (rootH w ∘ a) (chg 2 U φ k) := by rw [M.field]
      _ = chg 2 (ringWin (radius n)) (φ ∘ (rootH w ∘ a)) k := chg_comp 2 hφ hru k
      _ = chg 2 (ringWin (radius n)) (rootH w' ∘ b) k := by
        apply S03S2.chg_congr'
        rw [P615.points_ringWin]
        exact fun z hz => he (hsub hz)
      _ = chg 2 (ringWin (radius n)) b (chg 2 pWin (rootH w') k) :=
        (chg_comp 2 (P603.conf_rootH hw') hbc k).symm
  · rfl

end CriticalFK.P612
