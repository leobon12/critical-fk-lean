import CriticalFK.P612Charts
import CriticalFK.P613CollarFields

/-! P612: changing the root of an inner chart is a rotation of its disk. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT
namespace CriticalFK.P612
open S49 ST3

theorem inner_chart_rotation {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) {p p' : ℂ} {a b : ℂ → ℂ}
    (ha : RingChart 0 (inside L) (flat L.trace) p a)
    (hb : RingChart 0 (inside L) (flat L.trace) p' b) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn b (fun z => a (c * z)) (ring 0 ∪ S04.boundaryCircle) := by
  have hpL : p' ∈ flat L.trace := by
    rw [← hb.edge, ← hb.root]
    exact mem_image_of_mem b (by show ‖(1 : ℂ)‖ = 1; simp)
  obtain ⟨c, hc, hca⟩ := P615.turn_chart ha.radius ha.hol ha.cont ha.inj ha.image ha.edge hpL
  exact ⟨c, hc, inner_chart_unique hs hp h0 hb hca⟩

theorem rotation_conf {c : ℂ} (hc : ‖c‖ = 1) : Conf (fun z => c * z) pWin pWin := by
  refine ⟨by fun_prop, fun _ _ _ _ he => mul_left_cancel₀ ?_ he, ?_⟩
  · exact norm_ne_zero_iff.1 (by rw [hc]; norm_num)
  · rw [P615.points_ringWin]
    intro z hz
    change 0 < ‖c * z‖ ∧ ‖c * z‖ < 1
    simpa only [ring, mem_setOf_eq, norm_mul, hc, one_mul] using hz

theorem inner_field_rotation {W : Window} {h : Fld W} {L : Loop} {p p' : ℂ}
    {a b : ℂ → ℂ} {c : ℂ}
    (ha : RingChart 0 (inside L) (flat L.trace) p a)
    (hsub : inside L ⊆ points W) (hc : ‖c‖ = 1)
    (he : EqOn b (fun z => a (c * z)) (ring 0 ∪ S04.boundaryCircle)) :
    chg 2 pWin b h = chg 2 pWin (fun z => c * z) (chg 2 pWin a h) := by
  rw [chg_comp 2 (P613.ringChart_conf ha hsub) (rotation_conf hc)]
  apply S03S2.chg_congr'
  rw [P615.points_ringWin]
  exact he.mono subset_union_left

end CriticalFK.P612
