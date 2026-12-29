import CriticalFK.P637ChartUnique
import CriticalFK.P281Chart

/-! P637: closed, injective charts of a disk with two length marks. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped Classical

namespace CriticalFK.P637
open P110

/-- The finite coordinate of the disk chart, including its value at infinity. -/
def moClosed (x m : ℂ) (p : Sph) : ℂ := p.elim (x * m ^ 2) (Mo x m)

theorem moClosed_pt (x m z : ℂ) : moClosed x m (pt z) = Mo x m z := rfl

theorem moClosed_sphere (x m : ℂ) (p : Sph) : pt (moClosed x m p) = MoS x m p := by
  cases p using OnePoint.rec <;> rfl

theorem moClosed_cont {x m : ℂ} (hx : ‖x‖ = 1) (hm : ‖m‖ = 1)
    (hi : 0 < m.im) : ContinuousOn (moClosed x m) (closure half) := by
  have h := (moS_chart hx hm hi).1.2
  have he : moClosed x m = value ∘ MoS x m := by
    funext p
    rw [Function.comp_apply, ← moClosed_sphere]
    rfl
  rw [he]
  intro p hp
  apply ContinuousAt.comp_continuousWithinAt _ (h p hp)
  rw [← moClosed_sphere]
  exact Lib.SphereRiemann.continuousAt_value _

theorem moClosed_maps {x m : ℂ} (hx : ‖x‖ = 1) (hm : ‖m‖ = 1)
    (hi : 0 < m.im) : MapsTo (moClosed x m) (closure half) (closedBall 0 1) := by
  intro p hp
  rw [mem_closedBall_zero_iff]
  cases p using OnePoint.rec with
  | infty => simp only [moClosed, OnePoint.elim_infty, norm_mul, norm_pow, hx, hm, one_pow, mul_one, le_refl]
  | coe z =>
    have hz := Lib.N11_4Tfc.pt_cl.1 hp
    rcases hz.eq_or_lt with hz | hz
    · exact (mo_real hx hm hi hz.symm).le
    · exact (mo_lt hx hm hi hz).le

theorem moClosed_inj {x m : ℂ} (hx : ‖x‖ = 1) (hm : ‖m‖ = 1)
    (hi : 0 < m.im) : InjOn (moClosed x m) (closure half) := by
  intro p hp q hq he
  cases p using OnePoint.rec with
  | infty =>
    cases q using OnePoint.rec with
    | infty => rfl
    | coe w => exact False.elim (mo_ne hx hm hi (Lib.N11_4Tfc.pt_cl.1 hq) he.symm)
  | coe z =>
    cases q using OnePoint.rec with
    | infty => exact False.elim (mo_ne hx hm hi (Lib.N11_4Tfc.pt_cl.1 hp) he)
    | coe w => exact congrArg pt (mo_inj hx hm hi
        (Lib.N11_4Tfc.pt_cl.1 hp) (Lib.N11_4Tfc.pt_cl.1 hq) he)

theorem moClosed_image {x m : ℂ} (hx : ‖x‖ = 1) (hm : ‖m‖ = 1)
    (hi : 0 < m.im) : moClosed x m '' half = ball 0 1 := by
  rw [half, image_image]
  exact (mo_bij hx hm hi).image_eq

theorem conf_mo {x m : ℂ} (hx : ‖x‖ = 1) (hm : ‖m‖ = 1)
    (hi : 0 < m.im) : Conf (Mo x m) hWin dWin where
  diff z hz := (mo_cont hi hz.le).differentiableWithinAt
  inj z hz w hw he := mo_inj hx hm hi
    (show 0 ≤ z.im from le_of_lt hz) (show 0 ≤ w.im from le_of_lt hw) he
  maps z hz := by rw [P189.points_disk, mem_ball_zero_iff]; exact mo_lt hx hm hi hz

theorem moField_bead {x b : ℂ} (h : P110.Marks x b) (d : S04.DiskState) :
    Bead.of 2 (chg 2 hWin (Mo x (mid x b)) (S09.unitChart d.1)) =
      Bead.of 2 (P281.mvD 2 ((d, x), b)) := by
  obtain ⟨a, ha, ha'⟩ := cayley_cinv_ne h.hx1 h.hx
  obtain ⟨c, hc, hc'⟩ := cayley_cinv_ne h.hb1 h.hb
  have hac : a ≠ c := fun e => h.ne (by rw [ha, hc, e])
  have e1 : cinv x = a := by unfold cinv; rw [ha']; simp
  have e2 : cinv b = c := by unfold cinv; rw [hc']; simp
  let k : ℝ := ((mid x b).im * (c ^ 2 + 1))⁻¹
  have hk : 0 < k := inv_pos.2 (mul_pos h.im (by positivity))
  have hmo := conf_mo h.hx (mid_norm x b) h.im
  have hd := conf_mul_half hk
  have hmc := S33P1.conf_mark a c
  have he : chg 2 hWin (Mo x (mid x b)) (S09.unitChart d.1) =
      chg 2 hWin (mulChart (k : ℂ)) (P281.mvD 2 ((d, x), b)) := by
    unfold S09.unitChart P281.mvD S33P1.mv ofStrip
    dsimp only
    rw [e1, e2, chg_comp 2 hmc hd, chg_comp 2 S06P9.conf_log (hmc.comp hd),
      chg_comp 2 P189.conf_logUncayley hmo]
    apply SRO5.chg_congr 2 d.1
    intro z hz
    have hm := mo_mark hac (mid_norm x b) h.im (by
      rw [← ha, ← hc]; exact mid_sq h.hx h.hb) hz
    rw [← ha] at hm
    exact congrArg Complex.log hm
  rw [he]
  exact S15A4.bead_dil hk _

end CriticalFK.P637
