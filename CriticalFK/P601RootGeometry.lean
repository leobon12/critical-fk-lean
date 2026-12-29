import CriticalFK.P601Basic
import CriticalFK.P603Free

/-! P601: centered charts and covariance of all boundary labels. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P601
open S04 S49 P88
attribute [local irreducible] chg P607.centered P607.pointField

theorem exists_point_root {z r : ℂ} (hz : ‖z‖ < 1) (hr : ‖r‖ = 1) :
    ∃ g : DiskAut, autMap g 0 = z ∧ autMap g 1 = r := by
  have hn : ‖-r‖ = 1 := by simpa using hr
  have hq : ‖z / (-r)‖ < 1 := by simpa only [norm_div, hn, div_one] using hz
  refine ⟨autM (P625.rotation (-r) hn) (P607.fromPoint (z/(-r)) hq), ?_, ?_⟩
  · rw [autM_map _ _ (by simp), P607.fromPoint_zero, P625.rotation_map]
    exact mul_div_cancel₀ _ (neg_ne_zero.mpr (norm_ne_zero_iff.1 (by rw [hr]; exact one_ne_zero)))
  · rw [autM_map _ _ (by simp), P607.fromPoint_root, P625.rotation_map]
    ring

theorem centered_aut_chart (γ : ℝ) (h : S04.DiskField) (g : DiskAut) :
    P607.centered γ h (autMap g 0) (autMap g 1) =
      chg γ pWin id (autField γ g h) := by
  rw [← P607.centered_aut γ g h (by simp) (by simp), P607.centered_zero]

theorem centered_half (k : HField) (g : DiskAut) :
    P607.centered 2 (chg 2 dWin uncayley k) (autMap g 0) (autMap g 1) =
      chg 2 pWin uncayley (moved 2 g k) := by
  rw [centered_aut_chart]
  change chg 2 pWin id (chg 2 dWin (autMap g) (chg 2 dWin uncayley k)) = _
  rw [← P470.unit_moved, chg_comp 2 conf_uncayley (S03S2.conf_incl punctured_le_disk)]
  rfl

theorem centered_rotation (γ : ℝ) (h : S04.DiskField) (g : DiskAut) {w : ℂ} (hw : ‖w‖ = 1) :
    chg γ pWin (fun u => w*u) (P607.centered γ h (autMap g 0) (autMap g 1)) =
      P607.centered γ h (autMap g 0) (autMap g w) := by
  have he := P607.centered_aut γ (P625.rotation w hw) (autField γ g h)
    (z := 0) (r := 1) (by simp) (by simp)
  rw [P625.rotation_map, P625.rotation_map, mul_zero, mul_one, P607.centered_zero] at he
  rw [← P607.centered_aut γ g h (by simp) hw, ← he, centered_aut_chart]
  change chg γ pWin (fun u => w*u) (chg γ pWin id (autField γ g h)) =
    chg γ pWin id (chg γ dWin (autMap (P625.rotation w hw)) (autField γ g h))
  rw [chg_comp γ (S03S2.conf_incl punctured_le_disk) (P603.conf_rot hw),
    chg_comp γ (conf_aut _) (S03S2.conf_incl punctured_le_disk)]
  apply S03S2.chg_congr'
  intro u _
  exact (P625.rotation_map w hw u).symm

theorem label_zero {ν : Measure ℂ} {l : ℝ} (hl : 0 < l) (H : CircleLength ν l)
    {x : ℂ} (hx : ‖x‖ = 1) : boundaryLabel ν x 0 = x := by
  have he := P91.label_cdf hl H hx (u := 0) (by simp)
  simpa only [P91.cdf_zero, P91.circleFrom_zero] using he

theorem label_covariance {ν ν' : Measure ℂ} {l : ℝ} (hl : 0 < l)
    (H : CircleLength ν l) (H' : CircleLength ν' l) (g : DiskAut)
    (he : ν.map (autMap g) = ν') {x : ℂ} (hx : ‖x‖ = 1) (t : ℝ) :
    autMap g (boundaryLabel ν x t) = boundaryLabel ν' (autMap g x) t := by
  rw [← P91.label_fract ν x t, ← P91.label_fract ν' (autMap g x) t]
  by_cases h0 : Int.fract t = 0
  · rw [h0, label_zero hl H hx, label_zero hl H' (autMap_circle g hx)]
  have ht : Int.fract t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h0), Int.fract_lt_one _⟩
  let y := boundaryLabel ν x (Int.fract t)
  have hy : ‖y‖ = 1 := P91.label_mem ν hx _
  have h1 : P91.cdf ν l x (turn x y) = Int.fract t := P91.turn_label hl H hx ⟨ht.1.le, ht.2⟩
  have hn : x ≠ y := by
    intro hxy
    have he0 : turn x y = 0 := by
      rw [← hxy]
      unfold turn
      rw [div_self (norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero))]
      simp
    rw [he0, P91.cdf_zero] at h1
    exact ht.1.ne h1
  have hm := P104.arc_mass g H.1 hx hy hn
  rw [he] at hm
  have h2 : P91.cdf ν' l (autMap g x) (turn (autMap g x) (autMap g y)) = Int.fract t := by
    unfold P91.cdf at h1 ⊢
    rw [hm]
    exact h1
  have h3 := P91.label_cdf_turn hl H' (autMap_circle g hx) (autMap_circle g hy)
  rw [h2] at h3
  exact h3.symm

theorem centered_length {d : DiskState} (H : CriticalReady d) (g : DiskAut) :
    (circleLen 2 (P607.centered 2 (S05.unitField 2 d) (autMap g 0) (autMap g 1))).map
      (autMap g) = (d.2.2 : Measure ℂ) := by
  rw [P104.unit_eq H.1, centered_half]
  change (circleLen 2 (chg 2 pWin uncayley (moved 2 g (P625.halfDisk d)))).map (autMap g) = _
  rw [critical_circle_half (P468.critical_boundary_full_moved H.2.2 g),
    P468.critical_LM_cov H.2.2]
  have he := P470.state_len H.2.1
  rw [← H.1] at he
  exact (critical_LM_eq H.2.2.1).trans he.symm

theorem move_centered {d : DiskState} (H : CriticalReady d) {l : ℝ} (hl : 0 < l)
    (hC : CircleLength d.2.2 l) {z r : ℂ} (hz : ‖z‖ < 1) (hr : ‖r‖ = 1) (t : ℝ) :
    CircleLength (circleLen 2 (P607.centered 2 (S05.unitField 2 d) z r)) l ∧
    moveRoot 2 t (P607.centered 2 (S05.unitField 2 d) z r) =
      P607.centered 2 (S05.unitField 2 d) z (boundaryLabel d.2.2 r t) := by
  obtain ⟨g, hg0, hg1⟩ := exists_point_root hz hr
  have he := centered_length H g
  rw [hg0, hg1] at he
  have hc := circle_pull g (P625.length_supported _) he hC
  refine ⟨hc, ?_⟩
  have hw : ‖label 2 (P607.centered 2 (S05.unitField 2 d) z r) t‖ = 1 :=
    P91.label_mem _ (x := 1) (show ‖(1 : ℂ)‖ = 1 from norm_one) t
  have hlabel := label_covariance hl hc hC g he (x := 1) (by simp) t
  rw [hg1] at hlabel
  have hrot := centered_rotation 2 (S05.unitField 2 d) g hw
  rw [hg0, hg1] at hrot
  unfold moveRoot
  rw [hrot]
  congr 1

end CriticalFK.P601
