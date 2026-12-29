import CriticalFK.P493OpenNumbers
import CriticalFK.P163Ratios

/-! Changing the perimeter used as the area unit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48

theorem log_ratio_eventually {a b : ℕ → ℝ} {x : ℝ}
    (ha : ∀ᶠ n in atTop, 0 < a n) (hb : ∀ᶠ n in atTop, 0 < b n)
    (hbtop : Tendsto b atTop atTop)
    (h : Tendsto (fun n => a n / b n) atTop (𝓝 x)) (hx : 0 < x) :
    Tendsto (fun n => Real.log (a n) / Real.log (b n)) atTop (𝓝 1) := by
  have ht := ((h.log hx.ne').div_atTop (Real.tendsto_log_atTop.comp hbtop)).add_const 1
  simp only [zero_add] at ht
  apply ht.congr'
  filter_upwards [ha, hb, hbtop.eventually_gt_atTop 1] with n ha hb hn
  rw [Real.log_div ha.ne' hb.ne']
  have hlog : Real.log (b n) ≠ 0 := (Real.log_pos hn).ne'
  dsimp
  field_simp
  ring

theorem areaUnit_pos {p : ℕ} (hp : 1 < p) : 0 < areaUnit p := by
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp)
  unfold areaUnit S03.v
  positivity

theorem areaUnit_ratio {p k : ℕ → ℕ} {s : ℝ}
    (hk : Tendsto k atTop atTop)
    (hr : Tendsto (fun n => (p n : ℝ) / k n) atTop (𝓝 s)) (hs : 0 < s) :
    Tendsto (fun n => areaUnit (k n) / areaUnit (p n)) atTop (𝓝 (s ^ 2)) := by
  have hp := positive_ratio_diverges hk hr hs
  have hk' : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have hlog := log_ratio_eventually
    (a := fun n => (p n : ℝ)) (b := fun n => (k n : ℝ))
    (by exact_mod_cast hp.eventually_gt_atTop 0)
    (by exact_mod_cast hk.eventually_gt_atTop 0) hk' hr hs
  have hrev := hlog.inv₀ one_ne_zero
  simp only [inv_one, inv_div] at hrev
  have ht := (hrev.pow 2).mul (hr.pow 2)
  simp only [one_pow, one_mul] at ht
  apply ht.congr'
  filter_upwards [hp.eventually_gt_atTop 1, hk.eventually_gt_atTop 1] with n hp hk
  have hp0 : (p n : ℝ) ≠ 0 := by exact_mod_cast (by omega : p n ≠ 0)
  have hk0 : (k n : ℝ) ≠ 0 := by exact_mod_cast (by omega : k n ≠ 0)
  have hlp : Real.log (p n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp)).ne'
  dsimp [areaUnit, S03.v]
  field_simp

/-- Subtracting a convergent child identifies the exterior area. -/
theorem exterior_area_tendsto {x C : ℕ → FDisk} {N k : ℕ → ℕ} {s a A : ℝ}
    (hk : Tendsto k atTop atTop) (hs : 0 < s)
    (hx : ∀ n, (x n).1.1 = k n)
    (hv : ∀ n, S03.diskVolume (x n).1.2 = N n + S03.diskVolume (C n).1.2)
    (hp : Tendsto (fun n => ((C n).1.1 : ℝ) / k n) atTop (𝓝 s))
    (hparent : Tendsto (fun n => finiteArea (x n)) atTop (𝓝 (a + s ^ 2 * A)))
    (hchild : Tendsto (fun n => finiteArea (C n)) atTop (𝓝 A)) :
    Tendsto (fun n => (N n : ℝ) * areaUnit (k n)) atTop (𝓝 a) := by
  have hr := areaUnit_ratio hk hp hs
  have h := hparent.sub (hr.mul hchild)
  simp only [add_sub_cancel_right] at h
  apply h.congr'
  have hp' := positive_ratio_diverges hk hp hs
  filter_upwards [hp'.eventually_gt_atTop 1] with n hn
  simp only [finiteArea, hv n, hx n, Nat.cast_add]
  have hunit := (areaUnit_pos hn).ne'
  field_simp
  ring

#print axioms exterior_area_tendsto
end CriticalFK.P493
