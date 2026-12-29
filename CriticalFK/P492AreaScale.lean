import CriticalFK.S48DefsNear
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Changing the area unit from a child perimeter to its parent's perimeter. -/
noncomputable section
open Filter Topology
namespace CriticalFK.P492
open S48

theorem perimeter_tendsto {p k : ℕ → ℕ} {s : ℝ} (hs : 0 < s)
    (hk : Tendsto k atTop atTop)
    (hr : Tendsto (fun n => (p n : ℝ) / k n) atTop (𝓝 s)) :
    Tendsto p atTop atTop := by
  have hkr : Tendsto (fun n => (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have hp := hkr.atTop_mul_pos hs hr
  have hp' : Tendsto (fun n => (p n : ℝ)) atTop atTop := by
    apply hp.congr'
    filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
    have hn0 : (k n : ℝ) ≠ 0 := by exact_mod_cast (by omega : k n ≠ 0)
    field_simp
  exact tendsto_natCast_atTop_iff.1 hp'

theorem areaUnit_ratio {p k : ℕ → ℕ} {s : ℝ} (hs : 0 < s)
    (hk : Tendsto k atTop atTop)
    (hr : Tendsto (fun n => (p n : ℝ) / k n) atTop (𝓝 s)) :
    Tendsto (fun n => areaUnit (k n) / areaUnit (p n)) atTop (𝓝 (s ^ 2)) := by
  have hp := perimeter_tendsto hs hk hr
  have hlk : Tendsto (fun n => Real.log (k n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hk)
  have hlog : Tendsto (fun n => Real.log ((p n : ℝ) / k n) / Real.log (k n : ℝ))
      atTop (𝓝 0) := (hr.log hs.ne').div_atTop hlk
  have hrlog : Tendsto (fun n => Real.log (p n : ℝ) / Real.log (k n : ℝ)) atTop (𝓝 1) := by
    have hh := hlog.add_const 1
    simp only [zero_add] at hh
    apply hh.congr'
    filter_upwards [hk.eventually (eventually_ge_atTop 2), hp.eventually (eventually_ge_atTop 2)] with n hn hm
    have hk0 : (k n : ℝ) ≠ 0 := by positivity
    have hp0 : (p n : ℝ) ≠ 0 := by positivity
    have hl0 : Real.log (k n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    rw [Real.log_div hp0 hk0]
    field_simp
    ring
  have ht := (hr.div hrlog one_ne_zero).pow 2
  simp only [div_one] at ht
  apply ht.congr'
  filter_upwards [hk.eventually (eventually_ge_atTop 2), hp.eventually (eventually_ge_atTop 2)] with n hn hm
  have hk0 : (k n : ℝ) ≠ 0 := by positivity
  have hp0 : (p n : ℝ) ≠ 0 := by positivity
  have hlk0 : Real.log (k n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  have hlp0 : Real.log (p n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hm)).ne'
  simp only [Pi.div_apply]
  unfold areaUnit S03.v
  field_simp

theorem areaUnit_pos {k : ℕ} (hk : 2 ≤ k) : 0 < areaUnit k := by
  have : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
  unfold areaUnit S03.v
  positivity

theorem child_mass_tendsto {p k V : ℕ → ℕ} {s A : ℝ} (hs : 0 < s)
    (hk : Tendsto k atTop atTop)
    (hr : Tendsto (fun n => (p n : ℝ) / k n) atTop (𝓝 s))
    (hv : Tendsto (fun n => (V n : ℝ) * areaUnit (p n)) atTop (𝓝 A)) :
    Tendsto (fun n => (V n : ℝ) * areaUnit (k n)) atTop (𝓝 (s ^ 2 * A)) := by
  have hp := perimeter_tendsto hs hk hr
  apply ((areaUnit_ratio hs hk hr).mul hv).congr'
  filter_upwards [hp.eventually (eventually_ge_atTop 2)] with n hn
  have hp0 := (areaUnit_pos hn).ne'
  field_simp

theorem ring_area_tendsto : Tendsto (fun k : ℕ => (k : ℝ) * areaUnit k) atTop (𝓝 0) := by
  have ht := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)
  have hh := ht.const_mul (8 / Real.pi ^ 2)
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  unfold areaUnit S03.v
  simp only [Function.comp_apply, id_eq] 
  field_simp

#print axioms child_mass_tendsto
#print axioms ring_area_tendsto
end CriticalFK.P492
