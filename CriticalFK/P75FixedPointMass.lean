import CriticalFK.P75FiniteFixedPoint
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
open scoped ENNReal BigOperators Topology
open Filter
namespace CriticalFK.P75
open F10

lemma damped_diskStep_le {f : ℕ → ℝ≥0∞} (hf : diskStep f ≤ f)
    {s : ℝ≥0∞} (hs : s ≤ 1) (p : ℕ) :
    s^2*diskStep (fun n => s^n*f n) p ≤ s^p*f p := by
  by_cases hp : p = 0
  · subst p
    have h0 : (1:ℝ≥0∞) ≤ f 0 := by simpa [diskStep] using hf 0
    simpa [diskStep] using (show s^2 ≤ 1 from pow_le_one₀ zero_le hs).trans h0
  have hp1 : 1 ≤ p := by omega
  apply le_trans _ (mul_le_mul (le_refl (s^p)) (hf p) zero_le zero_le)
  simp only [diskStep, hp, ↓reduceIte, mul_add, Finset.mul_sum,
    ← ENNReal.tsum_mul_left]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i hi
    have hex : 2+i+(p-2-i) = p := by have := Finset.mem_range.mp hi; omega
    have he : s^2*s^i*s^(p-2-i) = s^p := by rw [← pow_add, ← pow_add, hex]
    exact le_of_eq (by calc
      _ = (1/8)*(s^2*s^i*s^(p-2-i))*(f i*f (p-2-i)) := by ring
      _ = _ := by rw [he]; ring)
  · apply ENNReal.tsum_le_tsum
    intro k
    apply ENNReal.tsum_le_tsum
    intro l
    have hex : 2+l+(p+k-1) = p+(k+l+1) := by omega
    have he : s^2*s^l*s^(p+k-1) ≤ s^p := by
      rw [← pow_add, ← pow_add, hex, pow_add]
      exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hs)
    calc
      _ = ((1/4)*(Nat.choose (k+l) l:ℝ≥0∞)*(1/2)^(k+l+1))*
          (s^2*s^l*s^(p+k-1))*(f l*f (p+k-1)) := by ring
      _ ≤ ((1/4)*(Nat.choose (k+l) l:ℝ≥0∞)*(1/2)^(k+l+1))*
          s^p*(f l*f (p+k-1)) := by gcongr
      _ = _ := by ring

lemma damped_mass_ne_top {f : ℕ → ℝ≥0∞} (hf : diskStep f ≤ f)
    (hfin : ∀ n, f n ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    (∑' n, ENNReal.ofReal r^n*f n) ≠ ⊤ := by
  have hh := (damped_fixed_summable hf hfin hr hr1).tsum_ofReal_ne_top
  simpa only [ENNReal.ofReal_mul (pow_nonneg hr _), ENNReal.ofReal_pow hr,
    ENNReal.ofReal_toReal (hfin _)] using hh

lemma damped_mass_le_sixteen {f : ℕ → ℝ≥0∞} (hf : diskStep f ≤ f)
    (hfin : ∀ n, f n ≠ ⊤) {r : ℝ} (hr : 1/2 ≤ r) (hr1 : r < 1) :
    (∑' n, ENNReal.ofReal r^n*f n) ≤ 16 := by
  have hr0 : 0 ≤ r := by linarith
  let S := ∑' n, ENNReal.ofReal r^n*f n
  have hS : S ≠ ⊤ := damped_mass_ne_top hf hfin hr0 hr1
  have hs : ENNReal.ofReal r ≤ 1 := by
    exact_mod_cast (ENNReal.ofReal_le_ofReal hr1.le)
  have hh := ENNReal.tsum_le_tsum (damped_diskStep_le hf hs)
  rw [ENNReal.tsum_mul_left, diskStep_sum] at hh
  change ENNReal.ofReal r^2*(1+(1/4)*(S*S)) ≤ S at hh
  have ht : (1/4:ℝ≥0∞)*(S*S) ≠ ⊤ := by finiteness
  have hh' := ENNReal.toReal_mono hS hh
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr0,
    ENNReal.toReal_add (by simp : (1:ℝ≥0∞) ≠ ⊤) ht, ENNReal.toReal_one,
    ENNReal.toReal_div, ENNReal.toReal_ofNat] at hh'
  have hb : S.toReal ≤ 16 := by
    have hp : 1/4 ≤ r^2 := by nlinarith
    have hn : 0 ≤ S.toReal := ENNReal.toReal_nonneg
    have hm := mul_le_mul_of_nonneg_right hp
      (show 0 ≤ 1+(1/4)*(S.toReal*S.toReal) by positivity)
    nlinarith
  apply (ENNReal.toReal_le_toReal hS (by norm_num)).mp
  simpa using hb

theorem finite_prefixed_mass_ne_top {f : ℕ → ℝ≥0∞} (hf : diskStep f ≤ f)
    (hfin : ∀ n, f n ≠ ⊤) : (∑' n, f n) ≠ ⊤ := by
  have hsum (N : ℕ) : (∑ n ∈ Finset.range N, (f n).toReal) ≤ 16 := by
    let r : ℕ → ℝ := fun m => 1-1/((m:ℝ)+2)
    have hr (m : ℕ) : 1/2 ≤ r m ∧ r m < 1 := by
      have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
      have hd : 0 < (m:ℝ)+2 := by positivity
      dsimp [r]
      constructor
      · have := (div_le_iff₀ hd).mpr (show (1:ℝ) ≤ (1/2)*((m:ℝ)+2) by linarith)
        linarith
      · exact sub_lt_self _ (div_pos zero_lt_one hd)
    have ht : Tendsto r atTop (𝓝 1) := by
      have hd : Tendsto (fun m : ℕ => (m:ℝ)+2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hh := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_inv_atTop_zero.comp hd)
      simpa only [sub_zero, r, one_div, Function.comp_def] using hh
    have hlim : Tendsto (fun m => ∑ n ∈ Finset.range N, (r m)^n*(f n).toReal)
        atTop (𝓝 (∑ n ∈ Finset.range N, (f n).toReal)) := by
      simpa only [one_pow, one_mul] using
        tendsto_finset_sum (Finset.range N) (fun n _ => (ht.pow n).mul_const (f n).toReal)
    apply le_of_tendsto hlim
    filter_upwards [] with m
    have hh := (ENNReal.sum_le_tsum (f := fun n => ENNReal.ofReal (r m)^n*f n)
      (Finset.range N)).trans (damped_mass_le_sixteen hf hfin (hr m).1 (hr m).2)
    have hh' := ENNReal.toReal_mono (by norm_num : (16:ℝ≥0∞) ≠ ⊤) hh
    have hr0 : 0 ≤ r m := le_trans (by norm_num) (hr m).1
    rw [ENNReal.toReal_sum (fun n _ => ENNReal.mul_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (hfin n))] at hh'
    simpa only [
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr0,
      ENNReal.toReal_ofNat] using hh'
  have hh := (summable_of_sum_range_le (fun n => ENNReal.toReal_nonneg) hsum).tsum_ofReal_ne_top
  simpa only [ENNReal.ofReal_toReal (hfin _)] using hh

theorem finite_fixed_mass {f : ℕ → ℝ≥0∞} (hf : diskStep f = f)
    (hfin : ∀ n, f n ≠ ⊤) : (∑' n, f n) = 2 := by
  have hS := finite_prefixed_mass_ne_top hf.le hfin
  have hh := diskStep_sum f
  rw [hf] at hh
  have ht : (1/4:ℝ≥0∞)*((∑' n, f n)*(∑' n, f n)) ≠ ⊤ := by finiteness
  have hh' := congrArg ENNReal.toReal hh
  simp only [ENNReal.toReal_add (by simp : (1:ℝ≥0∞) ≠ ⊤) ht, ENNReal.toReal_mul,
    ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_ofNat] at hh'
  apply (ENNReal.toReal_eq_toReal_iff' hS (by norm_num)).mp
  simp only [ENNReal.toReal_ofNat]
  nlinarith [sq_nonneg ((∑' n, f n).toReal-2)]

theorem finite_fixed_unique {f : ℕ → ℝ≥0∞} (hf : diskStep f = f)
    (hfin : ∀ n, f n ≠ ⊤) : f = diskCoeff :=
  diskCoeff_unique_normalized hf.le (finite_fixed_mass hf hfin)

end CriticalFK.P75
