import CriticalFK.P483Step
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! P1924: limits along any filter. Local central limit theorem for n geometric runs with sum s, and the size of the partition
function f on the scale P. -/
noncomputable section
open Filter Topology
namespace CriticalFK.P1924

variable {ι : Type*} {L : Filter ι} {P : ι → ℝ}

theorem factorial_eq {n : ℕ} (hn : n ≠ 0) : (n.factorial : ℝ) = Stirling.stirlingSeq n * (Real.sqrt (2 * n) * (n / Real.exp 1) ^ n) := by
  have h : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold Stirling.stirlingSeq
  rw [div_mul_cancel₀]
  positivity

theorem stirling_pos {n : ℕ} (hn : n ≠ 0) : 0 < Stirling.stirlingSeq n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact Stirling.stirlingSeq'_pos k

/-- Exact form of the binomial weight. -/
theorem binom_eq {n s : ℕ} (hn : n ≠ 0) (hs : s ≠ 0) : ((n+s).choose s : ℝ) * 2⁻¹ ^ (n+s) =
    Stirling.stirlingSeq (n+s) / (Stirling.stirlingSeq n * Stirling.stirlingSeq s) *
      (Real.sqrt (2 * (n+s)) / (Real.sqrt (2 * n) * Real.sqrt (2 * s))) *
      Real.exp (n * Real.log ((n+s) / (2*n)) + s * Real.log ((n+s) / (2*s))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs' : (0:ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs
  have h1 := stirling_pos hn
  have h2 := stirling_pos hs
  have h3 : ((n+s).choose s : ℝ) = (n+s).factorial / (n.factorial * s.factorial) := by
    rw [eq_div_iff (by positivity)]
    have := Nat.add_choose_mul_factorial_mul_factorial n s
    rw [← mul_assoc]; exact_mod_cast this
  have h4 : Real.exp (n * Real.log ((n+s) / (2*n)) + s * Real.log ((n+s) / (2*s))) =
      ((n+s : ℝ) / (2*n)) ^ n * ((n+s) / (2*s)) ^ s := by
    rw [Real.exp_add, ← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  rw [h3, h4, factorial_eq hn, factorial_eq hs, factorial_eq (by omega : n + s ≠ 0)]
  push_cast
  have he := Real.exp_pos 1
  have a1 : 0 < Real.sqrt (2 * (n:ℝ)) := by positivity
  have a2 : 0 < Real.sqrt (2 * (s:ℝ)) := by positivity
  simp only [div_pow, mul_pow, inv_pow, pow_add]
  field_simp

theorem log_two {u : ℝ} (hu : |u| ≤ 1/2) : |Real.log (1 - u) + u + u ^ 2 / 2| ≤ 2 * |u| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := u) (by linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  have e : Real.log (1 - u) + u + u ^ 2 / 2 = u + u ^ 2 / 2 + Real.log (1 - u) := by ring
  rw [e]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ |u| ^ 3 := by positivity
  nlinarith

/-- The exponent against the Gaussian one. -/
theorem exponent {n s : ℝ} (hn : 0 < n) (hs : 0 < s) (h1 : |s - n| ≤ n) (h2 : |s - n| ≤ s) :
    |n * Real.log ((n+s) / (2*n)) + s * Real.log ((n+s) / (2*s)) + (s-n) ^ 2 / (4*n)| ≤
      |s-n| ^ 3 * (1 / (4*n^2) + 1 / (4*s^2) + 1 / (8*(n*s))) := by
  set d := s - n with hd
  have key : ∀ t : ℝ, 0 < t → ∀ e : ℝ, |e| = |d| → |d| ≤ t → |t * Real.log (1 - e / (2*t)) + e / 2 + d ^ 2 / (8*t)| ≤ |d| ^ 3 / (4*t^2) := by
    intro t ht e he h
    have h3 : |e / (2*t)| = |d| / (2*t) := by rw [abs_div, he, abs_of_pos (by positivity : (0:ℝ) < 2*t)]
    have h4 := log_two (u := e / (2*t)) (by rw [h3, div_le_iff₀ (by positivity)]; linarith)
    have h5 : e ^ 2 = d ^ 2 := by rw [← sq_abs e, he, sq_abs]
    have h6 : t * Real.log (1 - e / (2*t)) + e / 2 + d ^ 2 / (8*t) = t * (Real.log (1 - e / (2*t)) + e / (2*t) + (e / (2*t)) ^ 2 / 2) := by
      rw [← h5]; field_simp; ring
    rw [h6, abs_mul, abs_of_pos ht]
    calc _ ≤ t * (2 * |e / (2*t)| ^ 3) := mul_le_mul_of_nonneg_left h4 ht.le
      _ = _ := by rw [h3]; field_simp; ring
  have k1 := key n hn (-d) (abs_neg d) h1
  have k2 := key s hs d rfl h2
  have e1 : (n+s) / (2*n) = 1 - -d / (2*n) := by rw [hd]; field_simp; ring
  have e2 : (n+s) / (2*s) = 1 - d / (2*s) := by rw [hd]; field_simp; ring
  have e3 : d ^ 2 / (4*n) - d ^ 2 / (8*n) - d ^ 2 / (8*s) = d ^ 3 / (8*(n*s)) := by
    have : s = n + d := by rw [hd]; ring
    field_simp; rw [this]; ring
  rw [e1, e2]
  have e4 : n * Real.log (1 - -d / (2*n)) + s * Real.log (1 - d / (2*s)) + d ^ 2 / (4*n) =
      (n * Real.log (1 - -d / (2*n)) + -d / 2 + d ^ 2 / (8*n)) + (s * Real.log (1 - d / (2*s)) + d / 2 + d ^ 2 / (8*s)) + d ^ 3 / (8*(n*s)) := by
    rw [← e3]; ring
  have e5 : |d ^ 3 / (8*(n*s))| = |d| ^ 3 / (8*(n*s)) := by
    rw [abs_div, abs_pow, abs_of_pos (by positivity : (0:ℝ) < 8*(n*s))]
  rw [e4]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add k1 k2)) e5.le).trans (le_of_eq ?_))
  ring

/-- Gaussian factor of one slice. -/
def bell (a z : ℝ) : ℝ := Real.exp (-(z ^ 2 / (4 * a))) / Real.sqrt (2 * a)

/-- n runs of size of order P, with discrepancy of order √P. -/
structure Slice (L : Filter ι) (P : ι → ℝ) (n s : ι → ℕ) (K : ℝ) : Prop where
  pos : 0 < K
  top : Tendsto P L atTop
  size : ∀ᶠ i in L, K⁻¹ ≤ (n i : ℝ) / P i ∧ (n i : ℝ) / P i ≤ K
  disc : ∀ᶠ i in L, |((s i : ℝ) - n i) / Real.sqrt (P i)| ≤ K

namespace Slice
variable {n s : ι → ℕ} {K : ℝ} (H : Slice L P n s K)
include H

theorem facts : ∀ᶠ i in L, 0 < P i ∧ P i / K ≤ n i ∧ |(s i : ℝ) - n i| ≤ K * Real.sqrt (P i) ∧
    |(s i : ℝ) - n i| ≤ P i / (2 * K) ∧ P i / (2 * K) ≤ s i := by
  have hK := H.pos
  filter_upwards [H.size, H.disc, H.top.eventually_ge_atTop (4 * K ^ 4 + 1)] with i h1 h2 h3
  have hP : 0 < P i := lt_of_lt_of_le (by positivity) h3
  have hs := Real.sqrt_pos.2 hP
  have a1 : P i / K ≤ n i := by
    have := (le_div_iff₀ hP).1 h1.1
    rw [div_eq_mul_inv, mul_comm]; exact this
  have a2 : |(s i : ℝ) - n i| ≤ K * Real.sqrt (P i) := by
    rwa [abs_div, abs_of_pos hs, div_le_iff₀ hs] at h2
  have a3 : K * Real.sqrt (P i) ≤ P i / (2 * K) := by
    rw [le_div_iff₀ (by positivity)]
    have b1 : 2 * K ^ 2 ≤ Real.sqrt (P i) := Real.le_sqrt_of_sq_le (by nlinarith)
    have b2 := Real.mul_self_sqrt hP.le
    nlinarith
  refine ⟨hP, a1, a2, a2.trans a3, ?_⟩
  have a4 := (abs_le.1 (a2.trans a3)).1
  have a5 : P i / K = 2 * (P i / (2 * K)) := by field_simp
  linarith

theorem tops : Tendsto n L atTop ∧ Tendsto s L atTop := by
  have hK := H.pos
  constructor <;> refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_
  · exact tendsto_atTop_mono' L (H.facts.mono fun i h => h.2.1) (H.top.atTop_div_const hK)
  · exact tendsto_atTop_mono' L (H.facts.mono fun i h => h.2.2.2.2) (H.top.atTop_div_const (by positivity))

theorem exp_limit : Tendsto (fun i => Real.exp (n i * Real.log ((n i + s i) / (2 * n i)) + s i * Real.log ((n i + s i) / (2 * s i)) +
    ((s i : ℝ) - n i) ^ 2 / (4 * n i))) L (𝓝 1) := by
  have hK := H.pos
  rw [← Real.exp_zero]
  refine (Real.continuous_exp.tendsto 0).comp ?_
  have hb : Tendsto (fun i => 3 * K ^ 5 * (Real.sqrt (P i))⁻¹) L (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp H.top)).const_mul (3 * K ^ 5)
    rwa [mul_zero] at this
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [H.facts] with i ⟨hP, h1, h2, h3, h4⟩
  have hs := Real.sqrt_pos.2 hP
  have q0 : 0 < P i / (2 * K) := by positivity
  have q1 : P i / (2 * K) ≤ n i := le_trans (by gcongr; linarith) h1
  have hn : (0:ℝ) < n i := q0.trans_le q1
  have hs' : (0:ℝ) < s i := q0.trans_le h4
  refine (exponent hn hs' (h3.trans q1) (h3.trans h4)).trans ?_
  have c1 : 1 / (4 * (n i : ℝ) ^ 2) ≤ 1 / (4 * (P i / (2*K)) ^ 2) := by gcongr
  have c2 : 1 / (4 * (s i : ℝ) ^ 2) ≤ 1 / (4 * (P i / (2*K)) ^ 2) := by gcongr
  have c3 : 1 / (8 * ((n i : ℝ) * s i)) ≤ 1 / (8 * ((P i / (2*K)) * (P i / (2*K)))) := by gcongr
  calc _ ≤ (K * Real.sqrt (P i)) ^ 3 * (1 / (4 * (P i / (2*K)) ^ 2) + 1 / (4 * (P i / (2*K)) ^ 2) + 1 / (8 * ((P i / (2*K)) * (P i / (2*K))))) := by
        gcongr
    _ = 5/2 * K ^ 5 * (Real.sqrt (P i))⁻¹ := by
        obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (P i) := ⟨_, rfl⟩
        have hr2 : P i = r ^ 2 := by rw [hr, Real.sq_sqrt hP.le]
        have hr0 : 0 < r := hr ▸ hs
        rw [← hr, hr2]; field_simp; ring
    _ ≤ _ := by gcongr; norm_num

theorem quot : Tendsto (fun i => ((n i : ℝ) + s i) / s i) L (𝓝 2) := by
  have hK := H.pos
  have hb : Tendsto (fun i => 2 * K ^ 2 * (Real.sqrt (P i))⁻¹) L (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp H.top)).const_mul (2 * K ^ 2)
    rwa [mul_zero] at this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [H.facts] with i ⟨hP, h1, h2, h3, h4⟩
  have hs := Real.sqrt_pos.2 hP
  have q0 : 0 < P i / (2 * K) := by positivity
  have hs' : (0:ℝ) < s i := q0.trans_le h4
  rw [show ((n i : ℝ) + s i) / s i - 2 = -((s i - n i) / s i) by field_simp; ring, norm_neg, Real.norm_eq_abs, abs_div, abs_of_pos hs']
  calc _ ≤ K * Real.sqrt (P i) / (P i / (2*K)) := by gcongr
    _ = _ := by
        obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (P i) := ⟨_, rfl⟩
        have hr2 : P i = r ^ 2 := by rw [hr, Real.sq_sqrt hP.le]
        have hr0 : 0 < r := hr ▸ hs
        rw [← hr, hr2]; field_simp

/-- **Local central limit theorem.** -/
theorem clt : Tendsto (fun i => ((n i + s i).choose (s i) : ℝ) * 2⁻¹ ^ (n i + s i) * Real.sqrt (P i) /
    bell ((n i : ℝ) / P i) (((s i : ℝ) - n i) / Real.sqrt (P i))) L (𝓝 (Real.sqrt 2 / Real.sqrt Real.pi)) := by
  have hK := H.pos
  obtain ⟨tn, ts⟩ := H.tops
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have st := Stirling.tendsto_stirlingSeq_sqrt_pi
  have g1 := (st.comp (tn.atTop_add_atTop ts)).div ((st.comp tn).mul (st.comp ts)) (by positivity)
  have g2 := (Real.continuous_sqrt.tendsto 2).comp H.quot
  have g := (g1.mul g2).mul H.exp_limit
  have e : Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.sqrt 2 * 1 = Real.sqrt 2 / Real.sqrt Real.pi := by
    field_simp
  rw [e] at g
  refine g.congr' ?_
  filter_upwards [H.facts] with i ⟨hP, h1, h2, h3, h4⟩
  have hs := Real.sqrt_pos.2 hP
  have q0 : 0 < P i / (2 * K) := by positivity
  have q1 : P i / (2 * K) ≤ n i := le_trans (by gcongr; linarith) h1
  have hn : (0:ℝ) < n i := q0.trans_le q1
  have hs' : (0:ℝ) < s i := q0.trans_le h4
  have hn0 : n i ≠ 0 := by rintro h; simp [h] at hn
  have hs0 : s i ≠ 0 := by rintro h; simp [h] at hs'
  rw [binom_eq hn0 hs0]
  have b1 : bell ((n i : ℝ) / P i) (((s i : ℝ) - n i) / Real.sqrt (P i)) =
      Real.exp (-(((s i : ℝ) - n i) ^ 2 / (4 * n i))) * Real.sqrt (P i) / Real.sqrt (2 * n i) := by
    unfold bell
    rw [div_pow, Real.sq_sqrt hP.le, show 2 * ((n i : ℝ) / P i) = 2 * n i / P i by ring, Real.sqrt_div (by positivity)]
    rw [show ((s i : ℝ) - n i) ^ 2 / P i / (4 * (n i / P i)) = ((s i : ℝ) - n i) ^ 2 / (4 * n i) by field_simp]
    field_simp
  have b2 : Real.sqrt (((n i : ℝ) + s i) / s i) = Real.sqrt (2 * (n i + s i)) / Real.sqrt (2 * s i) := by
    rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp
  have b3 : (0:ℝ) < Real.sqrt (2 * n i) := by positivity
  have b4 : (0:ℝ) < Real.sqrt (2 * s i) := by positivity
  have a1 := stirling_pos hn0
  have a2 := stirling_pos hs0
  simp only [Function.comp_apply, Pi.div_apply]
  rw [b1, b2, Real.exp_neg, Real.exp_add (_ + _) (((s i : ℝ) - n i) ^ 2 / (4 * n i))]
  have := Real.exp_pos (((s i : ℝ) - n i) ^ 2 / (4 * n i))
  field_simp

/-- The same for the chunks which do not hold the marked link. -/
theorem clt' : Tendsto (fun i => ((n i + s i - 1).choose (s i) : ℝ) * 2⁻¹ ^ (n i + s i) * Real.sqrt (P i) /
    bell ((n i : ℝ) / P i) (((s i : ℝ) - n i) / Real.sqrt (P i))) L (𝓝 (Real.sqrt 2 / Real.sqrt Real.pi / 2)) := by
  have hK := H.pos
  have h := H.quot
  have h1 : Tendsto (fun i => (1:ℝ) - (((n i : ℝ) + s i) / s i)⁻¹) L (𝓝 (1 - 2⁻¹)) := tendsto_const_nhds.sub (h.inv₀ (by norm_num))
  have g := H.clt.mul h1
  rw [show Real.sqrt 2 / Real.sqrt Real.pi * (1 - 2⁻¹) = Real.sqrt 2 / Real.sqrt Real.pi / 2 by ring] at g
  refine g.congr' ?_
  filter_upwards [H.facts] with i ⟨hP, h1, h2, h3, h4⟩
  have q0 : 0 < P i / (2 * K) := by positivity
  have q1 : P i / (2 * K) ≤ n i := le_trans (by gcongr; linarith) h1
  have hn : (0:ℝ) < n i := q0.trans_le q1
  have hs' : (0:ℝ) < s i := q0.trans_le h4
  have hn0 : n i ≠ 0 := by rintro h; simp [h] at hn
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have a1 : ((n i + s i - 1).choose (s i) : ℝ) = (n i + s i).choose (s i) * (1 - (((n i : ℝ) + s i) / s i)⁻¹) := by
    have := Nat.choose_mul_succ_eq (k + s i) (s i)
    have a2 : ((k + s i).choose (s i) : ℝ) * (k + s i + 1) = (k + s i + 1).choose (s i) * (k + 1) := by
      rw [show k + s i + 1 - s i = k + 1 by omega] at this
      exact_mod_cast this
    rw [show n i + s i - 1 = k + s i by omega, show n i + s i = k + s i + 1 by omega, inv_div, one_sub_div (by positivity),
      ← mul_div_assoc, eq_div_iff (by positivity), hk]
    push_cast
    rw [show (k:ℝ) + 1 + s i = k + s i + 1 by ring, a2]; ring
  rw [a1]; ring
end Slice

/-- f on the scale P, along any filter. -/
theorem f_limit (hP : Tendsto P L atTop) {k : ι → ℕ} {s : ℝ} (hs : 0 < s) (hk : Tendsto (fun j => (k j : ℝ) / P j) L (𝓝 s)) :
    Tendsto (fun j => S03.f (k j) * P j ^ 2 / Real.log (P j)) L (𝓝 (8 / (Real.pi ^ 2 * s ^ 2))) := by
  have hl : Tendsto (fun j => Real.log (P j)) L atTop := Real.tendsto_log_atTop.comp hP
  have hkr : Tendsto (fun j => (k j : ℝ)) L atTop := by
    refine (hk.pos_mul_atTop hs hP).congr' ?_
    filter_upwards [hP.eventually_gt_atTop 0] with j hj
    field_simp
  have hkn : Tendsto k L atTop := tendsto_natCast_atTop_iff.1 hkr
  have h1 := P483.disk_bounds.2.1.comp hkn
  have h2 : Tendsto (fun j => Real.log (k j) / Real.log (P j)) L (𝓝 1) := by
    have a1 : Tendsto (fun j => Real.log ((k j : ℝ) / P j) / Real.log (P j)) L (𝓝 0) :=
      ((Real.continuousAt_log hs.ne').tendsto.comp hk).div_atTop hl
    have a2 := a1.add_const 1
    rw [zero_add] at a2
    refine a2.congr' ?_
    filter_upwards [hP.eventually_gt_atTop 0, hkr.eventually_gt_atTop 0, hl.eventually_gt_atTop 0] with j b1 b2 b3
    rw [Real.log_div b2.ne' b1.ne']; field_simp; ring
  have h3 := ((h1.mul h2).mul_const (8 / Real.pi ^ 2)).div (hk.pow 2) (by positivity)
  rw [one_mul, one_mul, div_div] at h3
  refine h3.congr' ?_
  filter_upwards [hkr.eventually_gt_atTop 1, hl.eventually_gt_atTop 0, hP.eventually_gt_atTop 0] with j b2 b3 b5
  have b4 := Real.log_pos b2
  have hpi := Real.pi_pos
  simp only [Function.comp, Pi.div_apply]
  field_simp

#print axioms Slice.clt'
#print axioms f_limit
end CriticalFK.P1924
