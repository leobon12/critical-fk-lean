import CriticalFK.P481Ring
import CriticalFK.P481Log
import CriticalFK.P481Half
import CriticalFK.P84Area
import CriticalFK.P191Disjoint

/-! P481: the half ring around the red point as a disc. The flags `(0,false), (0,true), (1,false), ...` are passed
clockwise; `z = 1/2` is the middle of the half flag `(0,true)`. -/
noncomputable section
open Set Topology Metric
open scoped Classical unitInterval
namespace CriticalFK.P481
open ST1 S03 P84

/-- The point of a flag at the fraction `s` between the red corner and the interface, `x` along the interface. -/
def pt (s x : I) : Triangle := ⟨(2 * (s:ℝ) * x / 3, 1 - 2 * s / 3), by
  have h1 := s.2.1; have h2 := s.2.2; have h3 := x.2.1; have h4 := x.2.2
  have h5 : 0 ≤ (s:ℝ) * x := mul_nonneg h1 h3
  have h6 : (s:ℝ) * x ≤ s := mul_le_of_le_one_right h1 h4
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> linarith⟩

theorem pt_coordinate (s x : I) : triangleCoordinate (pt s x) = omg + (2 * (s:ℝ) / 3 : ℝ) * (((x:ℝ):ℂ) - omg) := by
  simp only [triangleCoordinate, pt, omg]; push_cast; ring

theorem pt_continuous : Continuous fun p : I × I => pt p.1 p.2 := by
  unfold pt
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem pt_bary (s x : I) (hs : 0 < (s:ℝ)) (hs1 : (s:ℝ) ≤ 1) (hx : 0 < (x:ℝ)) (hx1 : (x:ℝ) < 1) :
    ∀ i, 0 < barycentric (pt s x) i := by
  have h1 := mul_pos hs hx
  have h2 := mul_lt_mul_of_pos_left hx1 hs
  intro i
  fin_cases i
  · change 0 < 1 - 2 * (s:ℝ) * x / 3 - (1 - 2 * s / 3); linarith
  · change 0 < 2 * (s:ℝ) * x / 3; linarith
  · change 0 < 1 - 2 * (s:ℝ) / 3; linarith

/-- The position of a point of a flag on the clock with `2 k` hours. -/
def hour (b : Bool) (x : I) : ℝ := if b then 2 - x else x

theorem hour_mem (b : Bool) (x : I) : 0 ≤ hour b x ∧ hour b x ≤ 2 := by
  have h3 := x.2.1; have h4 := x.2.2
  cases b
  · change 0 ≤ (x:ℝ) ∧ (x:ℝ) ≤ 2; constructor <;> linarith
  · change 0 ≤ 2 - (x:ℝ) ∧ 2 - (x:ℝ) ≤ 2; constructor <;> linarith

def turnAt (k : ℕ) (q : ℝ) : ℂ := Complex.exp ((-(Real.pi * (q - 3/2) / k) : ℝ) * Complex.I)

/-- The point of the disc for a point of a flag. -/
def mm (k : ℕ) (a : (Fin (k+0) × Bool) × (I × I)) : ℂ :=
  ((a.2.1:ℝ) : ℂ) * turnAt k (2 * (a.1.1.val : ℝ) + hour a.1.2 a.2.2)

theorem turnAt_norm (k : ℕ) (q : ℝ) : ‖turnAt k q‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem mm_norm (k : ℕ) (a) : ‖mm k a‖ = a.2.1 := by
  rw [mm, norm_mul, turnAt_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg a.2.1.2.1]

theorem mm_continuous (k : ℕ) : Continuous (mm k) := by
  refine continuous_prod_of_discrete_left.2 fun ⟨i, b⟩ => ?_
  cases b <;> simp only [mm, turnAt, hour, ite_true, Bool.false_eq_true, ite_false] <;> fun_prop

theorem turnAt_eq {k : ℕ} (hk : 0 < k) {p q : ℝ} (h : turnAt k p = turnAt k q) : ∃ n : ℤ, p = q + 2 * k * n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : ((-(Real.pi * (p - 3/2) / k) : ℝ) : ℂ) = ((-(Real.pi * (q - 3/2) / k) + n * (2 * Real.pi) : ℝ) : ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hn]; push_cast; ring
  have h2 := Complex.ofReal_injective h1
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hp := Real.pi_ne_zero
  refine ⟨-n, ?_⟩
  field_simp at h2
  push_cast
  linarith

/-- Which points of the flags have the same hour. -/
theorem hour_cases {k : ℕ} {i j : Fin (k+0)} {b c : Bool} {x y : I} {n : ℤ}
    (h : 2 * (i.val:ℝ) + hour b x = 2 * (j.val:ℝ) + hour c y + 2 * k * n) :
    (i = j ∧ hour b x = hour c y) ∨ (i = cyclicNext j ∧ hour b x = 0 ∧ hour c y = 2) ∨
      (j = cyclicNext i ∧ hour c y = 0 ∧ hour b x = 2) := by
  obtain ⟨b0, b2⟩ := hour_mem b x
  obtain ⟨c0, c2⟩ := hour_mem c y
  have hi : i.val < k := i.isLt
  have hj : j.val < k := j.isLt
  have hki : (0:ℤ) < k := by omega
  have e : 2 * (((i.val:ℤ) - j.val - k * n : ℤ) : ℝ) = hour c y - hour b x := by push_cast; linarith
  set d : ℤ := (i.val:ℤ) - j.val - k * n with hd
  have d1 : (d:ℝ) ≤ 1 := by linarith
  have d2 : (-1:ℝ) ≤ d := by linarith
  have d1' : d ≤ 1 := by exact_mod_cast d1
  have d2' : -1 ≤ d := by exact_mod_cast d2
  have next (i j : Fin (k+0)) (n : ℤ) (h : (i.val:ℤ) = j.val + 1 + k * n) : i = cyclicNext j := by
    have hi : i.val < k := i.isLt
    apply Fin.ext
    change i.val = (j.val + 1) % k
    have h1 : ((i.val:ℕ):ℤ) = ((j.val + 1) % k : ℕ) := by
      push_cast
      rw [← Int.add_mul_emod_self_left _ (k:ℤ) n, ← h, Int.emod_eq_of_lt (by omega) (by omega)]
    exact_mod_cast h1
  have h3 : d = 0 ∨ d = 1 ∨ d = -1 := by omega
  rcases h3 with h3 | h3 | h3
  · left
    have h4 : (i.val:ℤ) - j.val = k * n := by omega
    have h5 : n = 0 := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · nlinarith
      · nlinarith
    rw [h5, mul_zero] at h4
    refine ⟨Fin.ext (by omega), ?_⟩
    rw [h3] at e; simp at e; linarith
  · right; left
    rw [h3] at e; push_cast at e
    exact ⟨next i j n (by omega), by linarith, by linarith⟩
  · right; right
    rw [h3] at e; push_cast at e
    refine ⟨next j i (-n) ?_, by linarith, by linarith⟩
    rw [mul_neg]; omega

theorem hour_zero {b : Bool} {x : I} (h : hour b x = 0) : b = false ∧ x = 0 := by
  have h3 := x.2.1; have h4 := x.2.2
  cases b
  · exact ⟨rfl, Subtype.ext h⟩
  · change 2 - (x:ℝ) = 0 at h; linarith
theorem hour_two {b : Bool} {x : I} (h : hour b x = 2) : b = true ∧ x = 0 := by
  have h3 := x.2.1; have h4 := x.2.2
  cases b
  · change (x:ℝ) = 2 at h; linarith
  · exact ⟨rfl, Subtype.ext (by change 2 - (x:ℝ) = 2 at h; change (x:ℝ) = 0; linarith)⟩
theorem hour_eq {b c : Bool} {x y : I} (h : hour b x = hour c y) : x = y ∧ (b = c ∨ x = 1) := by
  have h3 := x.2.1; have h4 := x.2.2; have h5 := y.2.1; have h6 := y.2.2
  cases b <;> cases c <;> simp only [hour, ite_true, Bool.false_eq_true, ite_false] at h
  · exact ⟨Subtype.ext h, Or.inl rfl⟩
  · have hx : (x:ℝ) = 1 := by linarith
    have hy : (y:ℝ) = 1 := by linarith
    exact ⟨Subtype.ext (hx.trans hy.symm), Or.inr (Subtype.ext hx)⟩
  · have hx : (x:ℝ) = 1 := by linarith
    have hy : (y:ℝ) = 1 := by linarith
    exact ⟨Subtype.ext (hx.trans hy.symm), Or.inr (Subtype.ext hx)⟩
  · exact ⟨Subtype.ext (by linarith), Or.inl rfl⟩

theorem hour_surj {k : ℕ} (hk : 0 < k) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 2 * k) :
    ∃ (i : Fin (k+0)) (b : Bool) (x : I), 2 * (i.val:ℝ) + hour b x = q := by
  rcases hq1.eq_or_lt with rfl | hq1
  · refine ⟨⟨k - 1, by omega⟩, true, 0, ?_⟩
    change 2 * ((k - 1 : ℕ) : ℝ) + (2 - 0) = _
    rw [Nat.cast_sub hk]; push_cast; ring
  let i := ⌊q / 2⌋₊
  have hi1 : (i:ℝ) ≤ q / 2 := Nat.floor_le (by positivity)
  have hi2 : q / 2 < i + 1 := Nat.lt_floor_add_one _
  have hik : i < k + 0 := by
    rw [Nat.add_zero, Nat.floor_lt (by positivity)]; linarith
  by_cases h : q - 2 * i ≤ 1
  · exact ⟨⟨i, hik⟩, false, ⟨q - 2 * i, by linarith, h⟩, by simp only [hour, Bool.false_eq_true, ite_false]; ring⟩
  · exact ⟨⟨i, hik⟩, true, ⟨2 - (q - 2 * i), by linarith, by linarith⟩, by simp only [hour, ite_true]; ring⟩

/-- Every point of the disc has an hour. -/
theorem mm_surj {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : ‖z‖ ≤ 1) : ∃ a, mm k a = z := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hp := Real.pi_pos
  let u : ℝ := (3/2 - k * z.arg / Real.pi) / (2 * k)
  let q : ℝ := 2 * k * Int.fract u
  have hq0 : 0 ≤ q := mul_nonneg (by positivity) (Int.fract_nonneg _)
  have hq1 : q < 2 * k := mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)
  have hq : turnAt k q = Complex.exp (z.arg * Complex.I) := by
    unfold turnAt
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨⌊u⌋, ?_⟩
    have e : -(Real.pi * (q - 3/2) / k) = z.arg + ⌊u⌋ * (2 * Real.pi) := by
      have e1 : q = 2 * k * (u - ⌊u⌋) := by simp only [q, Int.fract]
      rw [e1]; simp only [u]; field_simp; ring
    rw [e]; push_cast; ring
  obtain ⟨i, b, x, hx⟩ := hour_surj hk hq0 hq1.le
  refine ⟨((i, b), (⟨‖z‖, norm_nonneg z, hz⟩, x)), ?_⟩
  simp only [mm]
  rw [hx, hq, Complex.norm_mul_exp_arg_mul_I]

#print axioms mm_surj
end CriticalFK.P481
