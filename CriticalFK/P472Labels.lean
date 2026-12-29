import CriticalFK.P114Seam
import CriticalFK.P114Shift

/-! P472, part 48: the labels of a circle, in one run and in two runs from a point. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
namespace CriticalFK.P472
open S04

variable {ν : Measure ℂ} {s : ℝ} {x : ℂ}

theorem run_cont (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) (i : Bool) :
    Continuous fun q : ℝ => boundaryLabel ν x ((if i then q else -q) / s) := by
  refine (P91.label_cont hs H hx).comp (g := boundaryLabel ν x) (f := fun q : ℝ => (if i then q else -q) / s) ?_
  cases i <;> simp <;> fun_prop

theorem run_unit (hx : x ∈ boundaryCircle) (t : ℝ) : ‖boundaryLabel ν x t‖ = 1 := P91.label_mem ν hx t

/-- Every point of the circle has a label in the unit interval. -/
theorem run_surj (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ c ∈ Icc (0 : ℝ) 1, boundaryLabel ν x c = z := by
  obtain ⟨u, hu, e⟩ : ∃ u ∈ Icc (0 : ℝ) 1, circleFrom x u = z :=
    ⟨turn x z, ⟨(P91.turn_mem x z).1, (P91.turn_mem x z).2.le⟩, P91.circleFrom_turn hx hz⟩
  exact ⟨P91.cdf ν s x u, P91.cdf_mem hs H hu, by rw [P91.label_cdf hs H hx hu, e]⟩

theorem run_all (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) (i : Bool) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ q ∈ Icc (0 : ℝ) s, boundaryLabel ν x ((if i then q else -q) / s) = z := by
  obtain ⟨c, hc, e⟩ := run_surj hs H hx hz
  cases i
  · refine ⟨s * (1 - c), ⟨mul_nonneg hs.le (by linarith [hc.2]), by nlinarith [hc.1]⟩, ?_⟩
    rw [← e, show (if false = true then s * (1 - c) else -(s * (1 - c))) / s = c + ((-1 : ℤ) : ℝ) by
      rw [ite_eq_right (by simp)]; push_cast; field_simp; ring, P114.label_int]
  · refine ⟨s * c, ⟨mul_nonneg hs.le hc.1, by nlinarith [hc.2]⟩, ?_⟩
    rw [← e, show (if true = true then s * c else -(s * c)) / s = c by rw [ite_eq_left rfl]; field_simp]

/-- One run closes only at its ends. -/
theorem run_eq (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) (i : Bool) {q q' : ℝ} (hq : q ∈ Icc (0 : ℝ) s) (hq' : q' ∈ Icc (0 : ℝ) s)
    (e : boundaryLabel ν x ((if i then q else -q) / s) = boundaryLabel ν x ((if i then q' else -q') / s)) :
    q = q' ∨ (q = 0 ∧ q' = s) ∨ (q = s ∧ q' = 0) := by
  obtain ⟨n, hn⟩ := P114.label_eq_int hs H hx e
  have key : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) s → b ∈ Icc (0 : ℝ) s → ∀ n : ℤ, a / s - b / s = n → a = b ∨ (a = 0 ∧ b = s) ∨ (a = s ∧ b = 0) := by
    intro a b ha hb n hn
    have h1 : a - b = n * s := by field_simp at hn; linarith
    have h2 : (n : ℝ) ≤ 1 := by by_contra k; push Not at k; nlinarith [ha.2, hb.1]
    have h3 : (-1 : ℝ) ≤ n := by by_contra k; push Not at k; nlinarith [hb.2, ha.1]
    have h2' : n ≤ 1 := by exact_mod_cast h2
    have h3' : -1 ≤ n := by exact_mod_cast h3
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    · push_cast at h1; exact Or.inr (Or.inl ⟨by linarith [ha.1, hb.2], by linarith [ha.1, hb.2]⟩)
    · push_cast at h1; exact Or.inl (by linarith)
    · push_cast at h1; exact Or.inr (Or.inr ⟨by linarith [hb.1, ha.2], by linarith [hb.1, ha.2]⟩)
  cases i
  · refine key hq hq' (-n) ?_
    rw [ite_eq_right (by simp), ite_eq_right (by simp)] at hn
    push_cast; rw [← hn]; ring
  · refine key hq hq' n ?_
    rwa [ite_eq_left rfl, ite_eq_left rfl] at hn

/-- The lengths of the two runs. -/
def sd (l r : ℝ) (i : Bool) : ℝ := if i then r else l

/-- **Two runs from one point**, of lengths `l` and `r`, meet only at their ends. -/
theorem fork_eq {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (hs : s = l + r) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) {i i' : Bool} {u u' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (e : boundaryLabel ν x ((if i then u * sd l r i else -(u * sd l r i)) / s) = boundaryLabel ν x ((if i' then u' * sd l r i' else -(u' * sd l r i')) / s)) :
    (i = i' ∧ u = u') ∨ (u = 0 ∧ u' = 0) ∨ (u = 1 ∧ u' = 1) := by
  have h0 : 0 < s := by linarith
  have same : ∀ {t : ℝ}, 0 < t → t < s → ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → ∀ n : ℤ, a * t / s - b * t / s = n → a = b := by
    intro t h1 h2 a b ha hb n hn
    have h3 : (a - b) * t = n * s := by field_simp at hn; linarith
    have h4 : (n : ℝ) < 1 := by by_contra k; push Not at k; nlinarith [ha.2, hb.1, mul_le_mul_of_nonneg_right (show a - b ≤ 1 by linarith [ha.2, hb.1]) h1.le]
    have h5 : (-1 : ℝ) < n := by
      by_contra k; push Not at k; nlinarith [mul_le_mul_of_nonneg_right (show -1 ≤ a - b by linarith [ha.1, hb.2]) h1.le]
    have h4' : n < 1 := by exact_mod_cast h4
    have h5' : -1 < n := by exact_mod_cast h5
    obtain rfl : n = 0 := by omega
    push_cast at h3; rw [zero_mul] at h3
    rcases mul_eq_zero.1 h3 with k | k <;> linarith
  have diff : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → ∀ n : ℤ, a * r / s + b * l / s = n → (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by
    intro a b ha hb n hn
    have h3 : a * r + b * l = n * s := by field_simp at hn; linarith
    have p1 := mul_nonneg ha.1 hr.le
    have p2 := mul_nonneg hb.1 hl.le
    have p3 : 0 ≤ (1 - a) * r := mul_nonneg (by linarith [ha.2]) hr.le
    have p4 : 0 ≤ (1 - b) * l := mul_nonneg (by linarith [hb.2]) hl.le
    have h4 : (n : ℝ) ≤ 1 := by by_contra k; push Not at k; nlinarith
    have h5 : (0 : ℝ) ≤ n := by by_contra k; push Not at k; nlinarith
    have h4' : n ≤ 1 := by exact_mod_cast h4
    have h5' : 0 ≤ n := by exact_mod_cast h5
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · push_cast at h3
      have q1 : a * r = 0 := by linarith
      have q2 : b * l = 0 := by linarith
      exact Or.inl ⟨(mul_eq_zero.1 q1).resolve_right hr.ne', (mul_eq_zero.1 q2).resolve_right hl.ne'⟩
    · push_cast at h3
      have q1 : (1 - a) * r = 0 := by nlinarith
      have q2 : (1 - b) * l = 0 := by nlinarith
      exact Or.inr ⟨by linarith [(mul_eq_zero.1 q1).resolve_right hr.ne'], by linarith [(mul_eq_zero.1 q2).resolve_right hl.ne']⟩
  obtain ⟨n, hn⟩ := P114.label_eq_int h0 H hx e
  cases i <;> cases i' <;> simp only [sd, Bool.false_eq_true, ite_false, ite_true] at hn
  · exact Or.inl ⟨rfl, same hl (by linarith) hu hu' (-n) (by push_cast; rw [← hn]; ring)⟩
  · have := diff hu' hu (-n) (by push_cast; rw [← hn]; ring)
    exact Or.inr (this.imp (fun k => ⟨k.2, k.1⟩) fun k => ⟨k.2, k.1⟩)
  · exact Or.inr (diff hu hu' n (by rw [← hn]; ring))
  · exact Or.inl ⟨rfl, same hr (by linarith) hu hu' n hn⟩

theorem fork_all {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (hs : s = l + r) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ i : Bool, ∃ u ∈ Icc (0 : ℝ) 1, boundaryLabel ν x ((if i then u * sd l r i else -(u * sd l r i)) / s) = z := by
  have h0 : 0 < s := by linarith
  obtain ⟨c, hc, e⟩ := run_surj h0 H hx hz
  rcases le_total (c * s) r with k | k
  · refine ⟨true, c * s / r, ⟨div_nonneg (mul_nonneg hc.1 h0.le) hr.le, (div_le_one hr).2 k⟩, ?_⟩
    rw [← e]; congr 1; simp only [sd, ite_true]; field_simp
  · refine ⟨false, (1 - c) * s / l, ⟨div_nonneg (mul_nonneg (by linarith [hc.2]) h0.le) hl.le, (div_le_one hl).2 (by nlinarith)⟩, ?_⟩
    rw [← e, ← P114.label_int ν x c (-1)]; congr 1; simp only [sd, Bool.false_eq_true, ite_false]; push_cast; field_simp; ring

end CriticalFK.P472
