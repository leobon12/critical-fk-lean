import CriticalFK.P1377Plan
import CriticalFK.P661Marks

/-! P1480: elementary limits. The outer base over a slot, in normalised units; targets in a given interval of the ring;
a finite net of an interval. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P1480

/-- A mark in a given interval, after the rotation by `m`. -/
theorem fract_window {m c d : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (h0 : 0 ≤ c) (h1 : c < d) (h2 : d ≤ 1) :
    ∃ u v, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧ ∀ t ∈ Ioo u v, Int.fract (t + m) ∈ Ioo c d := by
  by_cases h : m < d
  · refine ⟨max c m - m, d - m, by linarith [le_max_right c m], by linarith [max_lt h1 h], by linarith [hm.1], ?_⟩
    rintro t ⟨a, b⟩
    have h3 := le_max_left c m
    rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
    exact ⟨by linarith, by linarith⟩
  · refine ⟨c + 1 - m, d + 1 - m, by linarith [hm.2], by linarith, by linarith, ?_⟩
    rintro t ⟨a, b⟩
    rw [← Int.fract_sub_one, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
    exact ⟨by linarith, by linarith⟩

/-- Reflection for the left side. -/
def turnTo (left : Bool) (X : ℝ) : ℝ := if left then 1 - X else X

theorem mark_window {f : ℕ → ℝ} {m c d : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hf : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ n, f (n + 1) ∈ Ioo u v) (left : Bool) (h0 : 0 ≤ c) (h1 : c < d) (h2 : d ≤ 1) :
    ∃ n, f (n + 1) ∈ Ioo (0 : ℝ) 1 ∧ turnTo left (Int.fract (f (n + 1) + m)) ∈ Ioo c d := by
  cases left
  · obtain ⟨u, v, a1, a2, a3, a4⟩ := fract_window hm h0 h1 h2
    obtain ⟨n, hn⟩ := hf u v a1 a2 a3
    exact ⟨n, ⟨a1.trans_lt hn.1, hn.2.trans_le a3⟩, a4 _ hn⟩
  · obtain ⟨u, v, a1, a2, a3, a4⟩ := fract_window hm (c := 1 - d) (d := 1 - c) (by linarith) (by linarith) (by linarith)
    obtain ⟨n, hn⟩ := hf u v a1 a2 a3
    refine ⟨n, ⟨a1.trans_lt hn.1, hn.2.trans_le a3⟩, ?_⟩
    obtain ⟨b1, b2⟩ := a4 _ hn
    change 1 - _ ∈ _
    exact ⟨by linarith, by linarith⟩

/-- Finitely many points, each strictly inside, such that each point of the interval has one within `h`. -/
theorem finite_net {u v h : ℝ} (huv : u < v) (hh : 0 < h) {N : Type} (Y : N → ℝ)
    (hY : ∀ c d, u ≤ c → c < d → d ≤ v → ∃ n, Y n ∈ Ioo c d) :
    ∃ F : Finset N, (∀ n ∈ F, Y n ∈ Ioo u v) ∧ ∀ y ∈ Icc u v, ∃ n ∈ F, |y - Y n| < h := by
  obtain ⟨t, ht, hf, hc⟩ := (isCompact_Icc (a := u) (b := v)).finite_cover_balls (show 0 < h / 2 by positivity)
  have key : ∀ c ∈ t, ∃ n, Y n ∈ Ioo u v ∧ |c - Y n| < h / 2 := by
    intro c hct
    obtain ⟨a1, a2⟩ := ht hct
    obtain ⟨n, hn⟩ := hY (max u (c - h / 2)) (min v (c + h / 2)) (le_max_left _ _)
      (max_lt (lt_min huv (by linarith)) (lt_min (by linarith) (by linarith))) (min_le_left _ _)
    obtain ⟨b1, b2⟩ := max_lt_iff.1 hn.1
    obtain ⟨b3, b4⟩ := lt_min_iff.1 hn.2
    exact ⟨n, ⟨b1, b3⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have : Nonempty N := ⟨(hY u v le_rfl huv le_rfl).choose⟩
  choose! g hg using key
  refine ⟨hf.toFinset.image g, ?_, fun y hy => ?_⟩
  · intro n hn
    obtain ⟨c, h1, rfl⟩ := Finset.mem_image.1 hn
    exact (hg c (hf.mem_toFinset.1 h1)).1
  · obtain ⟨c, h1, h2⟩ := mem_iUnion₂.1 (hc hy)
    refine ⟨g c, Finset.mem_image_of_mem g (hf.mem_toFinset.2 h1), ?_⟩
    have h3 := (hg c h1).2
    have h4 : |y - c| < h / 2 := h2
    calc |y - Y (g c)| ≤ |y - c| + |c - Y (g c)| := abs_sub_le _ _ _
      _ < h := by linarith

/-- The outer number over the slot `i`, numerically. All errors are measured by `E`. -/
theorem over_close {left : Bool} {O p i o A B E : ℝ} (hbal : |O - p| ≤ E)
    (hA : |A - (if left then o else O - o - 1)| ≤ E) (hB : |B - (if left then o + 1 else O - o)| ≤ E)
    (h1 : A ≤ p - i) (h2 : p - i ≤ B) : |o - (if left then O - i else i)| ≤ 2 * E + 1 := by
  rw [abs_le] at *
  cases left <;> simp only [Bool.false_eq_true, ite_false, ite_true] at * <;> constructor <;> linarith [hbal.1, hbal.2, hA.1, hA.2, hB.1, hB.2]

/-- From the slot to the normalised position of its outer base. -/
theorem position_close {left : Bool} {O p i o X E η : ℝ} (hO : 0 < O) (hp : 0 < p) (hbal : |O - p| ≤ E) (hi0 : 0 ≤ i) (hip : i ≤ p)
    (hX : |i / p - X| ≤ η) (ho : |o - (if left then O - i else i)| ≤ 2 * E + 1) :
    |o / O - turnTo left X| ≤ (3 * E + 1) / O + η := by
  have h1 : |i / O - i / p| ≤ E / O := by
    have : i / O - i / p = (i / p) * (p - O) / O := by field_simp
    rw [this, abs_div, abs_of_pos hO, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
    refine div_le_div_of_nonneg_right ?_ hO.le
    have h2 : i / p ≤ 1 := (div_le_one hp).2 hip
    nlinarith [abs_nonneg (O - p)]
  have h2 : |o / O - (if left then 1 - i / O else i / O)| ≤ (2 * E + 1) / O := by
    have : o / O - (if left then 1 - i / O else i / O) = (o - (if left then O - i else i)) / O := by
      cases left <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> field_simp
    rw [this, abs_div, abs_of_pos hO]
    exact div_le_div_of_nonneg_right ho hO.le
  have e : (3 * E + 1) / O = (2 * E + 1) / O + E / O := by rw [← add_div]; congr 1; ring
  rw [e]
  unfold turnTo
  rw [abs_le] at *
  cases left <;> simp only [Bool.false_eq_true, ite_false, ite_true] at * <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hX.1, hX.2]

end CriticalFK.P1480
#print axioms CriticalFK.P1480.finite_net
#print axioms CriticalFK.P1480.position_close
