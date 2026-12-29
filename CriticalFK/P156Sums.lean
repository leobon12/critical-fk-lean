import CriticalFK.P156Limit
import CriticalFK.P142Enumeration

/-! The sums over the measurable enumeration of the jumps are sums over all times. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04 S07

variable {p : ℝ}

/-- The sign attached to the Boolean. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]

/-- Contribution of one time and one side. -/
def tm (b : Bool) (p : ℝ) (v : CornerPath) (j : ℝ≥0 × Side) : ℝ≥0∞ :=
  if IsJump v j ∧ 0 < sg b * sideJump v j.2 j.1 then ENNReal.ofReal (|sideJump v j.2 j.1| ^ p) else 0

lemma offspring_tm (b : Bool) (p : ℝ) (v : CornerPath) :
    offspringPower b p v = ∑' j, tm b p v j := by
  have he := P142.isJumpEnumeration
  have h1 : ∀ n, (if (if b then positiveJump v n else negativeJump v n) then
      ENNReal.ofReal (Real.rpow (jumpSize v n) p) else 0) =
      ∑' j, if jumpEnumeration v n = some j then tm b p v j else 0 := by
    intro n
    unfold positiveJump negativeJump jumpSize
    cases hn : jumpEnumeration v n with
    | none => simp
    | some j =>
      have hj : IsJump v j := (((he.2 v).1 j).2 ⟨n, hn⟩)
      rw [tsum_eq_single j (fun j' h => ite_eq_right fun h' => h (Option.some_injective _ h').symm),
        ite_eq_left rfl]
      cases b <;> simp [tm, sg, hj]
  unfold offspringPower
  simp only [h1]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun j => ?_
  by_cases hj : IsJump v j
  · obtain ⟨n, hn⟩ := ((he.2 v).1 j).1 hj
    rw [tsum_eq_single n fun m hm => ite_eq_right fun h' => hm ((he.2 v).2 _ _ _ h' hn), ite_eq_left hn]
  · have : tm b p v j = 0 := ite_eq_right fun h => hj h.1
    simp [this]

lemma tsum_side (f : Side → ℝ≥0∞) : ∑' a, f a = f .left + f .right := by
  letI : Fintype Side := ⟨{.left, .right}, fun a => by cases a <;> simp⟩
  rw [tsum_fintype]
  exact Finset.sum_pair (by simp)

lemma coordinate_leftLim (w : CadlagPath) (a : Side) {s : ℝ≥0} (hs : 0 < s) :
    coordinate a (Function.leftLim w.val s) = Function.leftLim (fun t => coordinate a (w.val t)) s := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  have hc := continuous_coordinate a
  exact tendsto_nhds_unique ((hc.tendsto _).comp (w.2.tendsto_nhdsLT_leftLim s))
    ((w.2.continuous_comp hc).tendsto_nhdsLT_leftLim s)

lemma coordinate_sub (a : Side) (x y : ℝ × ℝ) : coordinate a (x - y) = coordinate a x - coordinate a y := by
  cases a <;> rfl

lemma tm_fo (b : Bool) (p : ℝ) {v : CornerPath} (hv : CornerRegular v) (s : ℝ≥0) (a : Side) :
    tm b p v (s, a) = if 0 < s then
      ENNReal.ofReal (fo a (sg b) p (Function.leftLim v.2.val s, v.2.val s)) else 0 := by
  obtain ⟨-, -, -, hq, hl, hz, -⟩ := hv
  by_cases hs : 0 < s
  · rw [ite_eq_left hs]
    have hj : coordinate a (v.2.val s - Function.leftLim v.2.val s) = sideJump v a s := by
      rw [coordinate_sub, coordinate_leftLim _ _ hs]; rfl
    unfold tm fo
    simp only [hj]
    by_cases hv1 : (s : ℝ≥0∞) < v.1
    · have hL : Function.leftLim v.2.val s ∈ positiveQuadrant := by
        have h1 := hl .left s hs hv1
        have h2 := hl .right s hs hv1
        have g1 : 0 < coordinate .left (Function.leftLim v.2.val s) := by
          rw [coordinate_leftLim _ _ hs]; exact h1
        have g2 : 0 < coordinate .right (Function.leftLim v.2.val s) := by
          rw [coordinate_leftLim _ _ hs]; exact h2
        exact ⟨g1, g2⟩
      by_cases hp : 0 < sg b * sideJump v a s
      · have hne : sideJump v a s ≠ 0 := fun h => by rw [h, mul_zero] at hp; exact lt_irrefl _ hp
        rw [ite_eq_left ⟨⟨hs, hv1, hne⟩, hp⟩, ite_eq_left ⟨hL, hq s hv1, hp⟩]
        congr 2
        rw [← abs_of_pos hp, abs_mul, abs_sg, one_mul]
      · rw [ite_eq_right fun h => hp h.2, ite_eq_right fun h => hp h.2.2, ENNReal.ofReal_zero]
    · rw [ite_eq_right fun h => hv1 h.1.2.1, ite_eq_right, ENNReal.ofReal_zero]
      rintro ⟨-, h, -⟩
      rw [hz s (not_lt.1 hv1)] at h
      exact lt_irrefl _ h.1
  · rw [ite_eq_right hs]
    exact ite_eq_right fun h => hs h.1.1

/-- The offspring power is the sum over the two sides of the sums over time. -/
theorem offspring_Js (b : Bool) (p : ℝ) {v : CornerPath} (hv : CornerRegular v) :
    offspringPower b p v = Js .left (sg b) p v.2 + Js .right (sg b) p v.2 := by
  rw [offspring_tm, ← tsum_side fun a => Js a (sg b) p v.2]
  have h := ENNReal.tsum_prod (f := fun (s : ℝ≥0) (a : Side) => tm b p v (s, a))
  refine h.trans ?_
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun a => tsum_congr fun s => tm_fo b p hv s a

end CriticalFK.P156
