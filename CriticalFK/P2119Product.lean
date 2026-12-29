import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! P2119: a mass on finitely many coordinates which changes like a product when one coordinate is exchanged is a product. -/
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P2119

variable {ι E : Type*} [Fintype ι]

omit [Fintype ι] in
theorem exchange_eq {A : (ι → E) → ℝ≥0∞} {w : ι → E → ℝ≥0∞}
    (h : ∀ v i G, A v * w i G ≤ A (Function.update v i G) * w i (v i)) (v : ι → E) (i : ι) (G : E) :
    A v * w i G = A (Function.update v i G) * w i (v i) := by
  refine le_antisymm (h v i G) ?_
  have := h (Function.update v i G) i (v i)
  simpa using this

omit [Fintype ι] in
/-- All coordinates of a finite set exchanged. -/
theorem exchange_set {A : (ι → E) → ℝ≥0∞} {w : ι → E → ℝ≥0∞}
    (h : ∀ v i G, A v * w i G ≤ A (Function.update v i G) * w i (v i)) (v v' : ι → E) (J : Finset ι) :
    A v * ∏ i ∈ J, w i (v' i) = A (fun i => if i ∈ J then v' i else v i) * ∏ i ∈ J, w i (v i) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    have e := exchange_eq h (fun i => if i ∈ J then v' i else v i) a (v' a)
    have hu : Function.update (fun i => if i ∈ J then v' i else v i) a (v' a) = fun i => if i ∈ insert a J then v' i else v i := by
      funext i
      by_cases hi : i = a
      · subst hi; simp
      · simp [hi]
    simp only [ha, ite_false] at e
    rw [hu] at e
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_comm (w a (v' a)), ← mul_assoc, ih, mul_right_comm, e]
    ring

theorem product_of_exchange {A : (ι → E) → ℝ≥0∞} {w : ι → E → ℝ≥0∞} (hs : ∑' v' : ι → E, ∏ i, w i (v' i) = 1)
    (h : ∀ v i G, A v * w i G ≤ A (Function.update v i G) * w i (v i)) (v : ι → E) :
    A v = (∑' v', A v') * ∏ i, w i (v i) := by
  have e : ∀ v', A v * ∏ i, w i (v' i) = A v' * ∏ i, w i (v i) := fun v' => by
    simpa using exchange_set h v v' Finset.univ
  calc A v = A v * ∑' v' : ι → E, ∏ i, w i (v' i) := by rw [hs, mul_one]
    _ = ∑' v', A v' * ∏ i, w i (v i) := by rw [← ENNReal.tsum_mul_left]; exact tsum_congr e
    _ = _ := ENNReal.tsum_mul_right

end CriticalFK.P2119
