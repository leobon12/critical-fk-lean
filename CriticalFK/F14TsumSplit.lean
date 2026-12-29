import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace CriticalFK.F14
open scoped ENNReal

lemma ennreal_tsum_split_congr (f g h : ℕ → ℝ≥0∞) (n : ℕ)
    (hhead : (∑ j ∈ Finset.range n, f j) = ∑ j ∈ Finset.range n, g j)
    (htail : ∀ k, f (k + n) = h k) :
    (∑' j, f j) = (∑ j ∈ Finset.range n, g j) + ∑' k, h k := by
  have hs : Summable (fun k => f (k + n)) := ENNReal.summable
  calc
    _ = (∑ j ∈ Finset.range n, f j) + ∑' k, f (k + n) :=
      hs.sum_add_tsum_nat_add'.symm
    _ = _ := congrArg₂ (· + ·) hhead (tsum_congr htail)

end CriticalFK.F14
