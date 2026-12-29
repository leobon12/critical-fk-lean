import CriticalFK.F10OddApproximation

/-! The symmetrized loop kernel, including its diagonal value. -/
noncomputable section
open Set
open scoped BigOperators
namespace CriticalFK.F10

def loopSlope (f d : ℝ → ℝ) (u v : ℝ) : ℝ :=
  if u = v then -d u else (f u - f v) / (v - u)

def loopKernel (f d : ℝ → ℝ) (u v : ℝ) : ℝ :=
  loopSlope f d u v + (f u + f v) / (u + v)

theorem loopKernel_linear (f g d e : ℝ → ℝ) (c : ℝ) (u v : ℝ) :
    loopKernel (fun x => c * f x + g x) (fun x => c * d x + e x) u v =
      c * loopKernel f d u v + loopKernel g e u v := by
  unfold loopKernel loopSlope
  split_ifs <;> ring

theorem loopKernel_smul (f d : ℝ → ℝ) (c : ℝ) (u v : ℝ) :
    loopKernel (fun x => c * f x) (fun x => c * d x) u v = c * loopKernel f d u v := by
  unfold loopKernel loopSlope
  split_ifs <;> ring

theorem loopKernel_sum {ι : Type*} (s : Finset ι) (f d : ι → ℝ → ℝ) (u v : ℝ) :
    loopKernel (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, d i x) u v =
      ∑ i ∈ s, loopKernel (f i) (d i) u v := by
  unfold loopKernel loopSlope
  split_ifs <;> simp [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_div, Finset.sum_neg_distrib, add_div, sub_div]

theorem loopKernel_stability {f g d e : ℝ → ℝ} {u v ε : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (hd : |d u - e u| ≤ ε)
    (hfu : |f u - g u| ≤ ε * u) (hfv : |f v - g v| ≤ ε * v)
    (hpair : |(f u - g u) - (f v - g v)| ≤ ε * |u - v|) :
    |loopKernel f d u v - loopKernel g e u v| ≤ 2 * ε := by
  have hs : |loopSlope f d u v - loopSlope g e u v| ≤ ε := by
    by_cases huv : u = v
    · simp only [loopSlope, huv, ↓reduceIte, neg_sub_neg]
      rw [abs_sub_comm]
      simpa [huv] using hd
    · rw [loopSlope, loopSlope, if_neg huv, if_neg huv, ← sub_div, abs_div]
      have hne : 0 < |v - u| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm huv))
      apply (div_le_iff₀ hne).mpr
      rw [show (f u - f v) - (g u - g v) = (f u - g u) - (f v - g v) by ring,
        abs_sub_comm v u]
      exact hpair
  have hp : |(f u + f v) / (u + v) - (g u + g v) / (u + v)| ≤ ε := by
    rw [← sub_div, abs_div, abs_of_pos (by linarith : 0 < u + v)]
    apply (div_le_iff₀ (by linarith : 0 < u + v)).mpr
    calc
      _ = |(f u - g u) + (f v - g v)| := by congr 1; ring
      _ ≤ |f u - g u| + |f v - g v| := abs_add_le _ _
      _ ≤ ε * u + ε * v := add_le_add hfu hfv
      _ = _ := by ring
  unfold loopKernel
  calc
    _ = |(loopSlope f d u v - loopSlope g e u v) +
        ((f u + f v) / (u + v) - (g u + g v) / (u + v))| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * ε := by linarith

theorem loopKernel_odd_monomial (n : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    loopKernel (fun x => x ^ (2 * n + 1)) (fun x => (2 * n + 1) * x ^ (2 * n)) u v =
      -2 * u * v * ∑ k ∈ Finset.range n, (u ^ 2) ^ k * (v ^ 2) ^ (n - 1 - k) := by
  by_cases huv : u = v
  · subst v
    simp only [loopKernel, loopSlope, ↓reduceIte, geom_sum₂_self]
    cases n with
    | zero => simp; field_simp; ring
    | succ n =>
      have he : 2 * (n + 1) = 2 * n + 2 := by omega
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one, he, pow_succ, pow_mul]
      field_simp
      ring
  · have hvu : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
    have hplus : u + v ≠ 0 := by positivity
    unfold loopKernel loopSlope
    rw [if_neg huv]
    have hg := geom_sum₂_mul (u ^ 2) (v ^ 2) n
    simp only [pow_succ, pow_mul]
    field_simp
    linear_combination -2 * u * v * hg

end CriticalFK.F10
