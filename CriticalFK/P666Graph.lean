import CriticalFK.P666Weighted
import CriticalFK.P666Singletons

noncomputable section
open scoped BigOperators Classical
open Real
namespace CriticalFK.P666
open S21

/-- An explicit coefficient for all the finite errors; its dependencies are fixed
before the graph and the stride. -/
def coverageError (g c d b h : ℝ) : ℝ :=
  1 + g + d * c + d * (6 + h) * g + d + d * (3 + h) * b

lemma coverageError_bounds {g c d b h : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    0 < coverageError g c d b h ∧
    g + d * c + d * (6 + h) * g ≤ coverageError g c d b h ∧
    d ≤ coverageError g c d b h ∧
    d * (3 + h) * b ≤ coverageError g c d b h ∧
    d * g ≤ coverageError g c d b h := by
  have h1 : 0 ≤ d * c := by positivity
  have h2 : 0 ≤ d * (6 + h) * g := by positivity
  have h3 : 0 ≤ d * (3 + h) * b := by positivity
  have h4 : d * g ≤ d * (6 + h) * g := by nlinarith [mul_nonneg (mul_nonneg hd hh) hg]
  dsimp [coverageError]
  constructor
  · positivity
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

lemma absorb_coverage_error {g c d b h x y z : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    g + d * c + d * (6 + h) * g + d * x + d * (3 + h) * b * y + d * z ≤
      coverageError g c d b h * (x + y + z + 1) ∧
    d * x + d * g ≤ coverageError g c d b h * (x + y + z + 1) := by
  obtain ⟨hC, hA, hdC, hBC, hdg⟩ := coverageError_bounds hg hc hd hb hh
  have hx' := mul_le_mul_of_nonneg_right hdC hx
  have hy' := mul_le_mul_of_nonneg_right hBC hy
  have hz' := mul_le_mul_of_nonneg_right hdC hz
  have hCy : 0 ≤ coverageError g c d b h * y := mul_nonneg hC.le hy
  have hCz : 0 ≤ coverageError g c d b h * z := mul_nonneg hC.le hz
  constructor <;> nlinarith

/-- E11.9 directly from full-leaf blocks, graph components and probe assignments.
The absolute leading coefficient is one. -/
theorem E11_9_of : CriticalFK.S21.E11_9 := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro d R h C₀ aPlus bMinus b hd hR hC₀ ha hab hb
  have hg : 0 < log (R : ℝ) := log_pos (by exact_mod_cast hR)
  have hc : 0 ≤ log (C₀ + 1) := log_nonneg (by linarith)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hb0 : 0 ≤ b := by linarith
  let C := coverageError (log R) (log (C₀ + 1)) d b h
  refine ⟨C, (coverageError_bounds hg.le hc hd0 hb0 (Nat.cast_nonneg _)).1, ?_⟩
  intro n m K φ D s failed hD hdb hsR hsb hN hT hK hφ hbase
  have hsR' : 2 ≤ s.R := by omega
  have hsg : s.g = log R := by simp only [Scales.g, hsR]
  have hsN : 0 ≤ s.N := by linarith
  have hsb' : 1 < s.b := by rw [hsb]; linarith
  let u : ℕ → ℝ := fun j => D.u (s.r j) j
  have hu : ∀ j ≤ s.J, u j ≤ d := by
    intro j hj
    dsimp only [u]
    exact_mod_cast (singleton_bound D hD hsR' hT hj).trans hdb
  have hcoarse : ∀ j ≤ s.J, s.g * j ≤ s.N - log (C₀ + 1) → u j ≤ 1 := by
    intro j _ hj
    dsimp only [u]
    exact_mod_cast coarse_singleton_bound D hD hsR' hT hC₀ hbase hj
  have hun := weighted_uncovered s ha hab (by simpa [hsb] using hb) hc hd0 hN hsR'
    K h φ hK hφ failed u hu hcoarse
  have hcov := weighted_covered s (bm := bMinus) ha hsb' hd0 hN hsR' K h φ failed u hu
  have herr := absorb_coverage_error hg.le hc hd0 hb0 (Nat.cast_nonneg h)
    (x := s.g * K) (y := s.N / K) (z := failed.card * (s.g * K))
    (by rw [hsg]; positivity) (by positivity) (by rw [hsg]; positivity)
  have hun' : s.g * (∑ j ∈ Finset.range (s.J + 1),
      if coveredAt s aPlus bMinus K h φ failed j = true then 0 else u j) ≤
      s.N + d * ((aPlus - 1) + (b - bMinus)) * s.N +
        C * (s.g * K + s.N / K + failed.card * (s.g * K) + 1) := by
    rw [hsb, hsg] at hun
    dsimp only [C]
    rw [hsg]
    rw [mul_div_assoc b s.N (K : ℝ)] at hun
    rw [hsg] at herr
    nlinarith [herr.1]
  have hcov' : s.g * (∑ j ∈ Finset.range (s.J + 1),
      if coveredAt s aPlus bMinus K h φ failed j = true then u j else 0) ≤
      d * (b - 1) * s.N +
        C * (s.g * K + s.N / K + failed.card * (s.g * K) + 1) := by
    rw [hsb] at hcov
    change _ ≤ _ + coverageError (log R) (log (C₀ + 1)) d b h * _
    nlinarith [herr.2]
  dsimp only
  constructor
  · convert hun' using 1
    · congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [coverage_all_or_none D hD]
      split_ifs <;> simp [u]
    · ring
  · convert hcov' using 1
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [coverage_all_or_none D hD]
    split_ifs <;> simp [u]

#print axioms E11_9_of
end CriticalFK.P666
