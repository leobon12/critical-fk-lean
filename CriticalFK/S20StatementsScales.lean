import CriticalFK.S20DefsScales
import CriticalFK.S20DefsEntropy

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace CriticalFK.S20

/-- U10.3.scales, p.180. All tangent units diverge by a fixed power, their
logs remain comparable, bounded shifts have exponential ratios, and fixed
metric costs are negligible. from: D10_2, E9_13, L5_10.
The final clause is the general analytic form for any B satisfying (9.13). -/
def U10_3_scales : Prop :=
  ∀ (c : ScaleParameters) (s : ℕ → LargeParameters), AdmissibleSequence c s →
    (∀ H : ℝ, ∃ ε l u : ℝ, 0 < ε ∧ 0 < l ∧ 0 < u ∧ ∀ᶠ n in atTop,
      ∀ y ∈ Icc (0 : ℝ) (c.exponents.b * (s n).N + H),
        (s n).pStar ^ ε ≤ tangentTime (s n) y ∧
        l * Real.log (s n).pStar ≤ Real.log (tangentTime (s n) y) ∧
        Real.log (tangentTime (s n) y) ≤ u * Real.log (s n).pStar ∧
        l * (s n).p * Real.exp (-y) ≤ tangentPerimeter (s n) y ∧
        tangentPerimeter (s n) y ≤ u * (s n).p * Real.exp (-y)) ∧
    (∀ h H ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ y ∈ Icc (0 : ℝ) (c.exponents.b * (s n).N + H),
        |tangentPerimeter (s n) (y + h) / tangentPerimeter (s n) y - Real.exp (-h)| < ε ∧
        |((Real.pi ^ 2 / 2) * tangentPerimeter (s n) y /
          Real.log (tangentPerimeter (s n) y)) / tangentTime (s n) y - 1| < ε) ∧
    (∀ B : ℝ → ℝ, PowerRatioBound B c.exponents.sigma →
      ∀ K ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ scaleInterval c (s n),
        |K * B (tangentPerimeter (s n) y) / goodBudget c B (s n)| < ε)

/-- E11.1, p.197. Integer logarithmic levels use the same units, including
any fixed finite enlargement of the endpoints. from: U10_3_scales. -/
def E11_1 : Prop :=
  ∀ (c : ScaleParameters) (s : ℕ → LargeParameters), AdmissibleSequence c s →
    (∀ H : ℕ, ∃ ε l u : ℝ, 0 < ε ∧ 0 < l ∧ 0 < u ∧ ∀ᶠ n in atTop,
      ∀ j ≤ (shellScales c (s n)).J + H,
        (s n).pStar ^ ε ≤ (shellScales c (s n)).r j ∧
        l * Real.log (s n).pStar ≤ Real.log ((shellScales c (s n)).r j) ∧
        Real.log ((shellScales c (s n)).r j) ≤ u * Real.log (s n).pStar) ∧
    (∀ (h : ℤ) (H : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
      ∀ j ≤ (shellScales c (s n)).J + H, 0 ≤ (j : ℤ) + h →
        |(shellScales c (s n)).P ((j : ℤ) + h).toNat /
          (shellScales c (s n)).P j - (c.shellRatio : ℝ) ^ (-h)| < ε) ∧
    (∀ (H : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
      ∀ j ≤ (shellScales c (s n)).J + H,
        1 / (shellScales c (s n)).r j < ε ∧
        1 / (shellScales c (s n)).P j < ε)

/-- E11.2, p.197. Random-residue probes allocate disjoint integer intervals.
Their count has only bounded rounding error; a deterministic slow stride can
preserve any fixed finite family of error estimates. from: E11_1.
No assertion is made for an adversarially fixed phase. -/
def E11_2 : Prop :=
  (∀ (m phase omission : ℕ) (lo hi i k : ℤ), 0 < m → phase < m →
    S21.IsProbe m phase lo hi i → S21.IsProbe m phase lo hi k → i ≠ k →
    Disjoint (S21.assignedLevels m omission i) (S21.assignedLevels m omission k)) ∧
  (∀ (m : ℕ) (lo hi : ℤ) (bad : Finset ℤ), 0 < m →
    (∑ phase : Fin m,
      ((Finset.Icc lo hi).filter fun i => i ∈ bad ∧ i % (m : ℤ) = phase.val).card) =
      ((Finset.Icc lo hi) ∩ bad).card) ∧
  (∀ (m phase : ℕ) (lo hi : ℤ), 0 < m → phase < m →
    |((m * ((Finset.Icc lo hi).filter
        (fun i => i % (m : ℤ) = phase)).card : ℕ) : ℝ) -
      ((Finset.Icc lo hi).card : ℝ)| ≤ 2 * m) ∧
  (∀ (c : ScaleParameters) (s : ℕ → LargeParameters) (k : ℕ)
    (error : Fin k → ℕ → ℝ), AdmissibleSequence c s →
    (∀ i, Tendsto (error i) atTop (𝓝 0)) →
    ∃ m : ℕ → ℕ, SlowStride c s m ∧
      ∀ i, Tendsto (fun n => (m n : ℝ) * error i n) atTop (𝓝 0))

end CriticalFK.S20
