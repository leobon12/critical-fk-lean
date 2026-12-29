import CriticalFK.S06DefsChains
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.S06

def walkValue {Ω : Type} (G : ℕ → Ω → ℝ) (w : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  w + ∑ i ∈ Finset.range n, G i ω
/-- Count visits BEFORE discrete killing, including time zero; never elapsed lifetime. -/
def killedVisits {Ω : Type} (G : ℕ → Ω → ℝ) (w B J : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑' n : ℕ, if (∀ i ≤ n, 0 ≤ walkValue G w i ω) ∧
    walkValue G w n ω ≤ B * (J + 1) then 1 else 0

/-- Compatible access to a coarse circuit, uniform over every finite list of flat points. -/
def SlabAccess (γ θ : ℝ) (D : ℂ → ℂ → ℝ≥0∞) (m : Measure ℝ) (A : ℝ≥0∞) : Prop :=
  ∀ n : ℕ, ∀ x : Fin n → ℝ, (∀ i, x i ∈ CriticalFK.S04.testInterval) → ∀ ε > 0,
    ∃ v : ℂ, dist v (hub 0) ∈ Icc (1/4 : ℝ) (1/2) ∧
      ∃ p : Fin n → InteriorPath coarseBox, ∀ i,
        (p i).1 0 = v ∧ dist ((p i).1 1) (x i : ℂ) < ε ∧
        length D (p i).1 0 1 ≤ A * m (Ici (x i)) ^ alpha γ θ + ENNReal.ofReal ε

def diskSlabRatio (γ θ s : ℝ) (ω : CriticalFK.S04.StripNoise) (k : ℤ) : ℝ≥0∞ :=
  let h := CriticalFK.S04.diskField γ s ω
  let D := weightedDistance (points quantumStrip) (localProxy quantumStrip h) (upperWeight γ)
  ∑ upper : Bool, ∑ right : Bool,
    slabMajorant γ θ (fun x y => D (orient k upper right x) (orient k upper right y))
      (((CriticalFK.S04.stripLength γ h).restrict
        {z | z.im = if upper then Real.pi else 0}).map
          (fun z => if right then z.re - k else k - z.re))

example {Ω : Type} (G : ℕ → Ω → ℝ) (w : ℝ) (ω : Ω) : walkValue G w 0 ω = w := by
  simp [walkValue]
example {Ω : Type} (G : ℕ → Ω → ℝ) (w B J : ℝ) (hw : w < 0) (ω : Ω) :
    killedVisits G w B J ω = 0 := by
  have h : ∀ n : ℕ, ¬ (∀ i ≤ n, 0 ≤ walkValue G w i ω) := by
    intro n hn
    have := hn 0 (Nat.zero_le n)
    simp only [walkValue, Finset.range_zero, Finset.sum_empty, add_zero] at this
    exact (not_le_of_gt hw) this
  simp [killedVisits, h]
end CriticalFK.S06
