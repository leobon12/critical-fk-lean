import CriticalFK.L02Proxy
import LQGMetric.Statement.Thm12
import LQGMetric.Field.StandardBorelDistOn
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The fixed, strictly subcritical proxy; no disk law or critical metric is defined here.
All selections are total. Their specifications are separate S06 propositions. -/
noncomputable section
open MeasureTheory Set Filter Topology LQGMetric
open scoped ENNReal Classical
namespace CriticalFK.S06

/-- The fixed parameter of the auxiliary metric, p.47. The paper takes sqrt(8/3), whose metric
exponent sqrt(8/3)/4 needs the theorem that the dimension is 4 there. Only 0 < gamma0 < 2,
0 < xi0 and xi0 * Q0 < 1 are used (pp.47-51), so any parameter with these properties is taken;
one exists by a proved theorem (`L02.exists_proxy_parameter`), see `gamma0_spec`. -/
def gamma0 : ℝ := Classical.choose CriticalFK.L02.exists_proxy_parameter
/-- The metric exponent gamma0 / d(gamma0) of the auxiliary metric. -/
def xi0 : ℝ := LQGMetric.xiGamma gamma0
def Q0 : ℝ := LQGMetric.Q gamma0

/-- Everything which is used about the parameter. -/
theorem gamma0_spec : 0 < gamma0 ∧ gamma0 < 2 ∧ 0 < xi0 ∧ xi0 * Q0 < 1 :=
  Classical.choose_spec CriticalFK.L02.exists_proxy_parameter

def beta (γ : ℝ) : ℝ := 2 * xi0 / γ
def alpha (γ θ : ℝ) : ℝ := θ * beta γ
def deficit (θ : ℝ) : ℝ := (1 - θ) * xi0
def chargeWeight (γ : ℝ) : ℝ := xi0 * (Q0 - LQGMetric.Q γ)

/-- The LFPP median normalization fixes the otherwise free deterministic metric scalar. -/
def NormalizedProxy (D : DistC → ContMetric) : Prop :=
  IsStrongLQGMetric gamma0 D ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistC), IsGFFPlusBddCont h P →
    TendstoInProbLU P
      (fun ε ω => (aEps (xiGamma gamma0) ε)⁻¹ • lfppDist (xiGamma gamma0) ε (h ω))
      (𝓝[>] 0) (fun ω => (D (h ω)).1)

/-- Euclidean fallback, used only outside the proved existence branch. -/
def euclidean : ContMetric :=
  ⟨⟨fun p => dist p.1 p.2, continuous_fst.dist continuous_snd⟩,
    { self_eq_zero := dist_self
      eq_of_eq_zero := fun _ _ h => dist_eq_zero.mp h
      symm := dist_comm
      triangle := dist_triangle
      euclidean_of_small := fun x ε hε => ⟨ε, hε, fun y h => by
        change dist x y < ε at h
        simpa only [dist_eq_norm] using h⟩ }⟩

/-- The library's metric at gamma0, with its LFPP normalization. -/
def proxy : DistC → ContMetric :=
  if h : ∃ D, NormalizedProxy D then h.choose else fun _ => euclidean

/-- Fixed-domain rule on restrictions of whole-plane fields. It is one clause of the
specification `LocalVersion` (S06DefsLocal) of the local versions `localProxy`. -/
def LocalProxyRule (U : TopologicalSpace.Opens ℂ)
    (F : DistOn U → ℂ → ℂ → ℝ≥0∞) : Prop :=
  Measurable F ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistC), IsGFFPlusCont h P →
    ∀ᵐ ω ∂P, ∀ z ∈ U, ∀ w ∈ U,
      F (restrictTo U (h ω)) z w = (proxy (h ω)).internal U z w

/-- Only the part of a path in [0,1] is used. -/
abbrev InteriorPath (U : Set ℂ) :=
  {p : C(ℝ, ℂ) // ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ U}

/-- Length from finite monotone partitions. This works for extended internal distances. -/
def length (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : ℕ → ℝ) (_ : Monotone t) (_ : t 0 = a) (_ : t n = b),
    ∑ i ∈ Finset.range n, D (p (t i)) (p (t (i + 1)))

/-- Lower Darboux definition of the weighted variation, valid also for infinite lengths.
For positive continuous weights on a compact path this is integration against length. -/
def weightedLength (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞)
    (p : ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : ℕ → ℝ) (_ : Monotone t) (_ : t 0 = 0) (_ : t n = 1),
    ∑ i ∈ Finset.range n,
      (⨅ u ∈ Icc (t i) (t (i + 1)), w (p u)) * length D p (t i) (t (i + 1))

/-- Macroscopic-path infimum; no measurability is asserted by this definition. -/
def lowerCost (U : Set ℂ) (D : ℂ → ℂ → ℝ≥0∞) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (p : InteriorPath U) (_ : ENNReal.ofReal ε ≤ Metric.ediam (p.1 '' Icc 0 1)),
    length D p.1 0 1

/-- The exact Cauchy majorant on the strip, including its universal constant. -/
def stripRadius (z : ℂ) : ℝ := min 1 (min z.im (Real.pi - z.im))
def upperWeight (γ : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (xi0 * (Q0 - 2)) * stripRadius z ^ (-chargeWeight γ))

lemma beta_two : beta 2 = xi0 := by unfold beta; ring
lemma alpha_two (θ : ℝ) : alpha 2 θ = θ * xi0 := by rw [alpha, beta_two]
lemma euclidean_self (z : ℂ) : euclidean.1 (z, z) = 0 := dist_self z
lemma proxy_eq_selected (h : ∃ D, NormalizedProxy D) : proxy = h.choose := by
  simp only [proxy, dif_pos h]
lemma length_zero (p : ℝ → ℂ) (a b : ℝ) : length (fun _ _ => 0) p a b = 0 := by
  simp [length]
lemma weightedLength_zero (w : ℂ → ℝ≥0∞) (p : ℝ → ℂ) :
    weightedLength (fun _ _ => 0) w p = 0 := by simp [weightedLength, length_zero]
lemma lowerCost_empty (D : ℂ → ℂ → ℝ≥0∞) (ε : ℝ) : lowerCost ∅ D ε = ⊤ := by
  apply le_antisymm le_top
  apply le_iInf
  intro p
  exact False.elim (p.2 0 (by simp))
end CriticalFK.S06
