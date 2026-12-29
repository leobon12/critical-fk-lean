import CriticalFK.S31Defs

/-! The common constant in B2 is independent of a,v,T,δ,R. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S31

/-- B0: weight normalization, monotonicity and local uniform convergence.
from: elementary exponential calculus. -/
def B0_Weight : Prop :=
  (∀ δ ∈ Icc (0 : ℝ) 1, ∀ R ≥ 0, 0 ≤ weight δ R ∧ weight δ R ≤ 2 * R) ∧
  (∀ δ ∈ Icc (0 : ℝ) 1, ∀ R ≥ 0, ∀ S ≥ R,
    0 ≤ weight δ S - weight δ R ∧ weight δ S - weight δ R ≤ 2 * (S - R)) ∧
  ∀ L > 0, ∀ ε > 0, ∀ᶠ δ in 𝓝[Icc 0 1] (0 : ℝ),
    ∀ R ∈ Icc (0 : ℝ) L, |weight δ R - 2 * R| < ε

/-- B0: all-time events are Borel; weighted integrals are genuine expectations.
from: continuous paths, countable dense times, Gaussian moments. -/
def B0_Measurability : Prop :=
  ∀ δ ∈ Icc (0 : ℝ) 1, ∀ a ≥ 0, ∀ T ≥ a, ∀ R : ℝ,
    MeasurableSet (brownAlive δ a T R) ∧ MeasurableSet (brownGood δ a T R) ∧
    (∀ v ∈ Icc a T, MeasurableSet (brownBad δ a v T R)) ∧
    Integrable (fun w => weight δ (brownRho δ a R w T)) brownLaw ∧
    Measurable (fun R => brownQ δ a T R)

/-- B1: harmonicity for the process killed at zero; also T=a.
from: MoT.S04L1.E1_killed, sFun; zero-drift reflection. -/
def B1_Harmonic : Prop :=
  ∀ δ ∈ Icc (0 : ℝ) 1, ∀ a ≥ 0, ∀ T ≥ a, ∀ R > 0,
    (∫ w in brownAlive δ a T R, weight δ (brownRho δ a R w T) ∂brownLaw) =
      weight δ R

/-- B2a: exact library killed density and a bound uniform in drift.
from: MoT.S04L1.muK_add, MoT.S04L1.E1_killed, completing the square. -/
def B2_KilledDensity : Prop :=
  ∀ δ ∈ Icc (0 : ℝ) 1, ∀ t > 0, ∀ R > 0,
    ((brownLaw.restrict (brownAlive δ 0 t R)).map
      (fun w => brownRho δ 0 R w t)) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun y => ENNReal.ofReal (MoT.S04L1.pKill 1 δ t R y)) ∧
    ∀ y > 0, 0 ≤ MoT.S04L1.pKill 1 δ t R y ∧
      MoT.S04L1.pKill 1 δ t R y ≤ 2 * R * y / (t * Real.sqrt (2 * Real.pi * t))

/-- B2: weighted late low-barrier visits, including drift zero.
from: B1, B2_KilledDensity, strong Markov, sum n^(-9/8). -/
def B2_LateVisits : Prop :=
  ∃ C > 0, ∀ a ≥ 0, ∀ v ≥ 2 * a + 2, ∀ T ≥ v,
    ∀ δ ∈ Icc (0 : ℝ) 1, ∀ R > 0,
      (∫ w in brownBad δ a v T R, weight δ (brownRho δ a R w T) ∂brownLaw) ≤
        C * (1 + R) * v ^ (-1 / 8 : ℝ)

/-- B3a: finite-horizon continuity and the uniform tail estimate.
from: B0, B1, B2_LateVisits, finite-time Cameron–Martin. -/
def B3_UniformTail : Prop :=
  (∀ a ≥ 1, ∀ T ≥ a, ∀ δ ∈ Icc (0 : ℝ) 1, ∀ R ≥ 0,
    0 ≤ brownQ δ a T R ∧ brownQ δ a T R ≤ 2 * R) ∧
  (∀ a ≥ 1, ∀ v > a, ∀ R ≥ 0,
    Tendsto (fun δ => brownQ δ a v R) (𝓝[Icc 0 1] (0 : ℝ)) (𝓝 (brownQ 0 a v R))) ∧
  ∃ C > 0, ∀ a ≥ 1, ∀ v ≥ 2 * a + 2, ∀ T ≥ v,
    ∀ δ ∈ Icc (0 : ℝ) 1, ∀ R ≥ 0,
      |brownQ δ a T R - brownQ δ a v R| ≤ C * (1 + R) * v ^ (-1 / 8 : ℝ)

/-- B3: independent limits δ→0+ (including δ=0) and T→∞, not an iterated limit.
from: B3_UniformTail. -/
def B3_JointLimit : Prop :=
  ∀ a ≥ 1, Measurable (brownQInf a) ∧ ∀ R : ℝ,
    0 ≤ brownQInf a R ∧ brownQInf a R ≤ 2 * max 0 R ∧
    Tendsto (fun p : ℝ × ℝ => brownQ p.1 a p.2 R) criticalFilter (𝓝 (brownQInf a R))

/-- B4a: reflection survival constant; uniform drift bound needed in E.
from: B2_KilledDensity, Gaussian tail integral. -/
def B4_Survival : Prop :=
  (∀ T ≥ 0, ∀ R > 0,
    Real.sqrt T * (brownLaw (brownAlive 0 0 T R)).toReal ≤ Real.sqrt (2 / Real.pi) * R) ∧
  ∃ C > 0, ∀ δ ∈ Icc (0 : ℝ) 1, ∀ T > 0, ∀ R > 0,
    (brownLaw (brownAlive δ 0 T R)).toReal ≤ C * R * (δ + 1 / Real.sqrt T)

/-- B4b: quantitative SH loss on late barrier violations.
from: B2_KilledDensity, Markov at the first low visit and reflection survival. -/
def B4_LateVisits : Prop :=
  ∃ C > 0, ∀ a ≥ 0, ∀ v ≥ 2 * a + 2, ∀ T ≥ v, ∀ R > 0,
    Real.sqrt T * (brownLaw (brownBad 0 a v T R)).toReal ≤
      C * (1 + R) * (v ^ (-1 / 8 : ℝ) + T ^ (-1 / 8 : ℝ))

/-- B4: the same q, with the necessary factor 1/2 from w_0=2R.
from: B3_JointLimit, B4_Survival, B4_LateVisits. -/
def B4_SHLimit : Prop :=
  ∀ a ≥ 1, ∀ R : ℝ,
    Tendsto (fun T => Real.sqrt T * (brownLaw (brownGood 0 a T R)).toReal) atTop
      (𝓝 (Real.sqrt (2 / Real.pi) * brownQInf a R / 2))

/-- B5: fixed strictly positive drift, not uniform down to δ=0.
from: killed drift change to -δ and eventual hitting. -/
def B5_ExponentialRemainder : Prop :=
  ∀ δ > 0, ∀ R > 0,
    Tendsto (fun T => ∫ w in brownAlive δ 0 T R,
      Real.exp (-2 * δ * brownRho δ 0 R w T) ∂brownLaw) atTop (𝓝 0)

/-- B6: positivity above the initial barrier; equality at the barrier is excluded.
from: B1, B2_LateVisits, a finite positive-probability path tube. -/
def B6_Positive : Prop :=
  ∀ a ≥ 1, ∀ R ≥ barrier a + 1, 0 < brownQInf a R

end CriticalFK.S31
