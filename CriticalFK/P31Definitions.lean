import MoT.Pf.S27_F1b
import GMCTilings.Skorokhod.Topology
import Mathlib.Probability.Process.Predictable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # P31: signed stable jumps and the index-one endpoint

Time is nonnegative; "two-sided" refers to both signs of jumps, as on
pages 40 and 52. The normalization needed in the paper is `c = 1/2`.
The path carrier has the actual local J1 topology and its Borel sigma algebra.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

abbrev JumpSpace := ℝ≥0 × ℝ
abbrev Path := GMCTilings.CadlagPath 1
abbrev Index := Set.Icc (1 : ℝ) (5 / 4)

def criticalIndex : Index := ⟨1, by norm_num⟩

def eval (w : Path) (t : ℝ≥0) : ℝ := w t 0

/-- `false` is the symmetric family; `true` is the paper's subcritical family. -/
def positiveWeight (skew : Bool) (r : ℝ) : ℝ :=
  if skew then -Real.cos (Real.pi * r) else 1

def levyDensity (c r : ℝ) (skew : Bool) (x : ℝ) : ℝ :=
  c * (if 0 < x then positiveWeight skew r else 1) * |x| ^ (-1 - r)

def levyMeasure (c r : ℝ) (skew : Bool) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (levyDensity c r skew x))

def intensity (c r : ℝ) (skew : Bool) : Measure JumpSpace :=
  MoT.Lev.leb.prod (levyMeasure c r skew)

/-- Positive and negative finite sums are kept separate before subtraction.
They are finite almost surely at every positive cutoff, even at index one,
where their expectations over the unbounded tails are infinite. -/
def cutoffSum (N : Measure JumpSpace) (δ : ℝ) (t : ℝ≥0) : ℝ :=
  (∫⁻ z in Ioc 0 t ×ˢ Ioi δ, ENNReal.ofReal z.2 ∂N).toReal -
    (∫⁻ z in Ioc 0 t ×ˢ Iio (-δ), ENNReal.ofReal (-z.2) ∂N).toReal

/-- Strictly stable centering; at index one symmetric truncation needs none. -/
def cutoffDrift (c r : ℝ) (skew : Bool) (δ : ℝ) : ℝ :=
  if r = 1 then 0 else
    c * (1 - positiveWeight skew r) * δ ^ (1 - r) / (r - 1)

def compensatedSum (c r : ℝ) (skew : Bool) (N : Measure JumpSpace)
    (δ : ℝ) (t : ℝ≥0) : ℝ :=
  cutoffSum N δ t + (t : ℝ) * cutoffDrift c r skew δ

def cutoff (n : ℕ) : ℝ := (1 / 2) ^ n

def smallPart (c r : ℝ) (skew : Bool) (w : Path)
    (N : Measure JumpSpace) (δ : ℝ) (t : ℝ≥0) : ℝ :=
  eval w t - compensatedSum c r skew N δ t

def varianceRate (c r : ℝ) (skew : Bool) (δ : ℝ) : ℝ :=
  c * (1 + positiveWeight skew r) * δ ^ (2 - r) / (2 - r)

def jumpMeasure (w : Path) : Measure JumpSpace :=
  MoT.Lev.markMeasure {t | MoT.Lev.jump (eval w) t ≠ 0}
    (MoT.Lev.jump (eval w))

/-- The inverse-tail transport retains the time of every atom. -/
def transportSize (r : ℝ) (skew : Bool) (x : ℝ) : ℝ :=
  if 0 < x then (positiveWeight skew r * x / r) ^ (1 / r)
    else -((-x / r) ^ (1 / r))

def transportAtoms (r : ℝ) (skew : Bool) (N : Measure JumpSpace) :
    Measure JumpSpace := N.map (fun z => (z.1, transportSize r skew z.2))

def firstLargeJump (w : Path) (δ : ℝ) : WithTop ℝ≥0 :=
  ⨅ t : {t : ℝ≥0 // 0 < t ∧ δ < |MoT.Lev.jump (eval w) t|},
    (t.val : WithTop ℝ≥0)

def positiveCount (N : Measure JumpSpace) (δ : ℝ) (t : ℝ≥0) : ℝ :=
  (N (Ioc 0 t ×ˢ Ioi δ)).toReal

def ExponentialMaximal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c r : ℝ) (skew : Bool) (Y : Ω → Path) (N : Ω → Measure JumpSpace) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ T : ℝ≥0, ∀ u : ℝ, 0 < u →
    let A := {ω | ∃ t ≤ T, u < |smallPart c r skew (Y ω) (N ω) δ t|}
    NullMeasurableSet A P ∧
    P A ≤ ENNReal.ofReal (2 * Real.exp
      (-u ^ 2 / (2 * ((T : ℝ) * varianceRate c r skew δ + δ * u / 3))))

/-- Nonnegative predictable integrands, including dependence on the past. -/
def PredictableCompensation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
    (ν : Measure ℝ) (N : Ω → Measure JumpSpace) : Prop :=
  ∀ F : (ℝ≥0 × Ω) × ℝ → ℝ≥0∞,
    @Measurable _ _ (𝓕.predictable.prod inferInstance) inferInstance F →
    (∫⁻ ω, ∫⁻ z, F ((z.1, ω), z.2) ∂N ω ∂P) =
      ∫⁻ ω, ∫⁻ t, ∫⁻ x, F ((t, ω), x) ∂ν ∂MoT.Lev.leb ∂P

/-- The jump construction's output properties. This is a conclusion, never
an assumed replacement for the construction in the final existence theorem. -/
structure Realization {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (c : ℝ) (r : Index) (skew : Bool)
    (Y : Ω → Path) (N : Ω → Measure JumpSpace)
    (𝓕 : Filtration ℝ≥0 mΩ) : Prop where
  measurable_path : Measurable Y
  measurable_atoms : Measurable N
  poisson : MoT.Lev.IsPoisson N (intensity c r skew) P
  stable : MoT.Lev.IsStable r (fun t ω => eval (Y ω) t) P
  increments : MoT.Lev.IsIncrFilt 𝓕 (fun t ω => eval (Y ω) t) P
  atoms : ∀ᵐ ω ∂P, N ω = jumpMeasure (Y ω)
  compensated : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
    TendstoUniformlyOn (fun n => compensatedSum c r skew (N ω) (cutoff n))
      (eval (Y ω)) atTop (Iic T)
  compensated_in_probability : ∀ T : ℝ≥0, ∀ u : ℝ, 0 < u →
    Tendsto (fun δ : ℝ => P {ω | ∃ t ≤ T,
      u < |eval (Y ω) t - compensatedSum c r skew (N ω) δ t|})
      (𝓝[>] 0) (𝓝 0)
  maximal : ExponentialMaximal P c r skew Y N
  compensation : PredictableCompensation P 𝓕 (levyMeasure c r skew) N
  threshold_stop : ∀ δ : ℝ, 0 < δ →
    IsStoppingTime 𝓕 (fun ω => firstLargeJump (Y ω) δ)
  threshold_finite : ∀ δ : ℝ, 0 < δ →
    ∀ᵐ ω ∂P, ∃ t : ℝ≥0, 0 < t ∧ firstLargeJump (Y ω) δ = t ∧
      δ < |MoT.Lev.jump (eval (Y ω)) t|
  strong_markov : ∀ S : Ω → ℝ≥0,
    ∀ hS : IsStoppingTime 𝓕 (fun ω => (S ω : WithTop ℝ≥0)),
      IdentDistrib (fun ω t => eval (Y ω) (S ω + t) - eval (Y ω) (S ω))
        (fun ω t => eval (Y ω) t) P P ∧
      Indep hS.measurableSpace (MeasurableSpace.comap
        (fun ω (t : ℝ≥0) => eval (Y ω) (S ω + t) - eval (Y ω) (S ω))
        MeasurableSpace.pi) P
  count_clock : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    Tendsto (fun n => (r : ℝ) * cutoff n ^ (r : ℝ) /
      (c * positiveWeight skew r) * positiveCount (N ω) (cutoff n) t)
      atTop (𝓝 (t : ℝ))
  power_sum : ∀ T : ℝ≥0, ∀ δ p : ℝ, 0 < δ → (r : ℝ) < p →
    (∫⁻ ω, ∫⁻ z in Ioc 0 T ×ˢ {x : ℝ | |x| ≤ δ},
      ENNReal.ofReal (|z.2| ^ p) ∂N ω ∂P) =
      ENNReal.ofReal ((T : ℝ) * c * (1 + positiveWeight skew r) *
        δ ^ (p - r) / (p - r))

end CriticalFK.P31
