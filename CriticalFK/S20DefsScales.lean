import CriticalFK.S19DefsBadTimes
import CriticalFK.S21DefsAddress
import CriticalFK.S18Defs

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace CriticalFK.S20

/-- The shorter range is chosen once, before any large parameter. -/
structure ScaleParameters where
  exponents : S19.Exponents
  aPlus : ℝ
  bMinus : ℝ
  xi : ℝ
  bandConstant : ℝ
  failureExponent : ℝ
  moment : ℕ
  shellRatio : ℕ

def ScaleParameters.Valid (c : ScaleParameters) : Prop :=
  c.exponents.Admissible c.xi ∧ c.exponents.a < c.aPlus ∧
  c.aPlus < c.bMinus ∧ c.bMinus < c.exponents.b ∧
  0 < c.bandConstant ∧ 0 < c.failureExponent ∧ 0 < c.moment ∧ 2 ≤ c.shellRatio

structure LargeParameters where
  pStar : ℝ
  p : ℕ
  k : ℕ
  N : ℕ

def LargeParameters.T (s : LargeParameters) : ℝ := F14.segmentBudget s.p
def tangentTime (s : LargeParameters) (y : ℝ) : ℝ := s.T * Real.exp (-y)
def tangentPerimeter (s : LargeParameters) (y : ℝ) : ℝ :=
  (2 / Real.pi ^ 2) * tangentTime s y * Real.log (tangentTime s y)
def scaleInterval (c : ScaleParameters) (s : LargeParameters) : Set ℝ :=
  Icc (c.aPlus * s.N) (c.bMinus * s.N)
def logLevels (c : ScaleParameters) (s : LargeParameters) : Finset ℤ :=
  Finset.Icc ⌈c.aPlus * s.N / Real.log c.shellRatio⌉
    ⌊c.bMinus * s.N / Real.log c.shellRatio⌋
def shellScales (c : ScaleParameters) (s : LargeParameters) : S21.Scales :=
  ⟨s.T, c.shellRatio, s.N, c.exponents.b⟩

def AdmissibleSequence (c : ScaleParameters) (s : ℕ → LargeParameters) : Prop :=
  c.Valid ∧ Tendsto (fun n => (s n).pStar) atTop atTop ∧
  Tendsto (fun n => (s n).p) atTop atTop ∧
  Tendsto (fun n => (s n).N) atTop atTop ∧
  ∀ᶠ n in atTop, S19.TestedRange c.exponents c.bandConstant
    (s n).pStar (s n).p (s n).k (s n).N

def goodBudget (c : ScaleParameters) (B : ℝ → ℝ) (s : LargeParameters) : ℝ :=
  B s.pStar * Real.exp (-c.exponents.s * (s.k + s.N))

/-- Explicit general analytic input when the owner's actual winding law is
not yet instantiated. This is the power-ratio property of (9.13), not a
field of a scale definition or an assumed S20 conclusion. -/
def PowerRatioBound (B : ℝ → ℝ) (σ : ℝ) : Prop :=
  (∀ x, 1 ≤ x → 0 < B x) ∧
  ∃ C x₀ : ℝ, 0 < C ∧ 1 ≤ x₀ ∧ ∀ x y, x₀ ≤ x → x ≤ y →
    B x / B y ≤ C * (x / y) ^ σ

def SlowStride (c : ScaleParameters) (s : ℕ → LargeParameters) (m : ℕ → ℕ) : Prop :=
  (∀ n, 0 < m n) ∧ Tendsto m atTop atTop ∧
    Tendsto (fun n => Real.log c.shellRatio * m n / (s n).N) atTop (𝓝 0)

def probes (c : ScaleParameters) (s : LargeParameters) (m phase : ℕ) : Finset ℤ :=
  (logLevels c s).filter fun i => i % (m : ℤ) = phase

example (s : LargeParameters) : tangentTime s 0 = s.T := by simp [tangentTime]
example (c : ScaleParameters) (s : LargeParameters) : (shellScales c s).r 0 = s.T := by
  simp [shellScales, S21.Scales.r]
example (c : ScaleParameters) (s : LargeParameters) (i : ℤ)
    (h : i ∈ probes c s 1 0) : i ∈ logLevels c s := (Finset.mem_filter.mp h).1

end CriticalFK.S20
