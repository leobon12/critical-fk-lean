import CriticalFK.S31Defs

/-! Dimension-independent kernels: the critical exponent `a`, base measure `ν`
and observed process `B` are explicit parameters. S32 specializes to real
centers, a=√2 and one-dimensional Lebesgue measure. The same definitions with
complex centers, a=2 and planar volume have the S31 shapes. No probabilistic
property is a field of a structure. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S32.Kernel
variable {Ω X : Type*} [MeasurableSpace X]
variable (B : Ω → X → ℝ → ℝ) (a : ℝ)

def deficit (b : ℝ) (h : Ω) (x : X) (s : ℝ) : ℝ := b + a * s - B h x s
def exponential (α T : ℝ) (h : Ω) (x : X) : ℝ :=
  Real.exp (α * B h x T - α ^ 2 * T / 2)
def goodEvent (b n T : ℝ) (h : Ω) (x : X) : Prop :=
  ∀ s ∈ Icc n T, S31.barrier s ≤ deficit B a b h x s
def aliveEvent (b t₀ T : ℝ) (h : Ω) (x : X) : Prop :=
  ∀ s ∈ Icc t₀ T, 0 < deficit B a b h x s
def ceiling (K : Set X) (t₀ b : ℝ) : Set Ω :=
  {h | ∀ x ∈ K, ∀ s ∈ Ici t₀, B h x s < a * s + b}
def goodDensity (b n δ T : ℝ) (h : Ω) (x : X) : ℝ :=
  if goodEvent B a b n T h x then
    exponential B (a - δ) T h x * S31.weight δ (deficit B a b h x T) else 0
def goodSHDensity (b n T : ℝ) (h : Ω) (x : X) : ℝ :=
  if goodEvent B a b n T h x then Real.sqrt T * exponential B a T h x else 0
def density (b n : ℝ) (k : Option ℝ) (T : ℝ) (h : Ω) (x : X) : ℝ :=
  match k with
  | none => goodSHDensity B a b n T h x
  | some δ => goodDensity B a b n δ T h x
def badDensity (b t₀ n δ T : ℝ) (h : Ω) (x : X) : ℝ :=
  if aliveEvent B a b t₀ T h x ∧ ¬goodEvent B a b n T h x then
    exponential B (a - δ) T h x * S31.weight δ (deficit B a b h x T) else 0
def badSHDensity (b t₀ n T : ℝ) (h : Ω) (x : X) : ℝ :=
  if aliveEvent B a b t₀ T h x ∧ ¬goodEvent B a b n T h x then
    Real.sqrt T * exponential B a T h x else 0
def truncatedDensity (b t₀ δ T : ℝ) (h : Ω) (x : X) : ℝ :=
  if aliveEvent B a b t₀ T h x then
    exponential B (a - δ) T h x * S31.weight δ (deficit B a b h x T) else 0

def mass (ν : Measure X) (f : X → ℝ) (N : Ω → X → ℝ) (h : Ω) : ℝ :=
  ∫ x, f x * N h x ∂ν

def yMass (ν : Measure X) (b δ T : ℝ) (f : X → ℝ) (h : Ω) : ℝ :=
  mass ν f (fun h x => exponential B (a - δ) T h x *
    S31.weight δ (max 0 (deficit B a b h x T))) h
def addMass (ν : Measure X) (δ T : ℝ) (f : X → ℝ) (h : Ω) : ℝ :=
  mass ν f (exponential B (a - δ) T) h
def derivMass (ν : Measure X) (T : ℝ) (f : X → ℝ) (h : Ω) : ℝ :=
  mass ν f (fun h x => (a * T - B h x T) * exponential B a T h x) h

def phi (b n δ T β : ℝ) : ℝ :=
  Real.exp ((a - δ) * β - (a - δ) ^ 2 * n / 2) *
    S31.brownQ δ n T (b + a * n - β)
def phiSH (b n T β : ℝ) : ℝ :=
  Real.exp (a * β - a ^ 2 * n / 2) * Real.sqrt T *
    (S31.brownLaw (S31.brownGood 0 n T (b + a * n - β))).toReal
def phiInf (b n β : ℝ) : ℝ :=
  Real.exp (a * β - a ^ 2 * n / 2) * S31.brownQInf n (b + a * n - β)

def pairVolume (ν : Measure X) (K : Set X) : Measure (X × X) :=
  (ν.restrict K).prod (ν.restrict K)

end CriticalFK.S32.Kernel
