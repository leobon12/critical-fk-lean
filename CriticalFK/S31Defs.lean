import CriticalFK.S01DefsEstimates
import MoT.S04L1J

/-! Objects for the audited circle-average proof. No convergence is built into an object. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S31

/-- The library Wiener measure used by its reflection and killed-kernel theorems. -/
abbrev brownLaw : Measure MoT.HalfPath := MoT.Lev.wiener

def barrier (s : ℝ) : ℝ := s ^ (1 / 8 : ℝ)
def weight (δ R : ℝ) : ℝ :=
  if δ = 0 then 2 * R else (1 - Real.exp (-2 * δ * R)) / δ

def brownRho (δ a R : ℝ) (w : MoT.HalfPath) (s : ℝ) : ℝ :=
  R + δ * (s - a) - w (s - a).toNNReal

def brownAlive (δ a T R : ℝ) : Set MoT.HalfPath :=
  {w | ∀ s ∈ Icc a T, 0 < brownRho δ a R w s}
def brownGood (δ a T R : ℝ) : Set MoT.HalfPath :=
  {w | ∀ s ∈ Icc a T, barrier s ≤ brownRho δ a R w s}
def brownBad (δ a v T R : ℝ) : Set MoT.HalfPath :=
  brownAlive δ a T R ∩ {w | ∃ s ∈ Icc v T, brownRho δ a R w s < barrier s}
def brownQ (δ a T R : ℝ) : ℝ :=
  ∫ w in brownGood δ a T R, weight δ (brownRho δ a R w T) ∂brownLaw
/-- The monotone zero-drift candidate; its identification with the joint limit is B3. -/
def brownQInf (a R : ℝ) : ℝ :=
  sInf (Set.range (fun n : ℕ => brownQ 0 a (a + n) R))
def criticalFilter : Filter (ℝ × ℝ) := (𝓝[Icc 0 1] (0 : ℝ)) ×ˢ atTop

def circle {U : Window} (h : Fld U) (x : ℂ) (s : ℝ) : ℝ :=
  quantumCircle h x (Real.exp (-s))
def diskRegular (z : ℂ) (r : ℝ) (x y : ℂ) : ℝ :=
  Real.log (‖(r : ℂ) ^ 2 - (x - z) * star (y - z)‖ / r)
def diskGreen (z : ℂ) (r : ℝ) (x y : ℂ) : ℝ :=
  -Real.log ‖x - y‖ + diskRegular z r x y
/-- Strictly interior circles, with a margin, and positive log times. -/
def Admissible (z : ℂ) (r : ℝ) (K : Set ℂ) (t₀ : ℝ) : Prop :=
  0 < r ∧ IsCompact K ∧ K ⊆ Metric.ball z r ∧ 1 ≤ t₀ ∧
    ∀ x ∈ K, Metric.closedBall x (2 * Real.exp (-t₀)) ⊆ Metric.ball z r

def NonnegTest (K : Set ℂ) (f : C(ℂ, ℝ)) : Prop :=
  tsupport f ⊆ K ∧ ∀ x, 0 ≤ f x

def circlePath {U : Window} (x : ℂ) (u : ℝ) (h : Fld U) : MoT.HalfPath :=
  MoT.Lev.toC (fun t : ℝ≥0 => circle h x (u + t) - circle h x u)
def deficit {U : Window} (b : ℝ) (h : Fld U) (x : ℂ) (s : ℝ) : ℝ :=
  b + 2 * s - circle h x s
def exponential {U : Window} (γ T : ℝ) (h : Fld U) (x : ℂ) : ℝ :=
  Real.exp (γ * circle h x T - γ ^ 2 * T / 2)
def goodEvent {U : Window} (b n T : ℝ) (h : Fld U) (x : ℂ) : Prop :=
  ∀ s ∈ Icc n T, barrier s ≤ deficit b h x s
def aliveEvent {U : Window} (b t₀ T : ℝ) (h : Fld U) (x : ℂ) : Prop :=
  ∀ s ∈ Icc t₀ T, 0 < deficit b h x s
/-- Strict ceiling: the exact decomposition with strict survival holds on this event. -/
def ceiling {U : Window} (K : Set ℂ) (t₀ b : ℝ) : Set (Fld U) :=
  {h | ∀ x ∈ K, ∀ s ∈ Ici t₀, circle h x s < 2 * s + b}
def goodDensity {U : Window} (b n δ T : ℝ) (h : Fld U) (x : ℂ) : ℝ :=
  if goodEvent b n T h x then
    exponential (2 - δ) T h x * weight δ (deficit b h x T) else 0
def goodSHDensity {U : Window} (b n T : ℝ) (h : Fld U) (x : ℂ) : ℝ :=
  if goodEvent b n T h x then Real.sqrt T * exponential 2 T h x else 0
/-- `none` is the SH density; `some δ` is the weighted density, including δ=0. -/
def density {U : Window} (b n : ℝ) (k : Option ℝ) (T : ℝ)
    (h : Fld U) (x : ℂ) : ℝ :=
  match k with
  | none => goodSHDensity b n T h x
  | some δ => goodDensity b n δ T h x

def KindOK (k : Option ℝ) : Prop := ∀ δ, k = some δ → δ ∈ Icc (0 : ℝ) 1

def badDensity {U : Window} (b t₀ n δ T : ℝ) (h : Fld U) (x : ℂ) : ℝ :=
  if aliveEvent b t₀ T h x ∧ ¬goodEvent b n T h x then
    exponential (2 - δ) T h x * weight δ (deficit b h x T) else 0
def badSHDensity {U : Window} (b t₀ n T : ℝ) (h : Fld U) (x : ℂ) : ℝ :=
  if aliveEvent b t₀ T h x ∧ ¬goodEvent b n T h x then
    Real.sqrt T * exponential 2 T h x else 0
def truncatedDensity {U : Window} (b t₀ δ T : ℝ) (h : Fld U) (x : ℂ) : ℝ :=
  if aliveEvent b t₀ T h x then
    exponential (2 - δ) T h x * weight δ (deficit b h x T) else 0

def mass {U : Window} (f : ℂ → ℝ) (N : Fld U → ℂ → ℝ) (h : Fld U) : ℝ :=
  ∫ x, f x * N h x

def yMass {U : Window} (b δ T : ℝ) (f : ℂ → ℝ) (h : Fld U) : ℝ :=
  mass f (fun h x => exponential (2 - δ) T h x *
    weight δ (max 0 (deficit b h x T))) h

def addMass {U : Window} (δ T : ℝ) (f : ℂ → ℝ) (h : Fld U) : ℝ :=
  mass f (exponential (2 - δ) T) h
def derivMass {U : Window} (T : ℝ) (f : ℂ → ℝ) (h : Fld U) : ℝ :=
  mass f (fun h x => (2 * T - circle h x T) * exponential 2 T h x) h

def phi (b n δ T β : ℝ) : ℝ :=
  Real.exp ((2 - δ) * β - (2 - δ) ^ 2 * n / 2) *
    brownQ δ n T (b + 2 * n - β)
def phiSH (b n T β : ℝ) : ℝ :=
  Real.exp (2 * β - 2 * n) * Real.sqrt T *
    (brownLaw (brownGood 0 n T (b + 2 * n - β))).toReal
def phiInf (b n β : ℝ) : ℝ :=
  Real.exp (2 * β - 2 * n) * brownQInf n (b + 2 * n - β)
def pairLimit (z : ℂ) (r b n : ℝ) (x y : ℂ) : ℝ :=
  ∫ h, phiInf b n (circle h x n) * phiInf b n (circle h y n) ∂S01.diskLaw z r

def separationTime (x y : ℂ) : ℝ := Real.log (1 / ‖x - y‖) + 1
/-- An envelope allowing all polynomial losses in the short-time SH cases. -/
def nearEnvelope (C c : ℝ) (p : ℕ) (x y : ℂ) : ℝ :=
  if x = y then 0 else
    C * (1 + max 0 (separationTime x y)) ^ p *
      Real.exp (2 * separationTime x y - c * barrier (separationTime x y))

def pairVolume (K : Set ℂ) : Measure (ℂ × ℂ) :=
  (volume.restrict K).prod (volume.restrict K)

/-- Joint scalar convergence to a genuine random, locally finite positive measure. -/
def DiskCandidate (z : ℂ) (r : ℝ)
    (M : Fld (S01.diskWindow z r) → Measure ℂ) : Prop :=
  Measurable M ∧ (∀ᵐ h ∂S01.diskLaw z r, S01.LocalMeasure (S01.diskWindow z r) (M h)) ∧
  ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball z r →
  ∀ f : C(ℂ, ℝ), NonnegTest K f →
    AEMeasurable (fun h => ∫ x, f x ∂M h) (S01.diskLaw z r) ∧
    TendstoInMeasure (S01.diskLaw z r) (fun T h => derivMass T f h) atTop
      (fun h => ∫ x, f x ∂M h) ∧
    TendstoInMeasure (S01.diskLaw z r)
      (fun T h => Real.sqrt T * addMass 0 T f h) atTop
      (fun h => Real.sqrt (2 / Real.pi) * ∫ x, f x ∂M h) ∧
    TendstoInMeasure (S01.diskLaw z r)
      (fun γ h => (∫ x, f x ∂MoT.qArea γ h) / (2 * (2 - γ))) (𝓝[<] (2 : ℝ))
      (fun h => ∫ x, f x ∂M h)

/-- Total choice independent of S01's whole-plane selector. E1 proves the branch exists. -/
def diskChaos (z : ℂ) (r : ℝ) : Fld (S01.diskWindow z r) → Measure ℂ :=
  if h : ∃ M, DiskCandidate z r M then h.choose else fun _ => 0

end CriticalFK.S31
