import CriticalFK.S22DefsAddress
import CriticalFK.S21DefsGraph
import CriticalFK.S08DefsLaws
import CriticalFK.S03DefsDisks

/-! Concrete finite integration plans. All fields are finite data. Validity
contains only geometry and parameter restrictions, never an integral estimate.
The raw reference measure is S08's, with S03's actual disk coefficients. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal Classical
namespace CriticalFK.S22

/-- A tested window selected from full leaves, with distinct bit labels. -/
structure ShellTest (n : ℕ) where
  center : Fin n
  level : ℕ
  forward : Bool
  bits : Finset (Fin 2 × Fin 2)
  singular : Bool

/-- Fixed geometry before raw integration. Forced indices are specified moves
in a factorial expansion, not a conditioning that all other moves are small. -/
structure IntegrationPlan (n e k w f H : ℕ) where
  scales : S21.Scales
  equalities : S21.EqualityData n e
  chunkLeft : Fin k → Fin n
  chunkRight : Fin k → Fin n
  tests : Fin w → ShellTest n
  forcedTime : Fin f → Fin H
  finest : Fin f → ℕ
  coarsest : Fin f → ℕ

def IntegrationPlan.chunk {n e k w f H : ℕ} (p : IntegrationPlan n e k w f H)
    (i : Fin k) : Finset ℤ :=
  middleChunk (p.equalities.leaves.time (p.chunkLeft i))
    (p.equalities.leaves.time (p.chunkRight i))

def IntegrationPlan.window {n e k w f H : ℕ} (p : IntegrationPlan n e k w f H)
    (i : Fin w) : Finset ℤ :=
  testWindow (p.equalities.leaves.time (p.tests i).center)
    (p.scales.r (p.tests i).level) (p.tests i).forward

def IntegrationPlan.core {n e k w f H : ℕ} (p : IntegrationPlan n e k w f H)
    (i : Fin w) : Finset ℤ :=
  innerCore (p.equalities.leaves.time (p.tests i).center)
    (p.scales.r ((p.tests i).level+1)) (p.tests i).forward

def IntegrationPlan.matrix {n e k w f H : ℕ} (p : IntegrationPlan n e k w f H) :=
  equalityMatrix p.chunk
    (fun i => p.equalities.leaves.time (p.equalities.row i).source)
    (fun i => p.equalities.leaves.time (p.equalities.row i).target)
    (fun i => (p.equalities.row i).sourceCoord)
    (fun i => (p.equalities.row i).targetCoord)

/-- Actual raw path read at a state; outside the finite word it is constant. -/
def wordHeight {H : ℕ} (x : Fin H → S08.RawMove) (t : ℤ) (a : Fin 2) : ℝ :=
  if a = 0 then (S08.wordVector x t.toNat).1 else (S08.wordVector x t.toNat).2

/-- Height of an endpoint, as in `S21.endpointHeight`: the stored coordinates
are `h` and `-b`. -/
def wordEndpoint {H : ℕ} (x : Fin H → S08.RawMove) (t : ℤ) (a : Fin 2) : ℝ :=
  if a = 0 then wordHeight x t a else -wordHeight x t a
/-- Carrier conversion only: the raw move still retains its fair-side mark. -/
def shellEncoding {H : ℕ} (x : Fin H → S08.RawMove) : Fin H → Fin 2 × ℤ :=
  fun t => ((match (x t).1 with | .left => 0 | .right => 1), (x t).2)

def windowOscillation {H : ℕ} (x : Fin H → S08.RawMove) (I : Finset ℤ) : ℝ :=
  sSup ({0} ∪ {z | ∃ a : Fin 2, ∃ t ∈ I, ∃ u ∈ I,
    z = |wordHeight x t a - wordHeight x u a|})

/-- Outward anchor at the edge of the inner core, rounded towards its center. -/
def shellAnchor (s rNext : ℝ) (direction : Fin 2) : ℤ :=
  if direction = 0 then ⌊s+4*rNext⌋ else ⌈s-4*rNext⌉

def IntegrationPlan.passes {n e k w f H : ℕ} (p : IntegrationPlan n e k w f H)
    (A c : ℝ) (x : Fin H → S08.RawMove) (i : Fin w) : Prop :=
  let t := p.tests i
  let center := (p.equalities.leaves.time t.center : ℝ)
  let D := windowOscillation x (p.core i)
  if t.singular then c*p.scales.P t.level ≤ D else
    ∀ b ∈ t.bits, ∀ q ∈ p.window i,
      (if b.1 = 0 then shellAnchor center (p.scales.r (t.level+1)) b.1 ≤ q
        else q ≤ shellAnchor center (p.scales.r (t.level+1)) b.1) →
      -(D+A*p.scales.P (t.level+1)) ≤
        wordHeight x q b.2 - wordHeight x
          (shellAnchor center (p.scales.r (t.level+1)) b.1) b.2

def IntegrationPlan.event {n e k w f H : ℕ} (p : IntegrationPlan n e k w f H)
    (A c : ℝ) : Set (Fin H → S08.RawMove) :=
  {x | (∀ i, |wordEndpoint x (p.equalities.leaves.time (p.equalities.row i).source)
      (p.equalities.row i).sourceCoord -
      wordEndpoint x (p.equalities.leaves.time (p.equalities.row i).target)
      (p.equalities.row i).targetCoord| ≤ (p.equalities.row i).width) ∧
    (∀ i, p.passes A c x i) ∧
    ∀ i, p.scales.P (p.coarsest i) < |((x (p.forcedTime i)).2 : ℝ)|}

def IntegrationPlan.mass {n e k w f H : ℕ} (p : IntegrationPlan n e k w f H)
    (A c : ℝ) : ℝ≥0∞ :=
  S08.rawWordLaw S03.cStar S03.f S03.gTilde H (p.event A c)

def IntegrationPlan.profit {n e k w f H : ℕ} (p : IntegrationPlan n e k w f H) : ℝ :=
  F09.rankIntegral p.matrix (fun i => (p.equalities.row i).width)
    (fun i : Fin k × Fin 2 => F10.chunkScale (p.chunk i.1).card)

def IntegrationPlan.shellProfit {n e k w f H : ℕ}
    (p : IntegrationPlan n e k w f H) (lambda θ : ℝ) : ℝ :=
  p.scales.g * ∑ i, if (p.tests i).singular then θ else lambda*(p.tests i).bits.card

/-- A plan's permitted scale range and full-leaf geometry. Chunks can be
omitted (including the origin-only specialization), but cannot be duplicated. -/
def IntegrationPlan.Valid {n e k w f H : ℕ} (p : IntegrationPlan n e k w f H)
    (r₀ κ : ℝ) : Prop :=
  64 ≤ p.scales.R ∧
  (∀ j ≤ p.scales.J+1, r₀ ≤ p.scales.r j ∧
    κ*Real.log (p.scales.r 0) ≤ Real.log (p.scales.r j)) ∧
  (∀ a, 0 ≤ p.equalities.leaves.time a ∧ p.equalities.leaves.time a ≤ H) ∧
  (∀ i, 1 ≤ (p.equalities.row i).width) ∧
  (∀ i, p.equalities.leaves.time (p.chunkLeft i)+32 ≤
    p.equalities.leaves.time (p.chunkRight i) ∧
    ∀ a, ¬ (p.equalities.leaves.time (p.chunkLeft i) < p.equalities.leaves.time a ∧
      p.equalities.leaves.time a < p.equalities.leaves.time (p.chunkRight i))) ∧
  Pairwise (fun i j => Disjoint (p.chunk i) (p.chunk j)) ∧
  (∀ i, (p.tests i).level ≤ p.scales.J ∧
    p.equalities.leaves.RegularCenter (p.scales.r (p.tests i).level)
      p.scales.R (p.tests i).level (p.tests i).center ∧
    (∀ q ∈ p.window i, 0 ≤ q ∧ q ≤ H) ∧
    ((p.tests i).forward = true → p.equalities.leaves.time (p.tests i).center = 0) ∧
    ((p.tests i).forward = true → ∀ b ∈ (p.tests i).bits, b.1 = 0) ∧
    ((p.tests i).singular = false → (p.tests i).bits.card ∈ ({1,2} : Finset ℕ))) ∧
  (∀ i j, i ≠ j → (p.tests i).level = (p.tests j).level →
    p.equalities.leaves.node (p.scales.r (p.tests i).level) (p.tests i).center ≠
    p.equalities.leaves.node (p.scales.r (p.tests j).level) (p.tests j).center) ∧
  Function.Injective p.forcedTime ∧
  (∀ i, p.coarsest i ≤ p.finest i ∧ p.finest i ≤ p.scales.J ∧
    ∃ a, |(p.forcedTime i : ℤ)-p.equalities.leaves.time a| ≤ 1)

example (s r : ℝ) : shellAnchor s r 0 = ⌊s+4*r⌋ := by simp [shellAnchor]
example : shellEncoding (fun _ : Fin 1 => (.right, 0)) 0 = (1, 0) := rfl
example {H : ℕ} (x : Fin H → S08.RawMove) : windowOscillation x ∅ = 0 := by
  simp [windowOscillation]
example {H : ℕ} (x : Fin H → S08.RawMove) (a : Fin 2) : wordHeight x 0 a = 0 := by
  simp [wordHeight, S08.wordVector]

end CriticalFK.S22
