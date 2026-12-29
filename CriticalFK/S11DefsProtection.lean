import CriticalFK.S11DefsCallers
import IGBlueprint.Restart

/-! Explicit protected-domain tests, pp. 103–106. The tests use actual
components after a drawn prefix. The artificial target component is read
through its prime-end chart, including at accumulating boundary contacts. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S11

structure ProtectionCode where
  domain : Window
  chart : SphereMap
  source : Sph
  target : Sph
  mean : ℝ
  incoming : Option DirectedPortion
  flankWidth : Side → ℝ
  rangeWindow : Window
  targetCutoff : Window
  innerCollar : Window
  outerCollar : Window

instance : MeasurableSpace ProtectionCode := observed fun T : ProtectionCode =>
  (T.domain, T.chart, T.source, T.target, T.mean, T.incoming, T.flankWidth,
    T.rangeWindow, T.targetCutoff, T.innerCollar, T.outerCollar)

def ProtectionCode.word (T : ProtectionCode) : Word :=
  match T.incoming with
  | none => Word.adjacent (-1) (-1)
  | some _ => ⟨[(-T.flankWidth .left, -1)], [(T.flankWidth .right, -1)]⟩

def ProtectionCode.line (T : ProtectionCode) (h : PlaneField) : DirectedPortion :=
  (graphPath 4 T.word (pullAdd hWin (localCoord T.chart)
    (fun _ => -T.mean * S10.heightGap) h)).map T.chart

/-- The clauses of `Fits` which speak of the artificial domain alone. -/
def ProtectionCode.Readable (T : ProtectionCode) (V : Window) : Prop :=
  ChordChart T.chart (onSphere T.domain) T.source T.target ∧
  T.word.ready ∧ (∀ s, 0 < T.flankWidth s) ∧
  closure (points T.rangeWindow) ⊆ points V ∧
  T.target ∉ closure (onSphere T.rangeWindow)

/-- A plane field which in the artificial domain has the Gaussian law with the
data of T (datum c, values c-1, c+1 on the two incoming flanks). Only for such a
field is `T.line` the level line: `graphPath` is a version chosen for this law. -/
def ProtectionCode.FieldLaw (T : ProtectionCode) (Q : Measure PlaneField) : Prop :=
  IsProbabilityMeasure Q ∧
  Q.map (pullAdd hWin (localCoord T.chart) (fun _ => -T.mean * S10.heightGap)) =
    T.word.field 4

/-- A prime target at infinity is approached inside its chart along in.
The eventual component is independent of the particular cofinal ray once
the compact-prefix access theorem is proved. -/
def targetComponent (U : Window) (f : SphereMap) (a : DirectedPortion) : Set Sph :=
  ⋃ N : ℕ, ⋂ n ≥ N, connectedComponentIn (onSphere U \ a.trace)
    (f (pt ((n + 1 : ℕ) * Complex.I)))

def CompatibleAt (U : Window) (f : SphereMap) (T : ProtectionCode)
    (c : DirectedPortion) (σ t : ℝ) : Prop :=
  ∃ O : Set Sph, IsOpen O ∧ c.run t ∈ O ∧
    targetComponent U f (c.part 0 t) ∩ O =
      targetComponent T.domain T.chart (c.part σ t) ∩ O

/-- Stop at the earliest failure, retaining its endpoint by a one-sided
limit. Measurability/stopping-time and announcement properties are separate
claims, never inferred from this infimum definition alone. -/
def protectionEnd (U : Window) (f : SphereMap) (T : ProtectionCode)
    (c : DirectedPortion) (σ threshold : ℝ) : ℝ :=
  sInf (insert threshold {t | σ ≤ t ∧ t ≤ threshold ∧
    (c.run t ∉ onSphere T.rangeWindow ∨
     c.run t ∈ closure (onSphere T.targetCutoff) ∨ ¬ CompatibleAt U f T c σ t)})

def protectedPortion (U : Window) (f : SphereMap) (T : ProtectionCode)
    (c : DirectedPortion) (σ threshold : ℝ) : DirectedPortion :=
  c.part σ (protectionEnd U f T c σ threshold)

/-- Geometric test conditions, not path equality or a conditional Gaussian
conclusion. Positive collar widths precede all limiting stopping tests. Last clause:
the slit inside V is the incoming marker and nothing older. T reads the datum c on the
rest of its boundary, so without it "all true data near the protection match" (p. 103)
was not said, only the equality of the open sets. -/
def ProtectionCode.Fits (T : ProtectionCode) (V U : Window) (f : SphereMap)
    (c : DirectedPortion) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ σ < 1 ∧ c.Simple ∧ T.source = c.run σ ∧
  ChordChart T.chart (onSphere T.domain) T.source T.target ∧
  T.word.ready ∧ (∀ s, 0 < T.flankWidth s) ∧
  closure (points T.rangeWindow) ⊆ points V ∧
  (onSphere U \ (c.part 0 σ).trace) ∩ onSphere V = onSphere T.domain ∩ onSphere V ∧
  closure (points T.innerCollar) ⊆ points V ∧
  closure (points T.outerCollar) ⊆ points V ∧
  Disjoint (closure (points T.innerCollar)) (closure (points T.outerCollar)) ∧
  T.target ∉ closure (onSphere T.rangeWindow) ∧
  CompatibleAt U f T c σ σ ∧
  (match T.incoming with
   | none => σ = 0
   | some a => a.Nontrivial ∧ (∃ u, 0 ≤ u ∧ u < σ ∧ c.part u σ = a) ∧
       (∀ s : Side, T.chart '' (realPt ''
         (s.select (Icc (-T.flankWidth s) 0) (Icc 0 (T.flankWidth s)))) = a.trace) ∧
       ∀ t ∈ Icc 0 σ, c.run t ∈ onSphere V → c.run t ∈ a.trace)

/-- A code choice made from one true stopped prefix, not from a pair of
future paths. A countable collection of such rules is the test library. -/
def PastCode (S : PrefixStop) (T : DirectedPortion → ProtectionCode) : Prop :=
  Measurable T ∧ ∀ c d, c ∈ S.hits → d ∈ S.hits → S.cut c = S.cut d → T c = T d

def cutParameter (S : PrefixStop) (c : DirectedPortion) : ℝ :=
  c.firstTime {(S.cut c).finish}

def OrdinaryPlaneLaw (U : Window) (c : ℝ) (P : Measure PlaneField) : Prop :=
  IsProbabilityMeasure P ∧
  P.map (restrictField U) = gffLaw U (fun _ => c * S10.heightGap)

def planeBranch (U : Window) (c : ℝ) (x y : Sph) (h : PlaneField) : DirectedPortion :=
  S10.branch U c x y (restrictField U h)

/-- A countable family with valid individual marginals. No new law is
asserted after conditioning on two different true pasts. -/
def OrdinaryArrayLaw (U : ℕ → Window) (c : ℕ → ℝ)
    (P : Measure (ℕ → PlaneField)) : Prop :=
  IsProbabilityMeasure P ∧ ∀ n,
    OrdinaryPlaneLaw (U n) (c n) (P.map (fun h => h n))

def HasRoom (V : Window) (a : DirectedPortion) : Prop :=
  a.trace ⊆ onSphere V ∧ IsCompact a.trace

def SameDirectedEnds {E : Type*} (a b : DirectedRecord E) : Prop :=
  a.initial = b.initial ∧ a.terminal = b.terminal

def HasSourceStart {E : Type*} (r : DirectedRecord E) : Prop :=
  ∃ x, r.initial = Endpoint.source x

example (T : ProtectionCode) (h : T.incoming = none) :
    T.word = Word.adjacent (-1) (-1) := by simp [ProtectionCode.word, h]
example {E : Type*} (r : DirectedRecord E) : SameDirectedEnds r r := ⟨rfl, rfl⟩

end CriticalFK.S11
