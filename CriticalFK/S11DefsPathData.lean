import CriticalFK.S11DefsTargetReadout

/-! Paths of random callers (P6.13, p. 103: "simultaneously for the countably many
marginal samples and ordinary endpoint tests"). The domains, charts, means and ends of
two compared paths are random. Each field is ordinary given its OWN data only. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S11

/-- A path of a random caller: chart, relative mean, source, target. -/
abbrev PathData := QuantumChart × ℝ × ℂ × ℂ

def PathData.path (a : PathData) (h : Fld dWin) : DirectedPortion :=
  (S10.branch dWin a.2.1 (pt a.2.2.1) (pt a.2.2.2) h).map a.1.sphereMap

/-- The caller as a domain of the sphere, and its half-plane chart between the ends. -/
def PathData.region (a : PathData) : Set Sph := a.1.embed '' IGBlueprint.D
def PathData.chart (a : PathData) : SphereMap :=
  a.1.sphereMap ∘ S10.chordChart dWin (pt a.2.2.1) (pt a.2.2.2)

/-- Given its OWN data the filling is absolutely continuous to the field of the caller.
Nothing is said about its law given the data of another copy (p. 102: "no fresh Gaussian
law is asserted after this coupling"). -/
def OrdinaryPath {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (a : Ω → PathData) (h : Ω → Fld dWin) : Prop :=
  AEMeasurable a P ∧ AEMeasurable h P ∧
  (∀ᵐ ω ∂P, IsUniformization (a ω).1.sphereMap disc (a ω).region ∧
    InjOn (a ω).1.embed (closure IGBlueprint.D) ∧
    ‖(a ω).2.2.1‖ = 1 ∧ ‖(a ω).2.2.2‖ = 1 ∧ (a ω).2.2.1 ≠ (a ω).2.2.2) ∧
  P.map (fun ω => (a ω, h ω)) ≪ (P.map a).bind fun a =>
    (gffLaw dWin (fun _ => a.2.1 * S10.heightGap)).map fun k => (a, k)

/-- The two callers and the real fields J - c agree in V. -/
def SameInside (V : Window) (a b : PathData) (h k : Fld dWin) : Prop :=
  a.region ∩ onSphere V = b.region ∩ onSphere V ∧
  PullAdd (b.1.inverse ∘ a.1.embed) (fun _ => (a.2.1 - b.2.1) * S10.heightGap) k
    (restrictField (win (IGBlueprint.D ∩ a.1.embed ⁻¹' onSphere V)) h)

/-- `SameGrouping` for a region of the sphere. -/
def SameGroupingIn (R : Set Sph) (f g : SphereMap) (p q : DirectedPortion)
    (s t u v : ℝ) : Prop :=
  ∀ m ∈ frontier R, m ∈ (p.part s t).trace → m ∈ (q.part u v).trace →
    m ≠ p.start → m ≠ q.start →
      (0 < (value (InverseOn f (closure half) m)).re ↔
        0 < (value (InverseOn g (closure half) m)).re)

lemma sameGroupingIn_onSphere (U : Window) :
    SameGroupingIn (onSphere U) = SameGrouping U := rfl

/-- `MatchingPortions` for two regions of the sphere; that they agree in V is said by
`SameInside`. -/
def MatchingInside (R S : Set Sph) (V : Window) (f g : SphereMap)
    (p q : DirectedPortion) (s t u v : ℝ) : Prop :=
  0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧
  HasRoom V (p.part s t) ∧ HasRoom V (q.part u v) ∧
  (CommonIncoming (p.part s t) (q.part u v) ∨
    (s = 0 ∧ u = 0 ∧ p.start = q.start)) ∧
  (CommonTerminal (p.part s t) (q.part u v) ∨
    (t = 1 ∧ v = 1 ∧ p.finish = q.finish)) ∧
  ((s = 0 ∧ u = 0) ∨
    (t = 1 ∧ v = 1 ∧ p.finish = q.finish ∧ SameGroupingIn R f g p q s t u v) ∨
    firstDirectionIn R f p s t = firstDirectionIn S g q u v)

example (d : DepthReader) (w : ComparisonSample) (s n : ℕ) (y : Sph) :
    PathData.path (w.1.quantum s n, (slotCaller d w.1 s n).node.mean, (w.2 s n).1,
      (w.1.quantum s n).inverse y) (unitScalar d w.1 s n) = fanPortion d w s n y := rfl
example (d : DepthReader) (w : ComparisonSample) (s n : ℕ) (y : Sph) :
    PathData.chart (w.1.quantum s n, (slotCaller d w.1 s n).node.mean, (w.2 s n).1,
      (w.1.quantum s n).inverse y) = callerChart w s n y := rfl

end CriticalFK.S11
