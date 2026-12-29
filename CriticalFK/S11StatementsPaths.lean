import CriticalFK.S11DefsMatching
import CriticalFK.S11DefsPathData
import CriticalFK.S11StatementsPools
import CriticalFK.S11StatementsShieldsRepair

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S11

/-- L6.12, p. 102. One finite directed marker set intercepts EVERY tested
passage in every member of a finite common-geometry family, strictly between
the passage endpoints. This deterministic lemma stays general; L6.5 supplies
its fan hypotheses and P6.11 supplies the finite configurations.
from: L6.5, P6.11, U6.sourcePools; X-Jordan. -/
def L6_12 : Prop := ∀ (m : ℕ) (U : Fin m → Window)
    (x : Fin m → Sph) (p : Fin m → ℕ → DirectedPortion),
  (∀ i, GeometricFan (U i) (x i) (p i)) →
  ∀ inner outer : Window, IsCompact (closure (points inner)) →
    closure (points inner) ⊆ points outer →
    IsCompact (closure (points outer)) →
    MarkerConclusion U p (onSphere inner) (onSphere outer)

/-- U6.protectedRestriction, pp. 103–106. One Borel reader G of the protected
field. First clause: for every artificial domain T and every field with the law of
T, G returns the ordinary T line stopped on leaving the protected range. Second
clause: for the TRUE path and every countable test chosen from its own stopped
past, G applied to the true protected field continues the path up to protection
exit, target cutoff or side incompatibility. That mismatch stop depends on the true
target and need not be locally measurable (p. 105), so it only selects a prefix.
Repair: before, G was compared with `T.line h` for the TRUE
field h, which is arbitrary outside U; there `graphPath` is an unspecified version.
The paper extends the field by the T kernel (p. 105). from: L6.2, L6.4, L6.5,
U6.localVersions, U6.loewnerGrowth, U6.collarTilt; X-WW, X-GFFDomain. -/
def U6_protectedRestriction : Prop :=
  ∀ V : Window, ∃ G : ProtectionCode × Fld V → DirectedPortion, Measurable G ∧
  (∀ T : ProtectionCode, T.Readable V → ∀ Q : Measure PlaneField, T.FieldLaw Q →
    ∀ᵐ h ∂Q, G (T, restrictField V h) =
      (T.line h).through (onSphere T.rangeWindow)ᶜ) ∧
  ∀ (U : Window) (c : ℝ) (x y : Sph) (f : SphereMap),
    S10.IsJordanWindow U → x ≠ y → ChordChart f (onSphere U) x y →
    ∀ P : Measure PlaneField, OrdinaryPlaneLaw U c P →
    ∀ (stops : ℕ → PrefixStop) (codes : ℕ → DirectedPortion → ProtectionCode),
      (∀ n, (stops n).Valid ∧ PastCode (stops n) (codes n)) →
      ∀ᵐ h ∂P, ∀ n,
        let p := planeBranch U c x y h
        let T := codes n p
        let σ := cutParameter (stops n) p
        p ∈ (stops n).hits → T.mean = c → T.Fits V U f p σ →
          let a := protectedPortion U f T p σ 1
          let b := G (T, restrictField V h)
          a.Prefix b ∧ b.through {a.finish} = a

/-- U6.loewnerGrowth, p. 104. Protected non-boundary growth has a continuous
strict capacity clock and a continuous real driver, and generates exactly
the original stopped trace, including the stop by a one-sided limit.
This is a deterministic curve/domain theorem. from: L6.5; X-Jordan, X-Beurling.
Repair: the caller is a Jordan domain, and before its end the tip of
the TRUE path always borders the component of its actual target. A simple arc which
enters a half-disk it has just cut off satisfied all other hypotheses, and its filled
hull does not grow. With `CompatibleAt` before the stop, the tip then also borders the
target component of T (p. 104: "the future really lies in the artificial target
component"); the continuous simple lift to T (p. 103) is a step of the proof, since T
and the Jordan caller agree near the protected range. -/
def U6_loewnerGrowth : Prop :=
  ∀ (V U : Window) (f : SphereMap) (T : ProtectionCode)
    (p : DirectedPortion) (σ : ℝ), S10.IsJordanWindow U → T.Fits V U f p σ →
    (∀ t ∈ Ico σ 1, p.run t ∈ closure (targetComponent U f (p.part 0 t))) →
    (∀ s t, σ ≤ s → s < t → t ≤ protectionEnd U f T p σ 1 →
      ∃ u ∈ Ioo s t, p.run u ∈ onSphere T.domain) →
    ∃ a : Stage, ∃ clock : ℝ → ℝ≥0,
      Continuous a.W ∧ a.generated ∧ clock σ = 0 ∧
      ContinuousOn clock (Icc σ (protectionEnd U f T p σ 1)) ∧
      StrictMonoOn clock (Icc σ (protectionEnd U f T p σ 1)) ∧
      a.life = (clock (protectionEnd U f T p σ 1) : ℝ≥0∞) ∧
      ∀ t ∈ Icc σ (protectionEnd U f T p σ 1),
        T.chart (pt (a.η (clock t))) = p.run t ∧
        (a.segment (clock t)).map T.chart = p.part σ t

/-- P6.13 for two fixed domains, pp. 102–106. Ordinary paths in matching local domains
and the same REAL J-c have identical oriented buffered portions with common directed
end markers (or actual source/target), retaining only the first boundary
direction. All time cuts are quantified on one event. from: L6.5,
U6.protectedRestriction, U6.localVersions; X-WW, X-Jordan. -/
def P6_13_fixed : Prop :=
  ∀ (U D V : Window) (c d : ℝ) (x y z w : Sph) (f g : SphereMap),
    S10.IsJordanWindow U → S10.IsJordanWindow D → x ≠ y → z ≠ w →
    ChordChart f (onSphere U) x y → ChordChart g (onSphere D) z w →
    ∀ P : Measure (PlaneField × PlaneField), IsProbabilityMeasure P →
      OrdinaryPlaneLaw U c (P.map Prod.fst) → OrdinaryPlaneLaw D d (P.map Prod.snd) →
      ∀ᵐ h ∂P,
        restrictField V (shift h.1 (-c * S10.heightGap)) =
          restrictField V (shift h.2 (-d * S10.heightGap)) →
        ∀ s t u v : ℝ,
          let p := planeBranch U c x y h.1
          let q := planeBranch D d z w h.2
          MatchingPortions U D V f g p q s t u v → p.part s t = q.part u v

/-- P6.13 for the callers of the comparison experiment, pp. 102–106: "The assertion holds
simultaneously for the countably many marginal samples and ordinary endpoint tests used
above" (p. 103). The domains, charts, means and ends are random; each filling is ordinary
given its OWN data, and nothing is known given the data of both copies, so this does not
follow from `P6_13_fixed` by fixing the two domains. The proof
is the same: the tests are chosen from the own past of each path (p. 103).
from: L6.5, U6.protectedRestriction, U6.localVersions; X-WW, X-Jordan. -/
def P6_13_random : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (a b : Ω → PathData)
    (h k : Ω → Fld dWin) (V : Window), IsProbabilityMeasure P →
    OrdinaryPath P a h → OrdinaryPath P b k →
    ∀ᵐ ω ∂P, SameInside V (a ω) (b ω) (h ω) (k ω) → ∀ s t u v : ℝ,
      let p := (a ω).path (h ω)
      let q := (b ω).path (k ω)
      MatchingInside (a ω).region (b ω).region V (a ω).chart (b ω).chart p q s t u v →
        p.part s t = q.part u v

/-- P6.13, pp. 102–106: for two fixed domains, and for the random callers of the
comparison, which P6.14 uses. from: P6_13_fixed, P6_13_random. -/
def P6_13 : Prop := P6_13_fixed ∧ P6_13_random

/-- Common probabilistic quantifiers for the two endpoint cases of P6.13.
The law specifies each individual ordinary path; no Gaussian law given the
other path's future is imposed. -/
def ForMatchedPaths
    (F : Window → Window → Window → SphereMap → SphereMap →
      DirectedPortion → DirectedPortion → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ (U D V : Window) (c d : ℝ) (x y z w : Sph) (f g : SphereMap),
    S10.IsJordanWindow U → S10.IsJordanWindow D → x ≠ y → z ≠ w →
    ChordChart f (onSphere U) x y → ChordChart g (onSphere D) z w →
    ∀ P : Measure (PlaneField × PlaneField), IsProbabilityMeasure P →
      OrdinaryPlaneLaw U c (P.map Prod.fst) → OrdinaryPlaneLaw D d (P.map Prod.snd) →
      ∀ᵐ h ∂P,
        restrictField V (shift h.1 (-c * S10.heightGap)) =
          restrictField V (shift h.2 (-d * S10.heightGap)) →
        ∀ s t u v : ℝ,
          let p := planeBranch U c x y h.1
          let q := planeBranch D d z w h.2
          MatchingPortions U D V f g p q s t u v → F U D V f g p q s t u v

/-- G2, pp. 105–106. Both valid marginal paths continue together strictly beyond any
proposed first divergence, including an accumulation of contacts. This is the missing
topological continuation step, not an extra direction mark per contact.
Repair: the text before spoke of ARBITRARY sphere maps and curves
and is refuted in `P226Counterexample.lean`; it also gave only compatibility AT the end
of the common prefix, not beyond it. Now it is said on the event of P6.13, for the two
ordinary paths, and its conclusion is the strict common extension itself. The common
protected test T with room beyond q is the proof (p. 106).
from: L6.5, U6.protectedRestriction, X-Jordan; IGBlueprint.n4_6 adapter. -/
def P6_13_continuation : Prop := ForMatchedPaths fun _ _ _ _ _ p q s t u v =>
  ∀ a : DirectedPortion, a.Nontrivial →
    a.Prefix (p.part s t) → a.Prefix (q.part u v) →
    a ≠ p.part s t → a ≠ q.part u v →
    ∃ b : DirectedPortion, a.StrictPrefix b ∧
      b.Prefix (p.part s t) ∧ b.Prefix (q.part u v)

/-- U6.localVersions, pp. 101–102,105. The probability, geometry and local
reader clauses are all retained as obligations. from: L6.10, P6.11; X-WW,
X-GFFDomain, X-Jordan. The reader clause is joint in artificial-domain codes. -/
def U6_localVersions : Prop :=
  U6_localVersions_atoms ∧ U6_localVersions_geometry ∧
  ∀ V : Window, Measurable (fun p : ProtectionCode × PlaneField =>
    (p.1, restrictField V p.2))

end CriticalFK.S11
