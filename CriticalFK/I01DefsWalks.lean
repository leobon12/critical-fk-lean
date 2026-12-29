import CriticalFK.ST4Finite
import CriticalFK.I01DefsFinite
import CriticalFK.S17DefsPorts
import CriticalFK.S12DefsObservations
import CriticalFK.S18DefsOwnerAdapters

/-! Original primal walks, read directly from ST1's flag quotient. The code
does not depend on the random map. Every edge, including an unretained edge,
has unit cost. Invalid codes remain unavailable. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.I01

abbrev DartCode := ℕ × Bool

structure WalkCode where
  start : DartCode
  steps : List DartCode
  deriving Inhabited

def flipCode (d : DartCode) : DartCode := (d.1, !d.2)

def WalkCode.at (w : WalkCode) (i : ℕ) : DartCode :=
  (w.steps[i]?).getD ((w.steps.getLast?).map flipCode |>.getD w.start)

def WalkCode.part (w : WalkCode) (a b : ℕ) : WalkCode :=
  ⟨w.at a, (w.steps.drop a).take (b-a)⟩

def WalkCode.reverse (w : WalkCode) : WalkCode :=
  ⟨w.at w.steps.length, w.steps.reverse.map flipCode⟩

def dartOf (k : ℕ) (d : DartCode) : ST1.Dart (ST4.size k) :=
  (⟨d.1 % (k+1), Nat.mod_lt _ (Nat.succ_pos _)⟩, d.2)

/-- Incidence is equality of actual primal vertices, allowing bridges, loops,
and repeated vertex occurrences. No color restriction is imposed. -/
def WalkCode.Valid {k : ℕ} (w : WalkCode) (x : FiniteSample k) : Prop :=
  w.start.1 < k+1 ∧ (∀ d ∈ w.steps, d.1 < k+1) ∧
  let M := (ST1.representative x.1.1).1.val
  let v := fun d => (ST1.vertexGraph M).connectedComponentMk (dartOf k d)
  v w.start = v (w.at 0) ∧
  ∀ i, i < w.steps.length →
    v (flipCode (w.at i)) = v (w.at (i+1))

def edgeTriangle (t : ℝ) : ST1.Triangle :=
  ⟨(max 0 (min 1 t), 0), by
    simp only [ST1.triangleSet, mem_setOf_eq]
    exact ⟨le_max_left _ _, le_rfl, by
      simpa using (max_le (by norm_num : (0:ℝ) ≤ 1) (min_le_left 1 t))⟩⟩

/-- Vertex to midpoint in the first flag, then midpoint to the other vertex
in its across-0 flag. This formula uses the actual quotient identifications. -/
def edgePoint {k : ℕ} (x : FiniteSample k) (d : DartCode) (t : ℝ) : ST1.Sphere :=
  let M := (ST1.representative x.1.1).1
  let flag : ST1.Flag (ST4.size k) := (dartOf k d, false)
  ST4.uniformization M x.1.2
    (if t ≤ 1/2 then ST1.flagInclusion M.val flag (edgeTriangle (2*t))
     else ST1.flagInclusion M.val (ST1.across M.val 0 flag) (edgeTriangle (2-2*t)))

def walkPoint {k : ℕ} (x : FiniteSample k) (w : WalkCode) (t : ℝ) : ST1.Sphere :=
  if w.steps.isEmpty then vertexLocation x (dartOf k w.start)
  else if t ≤ 0 then edgePoint x (w.at 0) 0
  else if 1 ≤ t then vertexLocation x (dartOf k (w.at w.steps.length))
  else
    let u := t * w.steps.length
    let i := ⌊u⌋₊
    edgePoint x (w.at i) (u-i)

/-- An ordinary window with a fallback point. The point is never used by an
available walk. Window choice is a spatial query, not extra random data. -/
abbrev WalkChart := Σ O : IGBlueprint.Window, O

def Draws {k : ℕ} (x : FiniteSample k) (w : WalkCode) (q : WalkChart)
    (γ : C(unitInterval, q.1)) : Prop :=
  ∀ t, IGBlueprint.pt (γ t) = walkPoint x w t

def walkDraw {k : ℕ} (x : FiniteSample k) (w : WalkCode) (q : WalkChart) :
    C(unitInterval, q.1) :=
  if h : ∃ γ, Draws x w q γ then h.choose else ContinuousMap.const _ q.2

def walkAvailable {k : ℕ} (x : FiniteSample k) (w : WalkCode) (q : WalkChart) : Prop :=
  w.Valid x ∧ ∃ γ, Draws x w q γ

/-- The vertex read is tied to the same drawn edge parameterization. -/
def walkVertex {k : ℕ} (x : FiniteSample k) (w : WalkCode) (q : WalkChart)
    (i : ℕ) : q.1 :=
  walkDraw x w q ⟨max 0 (min 1 ((i : ℝ) / w.steps.length)),
    le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

def passage {Ω : Type} (n : ℕ → ℕ) (x : (j : ℕ) → Ω → FiniteSample (n j))
    (q : WalkChart) (T : ℕ → ℝ) : S17.PassageData Ω q.1 (fun _ => WalkCode) where
  available ω j w := walkAvailable (x j ω) w q
  draw ω j w := walkDraw (x j ω) w q
  edges _ _ w := w.steps.length
  vertex ω j w := walkVertex (x j ω) w q
  part _ := WalkCode.part
  reverse _ := WalkCode.reverse
  denominator := T

def observations {Ω : Type} (n : ℕ → ℕ)
    (x : (j : ℕ) → Ω → FiniteSample (n j)) (ω : Ω)
    (tests : ℕ → ℕ → S12.BufferedTest ST1.Sphere) (T : ℕ → ℝ) :
    S12.ObservationArray (fun _ => WalkCode) where
  test j q r := {w | w.Valid (x j ω) ∧ (tests q r).Reads (walkPoint (x j ω) w)}
  cost j _ w := ENNReal.ofReal ((w.steps.length : ℝ) / T j)

def comparison {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ → ℕ) (x : (j : ℕ) → Ω → FiniteSample (n j))
    (q : WalkChart) (T : ℕ → ℝ) (ξ : Set.Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (state : Ω → ST2.State) : S18.ComparisonInput Ω q.1 (fun _ => WalkCode) :=
  S18.comparisonOf μ (fun i => passage n x q (fun j => T j * S18.weight ξ.val i))
    (fun ω => S02.localMetric ξ D q.1
      (IGBlueprint.restrictField q.1 (ST2.localField 2 (state ω).1))) ξ.val

end CriticalFK.I01
