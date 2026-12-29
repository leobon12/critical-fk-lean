import CriticalFK.P1832Transfer
import CriticalFK.K13Tests

/-! P1832. The limit of the history of a surface, written with the embedded input v, the extra pool e and the root point of its
exploration (`limitHistory`), and what it means that two explorations look the same on the sphere. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1832
open I01 P704 K13

/-- Loops of the input in the chart `marks`. -/
def loops (v : Input) : ST3.LoopCollection := (framed v.2.1.1.1).2

/-- The loop with trace S encloses the disk of a positive node with direction bit s. -/
def HasSign (v : Input) (s : Bool) (S : Set Sph) : Prop :=
  ∃ a p, nodeAt v a = some p ∧ signOf p = (true,s) ∧ frontier (frame v.2.1.1.1 '' placed v a) = S

/-- The loops with sign s. -/
def signed (v : Input) (s : Bool) : ST3.LoopCollection where
  multiplicity a := if HasSign v s a.val.trace then (loops v).multiplicity a else 0
  locallyFinite ε hε := ((loops v).locallyFinite ε hε).subset fun a h => by
    refine ⟨h.1, fun h0 => h.2 ?_⟩
    simp [h0]

/-- Label number i of a node, 0 if there is none. -/
def labelOf (p : S12.PrimaryNode) (i : ℕ) : ℝ := (p.2.2.2.2.2.2.2.1 i).elim (fun _ => 0) id

/-- Seeds which a tree shows: source of a fresh node, and places of its targets counted from the source. The other addresses show e. -/
def limitPool (T : S12.PrimaryInput) (e : Pool) : Pool := fun a =>
  match T a with
  | .inl _ => e a
  | .inr p => if sourceOf p = 0 then e a else (sourceOf p,fun i => Int.fract (labelOf p i - sourceOf p))

/-- Area, area of the blue side, central loop, signed loops, in the chart `marks`. -/
def limitScene (v : Input) : (ST1.AreaMeasure × FiniteMeasure Sph) × (ST3.Loop × (ST3.LoopCollection × ST3.LoopCollection)) :=
  let area : ST1.AreaMeasure := (framed v.2.1.1.1).1.2
  ((area,area.toFiniteMeasure.restrict (frame v.2.1.1.1 '' S08.sideDomain v.2.1.1.2.1 v.2.1.1.2.2)),
    (v.2.1.1.2.1.map (frame v.2.1.1.1),(signed v true,signed v false)))

/-- The limit history; ρ is the root point. -/
def limitHistory (v : Input) (e : Pool) (ρ : Sph) : P1831.History :=
  ((limitScene v,(Real.exp (2 * v.2.1.2),limitPool v.1 e)),ρ)

/-! Two explorations on one sphere. -/

/-- A surface with its exploration. -/
abbrev Tour := Input × Data

/-- Same real field, same loops. -/
def SameView (r r' : Tour) : Prop := realField r.1 = realField r'.1 ∧ loops r.1 = loops r'.1

/-- n and n' are the same caller on the sphere: the same region, both sides of loops or both returns. -/
def SameCaller (r r' : Tour) (n n' : ℕ) : Prop :=
  Met r.2.1 n ∧ Met r'.2.1 n' ∧ S11.callerRegion (alone r.2.1) 0 n = S11.callerRegion (alone r'.2.1) 0 n' ∧
    ((caller r.2.1 n).kind = 0 ↔ (caller r'.2.1 n').kind = 0)

/-- The sides of loops show the same bit. -/
def SameSides (r r' : Tour) : Prop :=
  ∀ n n', SameCaller r r' n n' → (caller r.2.1 n).kind = 0 → (caller r.2.1 n).interiorSide = (caller r'.2.1 n').interiorSide

/-- The two roots are the same. -/
def SameRoots (r r' : Tour) : Prop := ∀ b, SameCaller r r' (rootCaller r.2.1 b) (rootCaller r'.2.1 b)

/-- Points of the closed disks of n and n' which are the same point of the sphere. -/
def SamePoint (r r' : Tour) (n n' : ℕ) (x x' : ℂ) : Prop :=
  x ∈ S04.boundaryCircle ∧ x' ∈ S04.boundaryCircle ∧ (quantum r.2.1 n).embed x = (quantum r'.2.1 n').embed x'

/-- Same source and same targets. -/
def SameEnds (r r' : Tour) (n n' : ℕ) : Prop :=
  SamePoint r r' n n' (source r.2.1 n) (source r'.2.1 n') ∧ ∀ i, SamePoint r r' n n' (target r.2.1 n i) (target r'.2.1 n' i)

/-- Lengths and areas of the same caller are the same. -/
def SameSize (r r' : Tour) (n n' : ℕ) : Prop :=
  (∀ x y x' y', SamePoint r r' n n' x x' → SamePoint r r' n n' y y' → arc (rim r.2.1 n) x y = arc (rim r'.2.1 n') x' y') ∧
  ∀ A A' : Set ℂ, A ⊆ Metric.ball 0 1 → A' ⊆ Metric.ball 0 1 → (quantum r.2.1 n).embed '' A = (quantum r'.2.1 n').embed '' A' →
    ((quantum r.2.1 n).disk.2.1 : Measure ℂ) A = ((quantum r'.2.1 n').disk.2.1 : Measure ℂ) A'

/-- The branch towards target k is the same on the sphere: length path, trunk at the jumps, disks cut off. -/
def SameBranch (r r' : Tour) (n n' k : ℕ) : Prop :=
  let b := branchOf r.2.1 n k
  let b' := branchOf r'.2.1 n' k
  S07.branchPath b = S07.branchPath b' ∧
  ∀ (t : ℝ≥0) (s : S07.Side), S07.IsJump (S07.branchPath b) (t,s) →
    (quantum r.2.1 n).embed (b.exploration.geometry.trunk t) = (quantum r'.2.1 n').embed (b'.exploration.geometry.trunk t) ∧
    ∀ c c', S07.jumpComponent b t s = some c → S07.jumpComponent b' t s = some c' →
      c.chart '' Metric.ball 0 1 ⊆ Metric.ball 0 1 ∧ c'.chart '' Metric.ball 0 1 ⊆ Metric.ball 0 1 ∧
      (quantum r.2.1 n).embed '' (c.chart '' Metric.ball 0 1) = (quantum r'.2.1 n').embed '' (c'.chart '' Metric.ball 0 1)

/-- A fresh caller of a tour does not start at the point where it was touched. -/
def Off (r : Tour) : Prop := ∀ V, IsTour r.2 V → ∀ a, (V a).fresh = true → (V a).sourceNumber r.2.1 ≠ 0

/-- Fresh visits of the same caller with the same touching point and the same numbers have the same ends. -/
def SameStart (r r' : Tour) : Prop :=
  ∀ V V' : Visit, V.fresh = true → V'.fresh = true → V.goal = 0 → V'.goal = 0 → V.start = 0 → V'.start = 0 →
    SameCaller r r' V.caller V'.caller → SamePoint r r' V.caller V'.caller V.touch V'.touch →
    V.sourceNumber r.2.1 = V'.sourceNumber r'.2.1 →
    (∀ i, Int.fract (V.label r.2.1 i - V.sourceNumber r.2.1) = Int.fract (V'.label r'.2.1 i - V'.sourceNumber r'.2.1)) →
    SameEnds r r' V.caller V'.caller

/-- Good pairs: r and r' lie in one set which is full for the surface. -/
def Generic (R : Tour → Tour → Prop) : Prop :=
  ∀ (Λ : Measure Input) (q : Kernel Input Data), IsProbabilityMeasure Λ → OnSphere Λ → IsExploration q Λ →
    ∃ S : Set Tour, (∀ᵐ r ∂(Λ ⊗ₘ q), r ∈ S) ∧ ∀ r ∈ S, ∀ r' ∈ S, R r r'

theorem Generic.and {R R' : Tour → Tour → Prop} (h : Generic R) (h' : Generic R') : Generic fun r r' => R r r' ∧ R' r r' := by
  intro Λ q h1 h2 h3
  obtain ⟨S, a, b⟩ := h Λ q h1 h2 h3
  obtain ⟨S', a', b'⟩ := h' Λ q h1 h2 h3
  refine ⟨S ∩ S', ?_, fun r hr r' hr' => ⟨b r hr.1 r' hr'.1, b' r hr.2 r' hr'.2⟩⟩
  filter_upwards [a, a'] with r a a' using ⟨a, a'⟩

end CriticalFK.P1832
