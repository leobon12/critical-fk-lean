import CriticalFK.P2011Defs
import CriticalFK.P660FanGood
import CriticalFK.P2063Linked
import CriticalFK.P2003Outside

/-! P2063: when a drawn exploration in a chart `h` and the exploration of a finite caller in a placement are the same one (`SameAs`), and the
limit clauses for the root caller and its children in the placements of the coupling, which are the pieces of the plan for `P2011.Gap2`. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2063
open I01 P579 P1491 P2011 S48

section Finite
variable {m n : ℕ+} {M : ST1.Decorated m} {M' : ST1.Decorated n}

/-- One disk drawn twice, in the chart `h` and in the placement `W`: the slot `i` of the first one is the slot `i + s` of the second one. For a
point only the perimeter is compared. -/
structure Twin (h : ST1.FlagSphere M.1.val → ST1.Sphere) (W : ST1.FlagSphere M'.1.val → ST1.Sphere) (s : ℕ) (D : EmbeddedDisk M)
    (D' : EmbeddedDisk M') : Prop where
  size : D.filling.1 = D'.filling.1
  slot : 0 < D.filling.1 → ∀ i, h '' D.slotTrace i = W '' D'.slotTrace (i + s)
  cell : 0 < D.filling.1 → h '' D.cell = W '' D'.cell

/-- **The drawn exploration `G` towards the slot `t` is the exploration of the caller `c`**, up to `κ` in the placement `place`. -/
structure SameAs (κ : ℝ) (G : DrawnTrace M) (t : ℕ) (h : ST1.FlagSphere M.1.val → ST1.Sphere) {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) (place : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST1.Sphere) : Prop where
  cont : ContinuousOn h (G.state 0).cell
  inj : InjOn h (G.state 0).cell
  size : (G.state 0).filling.1 = G.trace.perimeter
  target : 1 ≤ t ∧ t < G.trace.perimeter
  word : wordOf G.trace = callerSteps x c
  split : splitAt G.trace t = callerSplit x c
  rooted : ∃ K : EmbeddedDisk (ST1.representative x.1.1), P506.DiskGeometry K ∧ K.filling.1 = c.disk.filling.1 ∧ K.cell = c.disk.cell ∧
    ∀ i, K.slotTrace i = c.disk.slotTrace (i + c.sourceIndex)
  drawn : ∃ W : ST1.FlagSphere (ST1.representative x.1.1).1.val ≃ₜ ST1.Sphere, (∀ p, dist (W p) (place p) < κ) ∧
    Twin h W c.sourceIndex (G.state 0) c.disk ∧
    (∀ t ∈ (G.state 0).flags, ∃ t', h '' range (ST1.flagInclusion M.1.val t) = W '' range (ST1.flagInclusion _ t')) ∧
    (∀ a, ∃ a', h '' tutteSideTrace M ((G.state 0).dart a) = W '' tutteSideTrace _ a') ∧
    ∀ u ev, (callerTrace x c)[u]? = some ev → Twin h W 0 (G.child u) ev.child ∧ (0 < ev.child.filling.1 → (G.child u).cell ⊆ (G.state 0).cell)
end Finite

/-- The root caller of one side, and its child number `i`. -/
abbrev IsRoot (x : PalmSample) (red : Bool) (c : FanCaller (ST1.representative x.2.1.1.1)) : Prop := finiteCaller x (sideAddress red []) = some c
abbrev IsKid (x : PalmSample) (red : Bool) (i : ℕ) (d : FanCaller (ST1.representative x.2.1.1.1)) : Prop := finiteCaller x (sideAddress red [i]) = some d

/-- `S48.JumpNear` without the balance of the ring. -/
def JumpAt (ε : ℝ) (k : ℕ) (b : S08.SideLengths) (w : List F14.Step) (i : ℕ) (v : S07.CornerPath) (t : ℝ≥0) (a : S07.Side) : Prop :=
  ∃ (s : F14.Step) (c : S08.SideLengths), w[i]? = some s ∧
    S08.beforeLengths b (asSequence w) i = some c ∧ S08.continuumSide s.side = a ∧
    SignType.sign (s.increment : ℝ) = SignType.sign (S07.sideJump v a t) ∧
    |S08.stepTime k i - t| < ε ∧ |(s.increment : ℝ) / k - S07.sideJump v a t| < ε ∧
    abs ((s.child : ℝ) / k - abs (S07.sideJump v a t)) < ε ∧ |(c.get s.side : ℝ) / k - S07.sideLeft v a t| < ε

theorem JumpAt.near {ε k b w i v t a} (h : JumpAt ε k b w i v t a) (hb : ∀ s runs, w[i]? = some (.face s runs) → ¬ S08.RingDiscrepancy runs ε) :
    JumpNear ε k b w i v t a := by
  obtain ⟨s, c, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨s, c, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  cases s with
  | bridge => trivial
  | face s runs => exact hb s runs h1

section Fan
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- One sample of the coupling along scales which tend to infinity. -/
structure Coupled (Φ : FanSpace T Z) (q : ℝ × (Bool → Z)) where
  P : ℕ → ℝ
  x : ℕ → PalmSample
  E : Bool → ST1.Sphere ≃ₜ ST1.Sphere
  H : ∀ j, Place (x j)
  pos : ∀ j, 0 < P j
  scale : Tendsto P atTop atTop
  run : Run Φ P x q E H

variable {Φ : FanSpace T Z} {q : ℝ × (Bool → Z)} (S : Coupled Φ q) (red : Bool)
namespace Coupled

/-- The place of a point of the limit disk. -/
def at' (u : ℂ) : ST1.Sphere := S.E red (OnePoint.some u)

/-- The rim of the root caller, from its source, follows the labels of the limit disk. -/
def Rim : Prop := ∀ ε > 0, ∀ᶠ j in atTop, ∀ c, IsRoot (S.x j) red c → ∀ i < c.disk.filling.1, ∀ p ∈ c.disk.slotTrace (i + c.sourceIndex),
  dist (S.H j p) (S.at' red ((stepOf Φ q red).disk.label (i / c.disk.filling.1))) < ε

/-- Points outside of the root caller stay away from the inner part of its limit disk. -/
def Far : Prop := ∀ r < 1, ∃ δ > 0, ∀ᶠ j in atTop, ∀ c, IsRoot (S.x j) red c → ∀ p, p ∉ c.disk.cell → ∀ u ∈ closedBall (0:ℂ) r,
  δ ≤ dist (S.H j p) (S.at' red u)

/-- The step `σ j` of the root caller detaches the child number `i`, and matches the jump of `c'`. -/
def StepAt (i : ℕ) (c' : S05.PinchDisk S05.D) (σ : ℕ → ℕ) : Prop := ∀ ε > 0, ∀ᶠ j in atTop, ∀ c, IsRoot (S.x j) red c →
  (∃ ev d, (callerTrace (S.x j).2.1 c)[σ j]? = some ev ∧ IsKid (S.x j) red i d ∧ d.disk = ev.child) ∧
  ∃ a, S07.toBool a = c'.side ∧ JumpAt ε c.disk.filling.1 (callerSplit (S.x j).2.1 c) (callerSteps (S.x j).2.1 c) (σ j) (stepOf Φ q red).path c'.time a

/-- The ring of the step `σ j` is balanced. -/
def Balanced (σ : ℕ → ℕ) : Prop := ∀ ε > 0, ∀ᶠ j in atTop, ∀ c, IsRoot (S.x j) red c → ∀ s runs,
  (callerSteps (S.x j).2.1 c)[σ j]? = some (.face s runs) → ¬ S08.RingDiscrepancy runs ε

/-- The rim of the child number `i` follows the aperture. -/
def KidRim (i : ℕ) (c' : S05.PinchDisk S05.D) : Prop := ∀ ε > 0, ∀ᶠ j in atTop, ∀ d, IsKid (S.x j) red i d →
  ∀ l < d.disk.filling.1, ∀ p ∈ d.disk.slotTrace l, dist (S.H j p) (S.at' red (c'.image
    ((if forward c' then (l : ℝ) / d.disk.filling.1 else 1 - (l : ℝ) / d.disk.filling.1) * c'.perimeter))) < ε

/-- Points of the root caller outside of its child number `i` stay away from the inner part of the limit cell `m`. -/
def KidFar (i m : ℕ) : Prop := ∀ r < 1, ∃ δ > 0, ∀ᶠ j in atTop, ∀ c d, IsRoot (S.x j) red c → IsKid (S.x j) red i d → ∀ p ∈ c.disk.cell,
  p ∉ d.disk.cell → ∀ u ∈ closedBall (0:ℂ) r, δ ≤ dist (S.H j p) (S.at' red ((stepOf Φ q red).map m u))
end Coupled

/-- `Good` for almost every pair of fans, on both sides, along all scales. -/
def Almost (Good : ∀ {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {q : ℝ × (Bool → Z)},
    Coupled Φ q → Bool → Prop) : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → ∀ᵐ q ∂pairFanLaw Φ, ∀ (S : Coupled Φ q) (red : Bool), Good S red
end Fan

end CriticalFK.P2063
