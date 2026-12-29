import CriticalFK.P1491Plan
import CriticalFK.P660
import CriticalFK.I01DefsSharedInput

/-! P2011, objects of the plan for `P1491.GapLevel`: the exploration of a paired sample read by the root caller of a mixed pair (`Seen`), charts which settle
(`Settles`), and the clauses of `P1491.Traced` in two groups (`Early`, `Rest`) for ONE limit step (`stepOf`, `viewOf`). -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P2011
open I01 P579 P1491

/-! ### The same exploration in the ordinary and in the mixed pair -/

/-- The sample number `k` with map `M`, marks `m`, seeds `u` and flag `t`. -/
abbrev palm (k : ℕ) (M : ST1.F (ST4.size k)) (m : ST1.MarkTriple (ST1.representative M).1.val) (u : Seeds) (t : ST1.Flag (ST4.size k)) :
    PalmSample := ⟨k, ((⟨M, m⟩, u), t)⟩

/-- **The root caller of the colour `red` in the first sample runs the main exploration of the second one.** Same map; the marks may differ, but the two
charts differ by less than `κ`; the main disk of `y` is the disk of the caller, read from the source of the caller (equality of darts in the common map);
same target, same word. The seeds and the flag of the second sample are not compared. -/
structure SeenAt (κ : ℝ) (red : Bool) (k : ℕ) (M : ST1.F (ST4.size k)) (m m' : ST1.MarkTriple (ST1.representative M).1.val) (u u' : Seeds)
    (t t' : ST1.Flag (ST4.size k)) (y : TargetedSample) : Prop where
  close : ∀ p, dist (ST4.uniformization (ST1.representative M).1 m p) (ST4.uniformization (ST1.representative M).1 m' p) < κ
  target : 1 ≤ y.target ∧ y.target < y.main.1
  run : ∃ (c : FanCaller (ST1.representative M)) (q : EmbeddedDisk (ST1.representative M) × EmbeddedDisk (ST1.representative M)),
    finiteCaller (palm k M m u t) (S48.sideAddress red []) = some c ∧ embeddedCut (markedLoop (palm k M m' u' t')) = some q ∧
    y.main = (cutSide red q).filling ∧
    (∃ r, S48.IsReroot (cutSide red q).filling c.disk.filling c.sourceIndex r ∧ ∀ a, (cutSide red q).dart a = c.disk.dart (r a)) ∧
    c.target (k := k) (⟨M, m⟩, u) = c.disk.boundary[(c.sourceIndex + y.target) % y.main.1]? ∧ (c.target (k := k) (⟨M, m⟩, u)).isSome ∧
    wordOf y.trace = S48.callerSteps (k := k) (⟨M, m⟩, u) c

def Seen (κ : ℝ) (red : Bool) (x : PalmSample) (w : PalmSample × TargetedSample) : Prop :=
  ∃ k M m m' u u' t t' y, x = palm k M m u t ∧ w = (palm k M m' u' t', y) ∧ SeenAt κ red k M m m' u u' t t' y

/-! ### Placements and charts -/

abbrev Place (x : PalmSample) : Type := ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val ≃ₜ ST1.Sphere

/-- The chart with the area marks, read in the placement, converges uniformly to `m`. -/
def Settles (x : ℕ → PalmSample) (H : ∀ j, Place (x j)) (m : ST1.Sphere ≃ₜ ST1.Sphere) : Prop :=
  ∀ ε > 0, ∀ᶠ j in atTop, ∀ p, dist (zPlace (x j) p) (m (H j p)) < ε

section Fan
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : S48.TreeSpace Ω}

/-- What one sample of the coupling gives: `P660.placed` with the extra property `Both`. -/
structure Run (Φ : S48.FanSpace T Z) (P : ℕ → ℝ) (x : ℕ → PalmSample) (q : ℝ × (Bool → Z)) (E : Bool → ST1.Sphere ≃ₜ ST1.Sphere)
    (H : ∀ j, Place (x j)) : Prop where
  pos : 0 < q.1
  weld : S48.Welded Φ q fun side => P660.shutOf (E side)
  placed : P660.PlacedAt Φ P x q (fun side => P660.shutOf (E side)) H
  frames : P660.Traced Φ (Both Φ) (fun _ _ _ => True) P x q E H

/-- The limit step of the root caller of one side, and its place in the chart. -/
def stepOf (Φ : S48.FanSpace T Z) (q : ℝ × (Bool → Z)) (red : Bool) : S48.StepData := T.step (Φ.node (q.2 red) [])
def viewOf (E : Bool → ST1.Sphere ≃ₜ ST1.Sphere) (m : ST1.Sphere ≃ₜ ST1.Sphere) (red : Bool) (u : ℂ) : ST1.Sphere := m (E red (OnePoint.some u))

end Fan

/-! ### The clauses of `P1491.Traced` in two groups -/

section Limit
variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)}

/-- Numbers, path, whole disk, and the detached disks of fixed jumps. -/
structure Early (ρ : ℕ → ℝ) (G : ∀ n, DrawnTrace (M n)) (x : ℕ → ℕ) (h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere)
    (s : ℝ) (X : S48.StepData) (view : ℂ → ST1.Sphere) (σ : ℕ → ℕ → ℕ) : Prop where
  size : Tendsto (fun n => ((G n).trace.perimeter : ℝ) / unitPerimeter (ρ n)) atTop (𝓝 s)
  time : Tendsto (fun n => F05.peelingTime (G n).trace.perimeter / ρ n) atTop (𝓝 s)
  steps : Tendsto (fun n => ((G n).trace.steps.length : ℝ) / F05.peelingTime (G n).trace.perimeter) atTop (𝓝 X.path.1.toReal)
  target : ∀ᶠ n in atTop, 1 ≤ x n ∧ x n < (G n).trace.perimeter
  path : ∀ ε > 0, ∀ᶠ n in atTop,
    S48.PathNear ε (G n).trace.perimeter (splitAt (G n).trace (x n)) (wordOf (G n).trace) X.path
  disc : Disc (fun n => ((G n).state 0).cell) h view
  rim : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i < (G n).trace.perimeter, ∀ p ∈ ((G n).state 0).slotTrace i,
    dist (h n p) (view (X.disk.label (i / (G n).trace.perimeter))) < ε
  mesh : ∀ ε > 0, ∀ᶠ n in atTop, (∀ t ∈ ((G n).state 0).flags, Small ε (h n '' range (ST1.flagInclusion (M n).1.val t))) ∧
    ∀ a, Small ε (h n '' tutteSideTrace (M n) (((G n).state 0).dart a))
  jump : ∀ j c, X.piece j = some c → ∀ ε > 0, ∀ᶠ n in atTop, σ j n < (G n).trace.steps.length ∧
    (∃ a, S07.toBool a = c.side ∧ S48.JumpNear ε (G n).trace.perimeter (splitAt (G n).trace (x n)) (wordOf (G n).trace) (σ j n) X.path c.time a) ∧
    |(((G n).child (σ j n)).filling.1 : ℝ) / (G n).trace.perimeter - c.perimeter| < ε ∧
    ∀ i < ((G n).child (σ j n)).filling.1, ∀ p ∈ ((G n).child (σ j n)).slotTrace i, dist (h n p) (view (c.image
      ((if S48.forward c then (i : ℝ) / ((G n).child (σ j n)).filling.1 else 1 - (i : ℝ) / ((G n).child (σ j n)).filling.1) * c.perimeter))) < ε
  kid : ∀ j c, X.piece j = some c → Disc (fun n => ((G n).child (σ j n)).cell) h (view ∘ X.map j) ∧
    X.map j '' sphere 0 1 = c.image '' Icc 0 c.perimeter ∧
    ∀ r < 1, ∃ δ > 0, ∀ᶠ n in atTop, ∀ p ∈ ((G n).state 0).cell, p ∉ ((G n).child (σ j n)).cell →
      ∀ u ∈ closedBall (0:ℂ) r, δ ≤ dist (h n p) (view (X.map j u))

/-- The small pieces, the ring triangles, the labels of the frontiers and the end. -/
structure Rest (G : ∀ n, DrawnTrace (M n)) (x : ℕ → ℕ) (h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere)
    (X : S48.StepData) (view : ℂ → ST1.Sphere) (σ : ℕ → ℕ → ℕ) : Prop where
  others : ∀ ε > 0, ∃ S : Finset ℕ, (∀ j ∈ S, (X.piece j).isSome) ∧ ∀ᶠ n in atTop, ∀ u ≤ (G n).trace.steps.length,
    (∀ j ∈ S, σ j n ≠ u) → (((G n).child u).filling.1 : ℝ) / (G n).trace.perimeter < ε ∧
      Small ε (h n '' (((G n).child u).cell ∪ ((G n).state u).slotTrace 0))
  exposed : ∀ ε > 0, ∀ᶠ n in atTop, ∀ u < (G n).trace.steps.length, ∀ p ∈ (G n).exposed u,
    ∃ q ∈ ((G n).child u).cell ∪ ((G n).state u).slotTrace 0 ∪ ((G n).state (u+1)).slotTrace 0, dist (h n p) (h n q) < ε
  labels : ∀ θ : ℕ → ℕ, StrictMono θ → ∀ (i : ℕ → ℕ) (o : ℕ → F14.Occurrence) (z : ℂ),
    S09.Proposes (fun n => splitAt (G (θ n)).trace (x (θ n))) (fun n => ((G (θ n)).trace.perimeter : ℝ))
      (fun n => readout (wordOf (G (θ n)).trace)) X.branch i o z → ∀ ε > 0, ∀ᶠ n in atTop, ∀ c,
    S08.beforeLengths (splitAt (G (θ n)).trace (x (θ n))) (S48.asSequence (wordOf (G (θ n)).trace)) (i n) = some c →
      ∀ p ∈ ((G (θ n)).state (i n)).slotTrace (S48.occSlot c (o n)), dist (h (θ n) p) (view z) < ε
  late : ∀ ε > 0, ∃ H : ℝ≥0, (H : ℝ≥0∞) < X.path.1 ∧ ∀ᶠ n in atTop, ∀ u ≤ (G n).trace.steps.length,
    (H : ℝ) * F05.peelingTime (G n).trace.perimeter ≤ u → ∀ p ∈ ((G n).state u).cell,
      dist (h n p) (view (X.branch.parent.chart X.branch.parent.target)) < ε

theorem traced_of {ρ : ℕ → ℝ} {G : ∀ n, DrawnTrace (M n)} {x : ℕ → ℕ} {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere}
    {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ} (hX : S48.StepGeometry X) (hs : 0 < s)
    (hq : ∀ q : ℚ, 0 < q → ∀ a, ¬ S07.IsJump X.path (Real.toNNReal ((q : ℝ) / s), a))
    (h1 : Early ρ G x h s X view σ) (h2 : Rest G x h X view σ) : P1491.Traced ρ G x h s X view σ :=
  ⟨hX, hs, h1.size, h1.time, h1.steps, h1.target, h1.path, hq, h1.disc, h1.rim, h1.mesh, h1.jump, h1.kid, h2.others, h2.exposed, h2.labels, h2.late⟩

end Limit
end CriticalFK.P2011
