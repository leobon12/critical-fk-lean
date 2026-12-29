import CriticalFK.P579Plan
import CriticalFK.S48DefsNear
import CriticalFK.S09DefsOccurrences
import CriticalFK.P1491Disc

/-! P1491, objects of the plan for `P579.GapMain` and `P579.GapHelper`: a sequence of drawn explorations which converges in a chart to one
step of the limit exploration (`Traced`), what is needed of one sample with ONE constant (`MainSep`, `HelperSep`, `RimNear`), and the same
exploration of the offspring disk in use, seen as the main exploration of another sample (`IsCore`, `StartSep`). -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P1491
open I01 P579

/-! ### A converging sequence of drawn explorations -/

/-- The numbers of slots on the two sides of the target slot `x`. -/
def splitAt (S : SegmentTrace) (x : ℕ) : S08.SideLengths := ⟨x - 1, S.perimeter - 1 - x⟩
def wordOf (S : SegmentTrace) : List F14.Step := S.steps.map Prod.fst
/-- The word as a readout; the other coordinates are not used by `S09.Proposes`. -/
def readout (w : List F14.Step) : S09.OccurrenceReadout :=
  ⟨S48.asSequence w, fun _ => ⟨⟨0, 0⟩, [], fun _ => none⟩, fun _ => pointFilling, fun _ _ => 0⟩

section Limit
variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)}

/-- **Convergence of explorations in a chart.** The disk `(G n).state 0` tends to the closed disc `view '' closedBall 0 1`, its exploration towards
the slot `x n` tends to the step `X`, in the clock and with the unit of `ρ n`. `σ j n` is the step which belongs to the jump number `j`.
The clauses are those of `S48.IsLevelMap`, `S48.SideLifts` in the chart `h`, for the drawing of I01. -/
structure Traced (ρ : ℕ → ℝ) (G : ∀ n, DrawnTrace (M n)) (x : ℕ → ℕ) (h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere)
    (s : ℝ) (X : S48.StepData) (view : ℂ → ST1.Sphere) (σ : ℕ → ℕ → ℕ) : Prop where
  geometry : S48.StepGeometry X
  size_pos : 0 < s
  size : Tendsto (fun n => ((G n).trace.perimeter : ℝ) / unitPerimeter (ρ n)) atTop (𝓝 s)
  time : Tendsto (fun n => F05.peelingTime (G n).trace.perimeter / ρ n) atTop (𝓝 s)
  steps : Tendsto (fun n => ((G n).trace.steps.length : ℝ) / F05.peelingTime (G n).trace.perimeter) atTop (𝓝 X.path.1.toReal)
  target : ∀ᶠ n in atTop, 1 ≤ x n ∧ x n < (G n).trace.perimeter
  path : ∀ ε > 0, ∀ᶠ n in atTop,
    S48.PathNear ε (G n).trace.perimeter (splitAt (G n).trace (x n)) (wordOf (G n).trace) X.path
  /-- No jump at a rational multiple of `1/s`: the cuts of the records are such times. -/
  quiet : ∀ q : ℚ, 0 < q → ∀ a, ¬ S07.IsJump X.path (Real.toNNReal ((q : ℝ) / s), a)
  /-- The whole disk. -/
  disc : Disc (fun n => ((G n).state 0).cell) h view
  rim : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i < (G n).trace.perimeter, ∀ p ∈ ((G n).state 0).slotTrace i,
    dist (h n p) (view (X.disk.label (i / (G n).trace.perimeter))) < ε
  mesh : ∀ ε > 0, ∀ᶠ n in atTop, (∀ t ∈ ((G n).state 0).flags, Small ε (h n '' range (ST1.flagInclusion (M n).1.val t))) ∧
    ∀ a, Small ε (h n '' tutteSideTrace (M n) (((G n).state 0).dart a))
  /-- The detached disk of a fixed jump: size, place, rim (`c.image` is the aperture), and points outside of it stay outside. -/
  jump : ∀ j c, X.piece j = some c → ∀ ε > 0, ∀ᶠ n in atTop, σ j n < (G n).trace.steps.length ∧
    (∃ a, S07.toBool a = c.side ∧ S48.JumpNear ε (G n).trace.perimeter (splitAt (G n).trace (x n)) (wordOf (G n).trace) (σ j n) X.path c.time a) ∧
    |(((G n).child (σ j n)).filling.1 : ℝ) / (G n).trace.perimeter - c.perimeter| < ε ∧
    ∀ i < ((G n).child (σ j n)).filling.1, ∀ p ∈ ((G n).child (σ j n)).slotTrace i, dist (h n p) (view (c.image
      ((if S48.forward c then (i : ℝ) / ((G n).child (σ j n)).filling.1 else 1 - (i : ℝ) / ((G n).child (σ j n)).filling.1) * c.perimeter))) < ε
  kid : ∀ j c, X.piece j = some c → Disc (fun n => ((G n).child (σ j n)).cell) h (view ∘ X.map j) ∧
    X.map j '' sphere 0 1 = c.image '' Icc 0 c.perimeter ∧
    ∀ r < 1, ∃ δ > 0, ∀ᶠ n in atTop, ∀ p ∈ ((G n).state 0).cell, p ∉ ((G n).child (σ j n)).cell →
      ∀ u ∈ closedBall (0:ℂ) r, δ ≤ dist (h n p) (view (X.map j u))
  /-- All other detached disks and the survivor are small, with the edges at their step; ring triangles lie beside the ring. -/
  others : ∀ ε > 0, ∃ S : Finset ℕ, (∀ j ∈ S, (X.piece j).isSome) ∧ ∀ᶠ n in atTop, ∀ u ≤ (G n).trace.steps.length,
    (∀ j ∈ S, σ j n ≠ u) → (((G n).child u).filling.1 : ℝ) / (G n).trace.perimeter < ε ∧
      Small ε (h n '' (((G n).child u).cell ∪ ((G n).state u).slotTrace 0))
  exposed : ∀ ε > 0, ∀ᶠ n in atTop, ∀ u < (G n).trace.steps.length, ∀ p ∈ (G n).exposed u,
    ∃ q ∈ ((G n).child u).cell ∪ ((G n).state u).slotTrace 0 ∪ ((G n).state (u+1)).slotTrace 0, dist (h n p) (h n q) < ε
  /-- The slot which begins at an occurrence of the frontier is close to the limit label, along every subsequence. -/
  labels : ∀ θ : ℕ → ℕ, StrictMono θ → ∀ (i : ℕ → ℕ) (o : ℕ → F14.Occurrence) (z : ℂ),
    S09.Proposes (fun n => splitAt (G (θ n)).trace (x (θ n))) (fun n => ((G (θ n)).trace.perimeter : ℝ))
      (fun n => readout (wordOf (G (θ n)).trace)) X.branch i o z → ∀ ε > 0, ∀ᶠ n in atTop, ∀ c,
    S08.beforeLengths (splitAt (G (θ n)).trace (x (θ n))) (S48.asSequence (wordOf (G (θ n)).trace)) (i n) = some c →
      ∀ p ∈ ((G (θ n)).state (i n)).slotTrace (S48.occSlot c (o n)), dist (h (θ n) p) (view z) < ε
  late : ∀ ε > 0, ∃ H : ℝ≥0, (H : ℝ≥0∞) < X.path.1 ∧ ∀ᶠ n in atTop, ∀ u ≤ (G n).trace.steps.length,
    (H : ℝ) * F05.peelingTime (G n).trace.perimeter ≤ u → ∀ p ∈ ((G n).state u).cell,
      dist (h n p) (view (X.branch.parent.chart X.branch.parent.target)) < ε

end Limit

/-- **Every sequence of events which do not get small contains samples with a converging main exploration.** -/
def Caught (red : Bool) (e : PassageCase) (δ : TargetedDesign) : Prop :=
  ∀ ρ : ℕ → ℝ, Tendsto ρ atTop atTop → ∀ η : ℝ≥0, 0 < η → ∀ B : ℕ → Set (PalmSample × TargetedSample),
    (∀ n, (η : ℝ≥0∞) ≤ pairedLaw red e δ (ρ n) (unitPerimeter (ρ n)) (B n)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℕ → PalmSample × TargetedSample, (∀ n, w n ∈ B (φ n) ∧ (w n).2.base = ⌊(δ.time : ℝ) * ρ (φ n)⌋₊) ∧
      ∀ (J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2) (h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere),
        (∀ n, Coloured.joinedAt red (w n).2.main.2 = some (J n)) → (∀ n, ChartFor red (w n).1 (w n).2 (J n) (h n)) →
        ∃ s X view σ, Traced (ρ ∘ φ) (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ

/-! ### One sample, one constant -/

section Sample
variable (red : Bool) (e : PassageCase) (r P : ℝ) (y : TargetedSample) (J : JoinedDisk y.main.1 y.main.2)
  (h : ST1.FlagSphere (ST1.representative J.sample.1).1.val → ST1.Sphere)

/-- The rim of the offspring disk in use farther than `k v P` from the label. -/
def beyond (k : ℝ) : Set (ST1.FlagSphere (ST1.representative J.sample.1).1.val) :=
  usedArc red e r y J {i | k * (e.regime.v : ℝ) * P < i}

/-- `P579.MainGood` without `ε'`, `ε₂`: `N` keeps the distance `ε` from the rim of the disk in use beyond `6 v P`. -/
def MainSep (ε : ℝ) : Prop :=
  (e.kind = .initialWall → closure (farMain red e r P y J) ⊆ (Coloured.interiorAt red J).cell) ∧
  ∃ N F, IsConnected N ∧ closure (nearMain red e r P y J) ⊆ N ∧ N ⊆ (Coloured.interiorAt red J).cell ∧
    IsConnected F ∧ closure (farMain red e r P y J) ∩ (Coloured.interiorAt red J).cell ⊆ F ∧ F ⊆ (Coloured.interiorAt red J).cell ∧
    Unpinched red (Coloured.interiorAt red J) N F ∧
    (∀ x ∈ N, ∀ x' ∈ F, ε ≤ dist (h x) (h x')) ∧
    (e.hasHelper = true →
      nearArc red e r P y J 4 ⊆ N ∧
      (∀ x ∈ nearArc red e r P y J 6, ∀ x' ∈ F, ε ≤ dist (h x) (h x')) ∧
      F ∩ (usedDisk red e r y J).cell ⊆ usedArc red e r y J {i | 8 * (e.regime.v : ℝ) * P < i} ∧
      N ∩ (usedDisk red e r y J).cell ⊆ nearArc red e r P y J 6 ∧
      ∀ x ∈ N, ∀ x' ∈ beyond red e r P y J 6, ε ≤ dist (h x) (h x'))

/-- `P579.HelperGood` without `ε'`, `ε₂`. -/
def HelperSep (ε : ℝ) : Prop :=
  let K := usedDisk red e r y J
  K.cell ⊆ (Coloured.interiorAt red J).cell ∧ (nearArc red e r P y J 4).Nonempty ∧
  ∃ N F, IsConnected N ∧ closure (nearHelper red e r P y J) ⊆ N ∧ nearArc red e r P y J 4 ⊆ N ∧
    N ⊆ K.cell ∧ IsConnected F ∧ closure (farHelper red e r P y J) ⊆ F ∧ F ⊆ K.cell ∧
    (F ∩ usedArc red e r y J {i | (e.regime.D : ℝ) * P ≤ i}).Nonempty ∧
    (∀ x ∈ nearArc red e r P y J 6, ∀ x' ∈ F, ε ≤ dist (h x) (h x')) ∧
    (∀ x ∈ N, ∀ x' ∈ F, ε ≤ dist (h x) (h x')) ∧
    ∀ x ∈ N, ∀ x' ∈ beyond red e r P y J 6, ε ≤ dist (h x) (h x')

/-- Points of the disk on both sides of the rim of the disk in use which are close to each other are close to this rim. -/
def RimClose (ε' ε₂ : ℝ) : Prop := ∀ x ∈ (Coloured.interiorAt red J).cell, x ∉ (usedDisk red e r y J).cell →
  ∀ x' ∈ (usedDisk red e r y J).cell, dist (h x) (h x') < ε₂ → ∃ b ∈ usedArc red e r y J univ, dist (h x') (h b) < ε'

end Sample

/-! ### The inner exploration as a main exploration -/

/-- The main part of `y'` is the inner part of `y`: the disk in use rooted at the source, with its directions and its target. -/
def IsCore (e : PassageCase) (r : ℝ) (y y' : TargetedSample) : Prop :=
  ∃ E, reroot (y.offspring e r).2 y.source = some E ∧ y'.main = ⟨(y.offspring e r).1, E⟩ ∧
    y'.coins = y.innerCoins ∧ y'.target = y.innerTarget

/-- The slot of the label, counted from the source. -/
def coreSlot (e : PassageCase) (r : ℝ) (y : TargetedSample) : ℕ :=
  let q := (y.offspring e r).1
  ((y.trace.apertureSlot (y.aperture e r).step (y.trace.label y.base e.half.coordinate)).getD 0 + (q - y.source % q)) % q

section Start
variable {n : ℕ+} {M : ST1.Decorated n} (e : PassageCase) (r P : ℝ) (G : DrawnTrace M)

/-- `I01.passagePieces`, fields `helperGap`, `helperInnerBands`. -/
def nearStart : Set (ST1.FlagSphere M.1.val) :=
  G.trunk (Iio (helperInner e r)) ∪ G.born (Iio (helperInner e r)) ∪
    (G.frontier 0 (G.tipBand 0 (2*((e.regime.v : ℝ)*P))) ∪ G.frontier (helperInner e r) (G.tipBand 0 (2*((e.regime.v : ℝ)*P))))

/-- `I01.passagePieces`, fields `helperTail`, `helperTailOffspring`. -/
def farStart : Set (ST1.FlagSphere M.1.val) :=
  G.trunk (Ico (helperOuterCut e r) G.trace.steps.length) ∪ (G.born (Ico (helperOuterCut e r) G.trace.steps.length) ∪ G.last.cell)

/-- The rim within `k v P` of the slot `o`, and beyond. -/
def startArc (o : ℕ) (k : ℝ) : Set (ST1.FlagSphere M.1.val) := (G.state 0).arc o {i | (i : ℝ) ≤ k * (e.regime.v : ℝ) * P}
def startBeyond (o : ℕ) (k : ℝ) : Set (ST1.FlagSphere M.1.val) := (G.state 0).arc o {i | k * (e.regime.v : ℝ) * P < i}

/-- `HelperSep` for a main exploration whose beginning and end play the parts of near and far set. -/
def StartSep (o : ℕ) (h : ST1.FlagSphere M.1.val → ST1.Sphere) (ε : ℝ) : Prop :=
  (startArc e P G o 4).Nonempty ∧
  ∃ N F, IsConnected N ∧ closure (nearStart e r P G) ⊆ N ∧ startArc e P G o 4 ⊆ N ∧ N ⊆ (G.state 0).cell ∧
    IsConnected F ∧ closure (farStart e r G) ⊆ F ∧ F ⊆ (G.state 0).cell ∧
    (F ∩ (G.state 0).arc o {i | (e.regime.D : ℝ) * P ≤ i}).Nonempty ∧
    (∀ x ∈ startArc e P G o 6, ∀ x' ∈ F, ε ≤ dist (h x) (h x')) ∧
    (∀ x ∈ N, ∀ x' ∈ F, ε ≤ dist (h x) (h x')) ∧
    ∀ x ∈ N, ∀ x' ∈ startBeyond e P G o 6, ε ≤ dist (h x) (h x')

end Start

section Shape
variable {n : ℕ+} {M : ST1.Decorated n}

/-- No set of diameter below `δ` separates two connected parts of the disk of diameter at least `c`. -/
def Wide (D : EmbeddedDisk M) (h : ST1.FlagSphere M.1.val → ST1.Sphere) (c δ : ℝ) : Prop :=
  ∀ S A B : Set (ST1.FlagSphere M.1.val), S ⊆ D.cell → A ⊆ D.cell → B ⊆ D.cell → IsConnected A → IsConnected B →
    Small δ (h '' S) → (∃ p ∈ A, ∃ q ∈ A, c ≤ dist (h p) (h q)) → (∃ p ∈ B, ∃ q ∈ B, c ≤ dist (h p) (h q)) →
    ∃ T ⊆ D.cell \ S, IsPreconnected T ∧ (T ∩ A).Nonempty ∧ (T ∩ B).Nonempty

/-- Every eighth part of the rim has diameter at least `c`. -/
def LongRim (D : EmbeddedDisk M) (h : ST1.FlagSphere M.1.val → ST1.Sphere) (c : ℝ) : Prop :=
  ∀ m : ℕ, ∃ i j : ℕ, i ≤ D.filling.1 / 8 ∧ j ≤ D.filling.1 / 8 ∧
    ∃ p ∈ D.slotTrace ((m + i) % D.filling.1), ∃ q ∈ D.slotTrace ((m + j) % D.filling.1), c ≤ dist (h p) (h q)

end Shape

end CriticalFK.P1491
