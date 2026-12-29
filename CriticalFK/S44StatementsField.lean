import CriticalFK.S44DefsNest
import CriticalFK.S44DefsLaunch
import CriticalFK.S05DefsGeometry
import CriticalFK.S10DefsFans
import CriticalFK.S43Defs

/-! S44, statements 2: packet Q13 of H05 in the disk: transport to `(c, x, y, J)`, the layer, stopping times, the fields in the components,
restart, two targets. "Almost surely" about the exploration is said for marks with ANY law independent of the field (fixed marks are the
Dirac case): null sets of uncountably many marks cannot be put together afterwards. Identities of integrals are for fixed marks. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S44
open S07

/-- The scalar field on the disk with constant `c`. -/
abbrev levelLaw (c : ℝ) : Measure (Fld dWin) := gffLaw dWin (fun _ => c)

/-- The geometry of the exploration from `x` to `y`. -/
def geo (c : ℝ) (x y : ℂ) (J : Fld dWin) : S05.Geometry := (signedExploration c x y J).geometry

/-- A law of two marks. -/
def MarkLaw (ν : Measure (ℂ × ℂ)) : Prop := IsProbabilityMeasure ν ∧ ∀ᵐ e ∂ν, GoodMarks e.1 e.2

/-! ## Transport -/

/-- **Q13, transport**: the family is Borel in constant, marks and field together; for fixed marks the field of `crit` is a zero-boundary field of
the half-plane; for a marked critical disk and an independent field the sample has the law `cutLaw z`.
from: CritMap_exists is not needed for the first two (`measurable_crit`, `steady_crit` hold always); joint measurability of
`pullAdd` in the chart: `IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily`; `parentChart` is explicit up to its choice (`P101`);
conformal invariance `Lib.N79_2.map_pullAdd_gffLaw`; continuity of all paths of `crit` makes `exploredSet`, `CompletedSide` Borel (a closed
set by its hitting events at rational times; the frontier of a cell by rational points near the set); Fubini. -/
def Q13_transport : Prop :=
  Measurable signedExplorationFamily ∧
  (∀ c x y, GoodMarks x y → Measurable (chordField c x y) ∧ (levelLaw c).map (chordField c x y) = gffLaw hWin (fun _ => 0)) ∧
  ∀ z ∈ F04.positiveQuadrant, ∀ c, AEMeasurable (signedSample c) (signedInputLaw z c) ∧
    (signedInputLaw z c).map (signedSample c) = cutLaw z

/-- **Q13, trunk and loops in the disk**: the trunk is the level line `S10.branch`, the loops of `crit` are the cells of the layer
`S10.fullLayer` of the disk with their labels.
from: S43.U6_1a (uniqueness of the two-valued set, hence conformal invariance), P25; `S10.chordChart_disc` and `parentChart` differ by a
dilation, under which `graphPath` is covariant (law of the pair); Fubini for the marks (both sides are Borel). -/
def Q13_chart : Prop := ∀ (c : ℝ) (ν : Measure (ℂ × ℂ)), MarkLaw ν → ∀ᵐ w ∂ν.prod (levelLaw (c * S10.heightGap)),
  let f := S05.parentChart (geometricMarks w.1.1 w.1.2)
  let h := chordField (c * S10.heightGap) w.1.1 w.1.2 w.2
  let A := S10.fullLayer dWin c w.2
  (line h).map f = S10.branch dWin c (pt w.1.1) (pt w.1.2) w.2 ∧
  {q : Set ℂ × ℝ | ∃ n, S10.CellIndex dWin (loopLayer h) n ∧
      q = (localCoord f '' filling h n, (loopLayer h).label n + c * S10.heightGap)} =
    {q | ∃ n, S10.CellIndex dWin A n ∧ q = (points (S10.cell dWin A n), A.label n)}

/-- **Q13, the exploration is a function of the signed loops** (p. 63: "the trunk is measurable from signed CLE").
Proof: let `E` be the trunk with the loops which it meets. Given `E` and the layer, the fields in the loops are independent zero-boundary fields
plus the labels (Q13_fresh, and the two-valued set in each component of constant value). So trunk and field are conditionally
independent given the layer. The trunk is a function of the field, hence conditionally independent of itself: a function of the layer.
from: Q13_transport, Q13_chart, Q13_fresh, S43.U6_1a; `StandardBorelSpace` of layers. -/
def Q13_layer : Prop := ∀ c x y, GoodMarks x y → ∃ G : S10.Layer → SignedRecord, Measurable G ∧
  ∀ᵐ h ∂levelLaw c, signedExploration c x y h = G (S10.twoValued dWin c (2 * S10.heightGap) (2 * S10.heightGap) h)

/-! ## The local set -/

/-- A stopping time of the exploration up to null sets. (`S07.SignedStop` asks this for every record, also for records without a continuous
path; then each hitting time needs a version of its own. All statements here are for these more general times.) -/
def AEStop (c : ℝ) (x y : ℂ) (τ : SignedRecord → ℝ≥0) : Prop :=
  Measurable τ ∧ ∀ t, ∃ A, MeasurableSet[signedPast t] A ∧
    ∀ᵐ J ∂levelLaw c, τ (signedExploration c x y J) ≤ t ↔ signedExploration c x y J ∈ A

/-- At the time `τ` no loop is being traced, and none begins. -/
def Free (F : SignedRecord) (t : ℝ≥0) : Prop := S05.ZeroGap F.geometry t ∧ ¬ StartsTour F.geometry t

/-- The clause of `SignedExplorationSpec` at one stopping time. -/
def LocalAt (c : ℝ) (x y : ℂ) (τ : SignedRecord → ℝ≥0) : Prop :=
  let F := signedExploration c x y
  (∀ᵐ h ∂levelLaw c, let A := (F h).revealed (τ (F h))
    S10.ValidLayer dWin A ∧
    A.trace = closure (frontier IGBlueprint.D ∪ S05.parentTrace (geometricMarks x y) (F h).geometry '' Icc 0 (τ (F h))) ∧
    ∀ n, S10.CellIndex dWin A n → LabelRule c x y (F h).geometry (τ (F h)) A n) ∧
  ∀ B, MeasurableSet[signedStopPast τ] B → ∀ φ : Test dWin,
    (∫ h in F ⁻¹' B, cis (h φ) ∂levelLaw c) =
      ∫ h in F ⁻¹' B, charGaussian (∫ z, S10.layerMean dWin ((F h).revealed (τ (F h))) z * φ z)
        (greenCov (IGBlueprint.D \ ((F h).revealed (τ (F h))).trace) φ φ) ∂levelLaw c

/-- **Q13, local set at the times of the trunk.** `ς s`: the trunk itself has capacity `s`, all loops met so far are complete. These times are
stopping times, right continuous and increasing in `s`, and approximate from the right each time without a loop which is not a start.
Proof: the trunk up to its own capacity `s` is local with heights 0, ∓λ, 0 (`InteractingSLE.WangWu`, isLocalSet_line); in the
remaining domain and in the closed-off pieces the lines of S41.Q5_line find the loops which touch it (heights 0 | ∓2λ, then ∓2λ | 0, as in
`S44DefsNest`); the remaining components have the value 0. That no piece survives infinitely many lines: seen from a
fixed point the harmonic measure `u_n` of the old side never decreases, and given the past the point is cut off by the line number `n` with
probability at least `u_n`; so almost surely it is cut off after finitely many lines. Only S41.Q5_line and S41.Q5_geometry are used,
no lengths (the beads shrink also by S42.Q12_pair, but this comes later, with Q15).
from: Q13_transport, Q13_meet, S41.Q5_geometry, S41.Q5_line for the words with one more force point (`IGBlueprint.Steps`), S43.U6_1a. -/
def Q13_grid : Prop := ∀ c x y, GoodMarks x y → ∃ ς : ℝ≥0 → SignedRecord → ℝ≥0,
  (∀ s, AEStop c x y (ς s) ∧ LocalAt c x y (ς s)) ∧
  ∀ᵐ h ∂levelLaw c, let F := signedExploration c x y h
    StrictMono (fun s => ς s F) ∧ (∀ s, ContinuousWithinAt (fun s => ς s F) (Ici s) s) ∧
    (∀ s, S05.ZeroGap F.geometry (ς s F)) ∧ ∀ t, Free F t → ∀ ε > 0, ∃ s, t < ς s F ∧ ς s F < t + ε

/-- **Q13, local set at every stopping time without a loop** (third clause of the new `SignedExplorationSpec`).
Proof: `{t < ς s}` is in the past of `ς s`; approximate from the right along dyadic `s`; the closed sets decrease to the set at `τ`, the
Green functions increase (monotone convergence), the loops completed in between have area tending to 0.
from: Q13_grid. -/
def Q13_stop : Prop := ∀ c x y, GoodMarks x y → ∀ τ, AEStop c x y τ →
  (∀ᵐ h ∂levelLaw c, Free (signedExploration c x y h) (τ (signedExploration c x y h))) → LocalAt c x y τ

/-- The constant of the field in a component which has been cut off: `c ∓ 2λ` in a loop on the left / right, `c` elsewhere. -/
def cutConst (c : ℝ) (ch : S05.PinchDisk S05.D) : ℝ :=
  if ch.positive then (if ch.side then c - 2 * S10.heightGap else c + 2 * S10.heightGap) else c

/-- The field in a component, in its chart. (`rawCut` with the dummy field of `geometricMarks` gives region, chart, side and sign.) -/
def cutField (J : Fld dWin) (ch : S05.PinchDisk S05.D) : Fld dWin := pullAdd dWin ch.chart (fun _ => 0) J

/-- **Q13, fresh fields**: given the whole exploration the fields in all components which it cuts off are independent free fields with the
constants `cutConst`. This is what recursion and `ForkContinuation` use.
from: Q13_stop at deterministic large times (or Q13_grid, `s → ∞`), conformal invariance; the charts are functions of the exploration. -/
def Q13_fresh : Prop := ∀ c x y, GoodMarks x y → let cut := fun J => S05.rawCut 2 (geometricMarks x y) (geo c x y J)
  ∀ (S : Finset ℕ) (B : Set S05.Geometry), MeasurableSet B → (∀ᵐ J ∂levelLaw c, geo c x y J ∈ B → ∀ i ∈ S, (cut J i).isSome) →
    ∀ Φ : ℕ → Fld dWin → ℝ≥0∞, (∀ i, Measurable (Φ i)) →
      ∫⁻ J in geo c x y ⁻¹' B, ∏ i ∈ S, (cut J i).elim 1 (fun ch => Φ i (cutField J ch)) ∂levelLaw c =
        ∫⁻ J in geo c x y ⁻¹' B, ∏ i ∈ S, (cut J i).elim 1 (fun ch => ∫⁻ k, Φ i k ∂levelLaw (cutConst c ch)) ∂levelLaw c

/-! ## Restart and two targets -/

/-- Chart of the remaining domain at the capacity time `t`, and its marks: the tip and the target, as points of the circle. -/
def restChart (x y : ℂ) (g : S05.Geometry) (t : ℝ≥0) : ℂ → ℂ := S05.componentChart (S05.targetComponent (geometricMarks x y) g t)
def restTip (x y : ℂ) (g : S05.Geometry) (t : ℝ≥0) : ℂ := S05.tipPrime (geometricMarks x y) g t (restChart x y g t)
def restEnd (x y : ℂ) (g : S05.Geometry) (t : ℝ≥0) : ℂ := S05.primePreimage (restChart x y g t) y

/-- From its time `t` on the path `g` is the exploration of `J` in the domain with chart `f`, from `p` to `q` (time changed by a factor). -/
def Continues (c : ℝ) (J : Fld dWin) (x y : ℂ) (g : S05.Geometry) (t : ℝ≥0) (f : ℂ → ℂ) (p q : ℂ) : Prop :=
  GoodMarks p q ∧ f q = y ∧ let g' := geo c p q (pullAdd dWin f (fun _ => 0) J)
  ∃ a : ℝ≥0, 0 < a ∧ (∀ s, S05.parentTrace (geometricMarks x y) g (t + s) = f (S05.parentTrace (geometricMarks p q) g' (a * s))) ∧
    ∀ s, InTour g (t + s) ↔ InTour g' (a * s)

/-- **Q13, restart**: at a stopping time without a loop the rest of the path is the exploration of the same field in the remaining domain; and
this field is free and independent of the past. Marks and stopping time may depend on something independent of the field (a disk).
from: Q13_stop, Q13_transport; the trunk is a level line of the field in the remaining domain (`graphPath` is a function of the
field: `P25`, `IGBlueprint.Lib.N6_5`, uniqueness of the level line), loops of the component are loops of the disk (S43.U6_1a, uniqueness). -/
def Q13_restart : Prop :=
  (∀ (c : ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (X Y : Ω → ℂ) (τ : Ω → SignedRecord → ℝ≥0),
    IsProbabilityMeasure ν → Measurable X → Measurable Y → Measurable (Function.uncurry τ) →
    (∀ᵐ ω ∂ν, GoodMarks (X ω) (Y ω) ∧ AEStop c (X ω) (Y ω) (τ ω)) →
    (∀ᵐ w ∂ν.prod (levelLaw c), let F := signedExploration c (X w.1) (Y w.1) w.2; Free F (τ w.1 F)) →
    ∀ᵐ w ∂ν.prod (levelLaw c), let F := signedExploration c (X w.1) (Y w.1) w.2; let t := τ w.1 F
      Continues c w.2 (X w.1) (Y w.1) F.geometry t (restChart (X w.1) (Y w.1) F.geometry t)
        (restTip (X w.1) (Y w.1) F.geometry t) (restEnd (X w.1) (Y w.1) F.geometry t)) ∧
  ∀ c x y τ, GoodMarks x y → AEStop c x y τ →
    (∀ᵐ J ∂levelLaw c, Free (signedExploration c x y J) (τ (signedExploration c x y J))) →
    ∀ B, MeasurableSet[signedStopPast τ] B → ∀ Φ : Fld dWin → ℝ≥0∞, Measurable Φ →
      ∫⁻ J in signedExploration c x y ⁻¹' B,
          Φ (pullAdd dWin (restChart x y (geo c x y J) (τ (signedExploration c x y J))) (fun _ => 0) J) ∂levelLaw c =
        levelLaw c (signedExploration c x y ⁻¹' B) * ∫⁻ k, Φ k ∂levelLaw c

/-- A law of a source and two different targets. -/
def TwoTargets (ν : Measure (ℂ × ℂ × ℂ)) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ᵐ e ∂ν, GoodMarks e.1 e.2.1 ∧ GoodMarks e.1 e.2.2 ∧ e.2.1 ≠ e.2.2

/-- Up to the times `s`, `t` the explorations `g` towards `y` and `g'` towards `y'` are the same path, with the same loops. -/
def SameUntil (x y y' : ℂ) (g g' : S05.Geometry) (s t : ℝ≥0) : Prop :=
  ∃ φ : ℝ≥0 → ℝ≥0, ContinuousOn φ (Icc 0 s) ∧ StrictMonoOn φ (Icc 0 s) ∧ φ 0 = 0 ∧ φ s = t ∧ ∀ r ≤ s,
    S05.parentTrace (geometricMarks x y') g' (φ r) = S05.parentTrace (geometricMarks x y) g r ∧ (InTour g r ↔ InTour g' (φ r))

/-- **Q13, two targets agree until they are separated** (p. 64; same-field form of `S05.CountableTargetCoupling`).
from: Q13_chart, S41.Q7_target / P25 (`S10.L6_5_point`, level lines to two targets of one field), Q13_restart. -/
def Q13_target : Prop := ∀ (c : ℝ) (ν : Measure (ℂ × ℂ × ℂ)), TwoTargets ν → ∀ᵐ w ∂ν.prod (levelLaw c),
  let x := w.1.1; let y := w.1.2.1; let y' := w.1.2.2
  ∀ s, S05.targetCollar (S05.targetComponent (geometricMarks x y) (geo c x y w.2) s) y' →
    ∃ t, SameUntil x y y' (geo c x y w.2) (geo c x y' w.2) s t

/-- **Q13, after the separation**: `y'` lies on the boundary of ONE component which the exploration towards `y` cuts off, no loop filling. Before the
cut the two explorations agree; from the cut on the one towards `y'` is the exploration in this component, from the pinch point.
from: Q13_target, Q13_restart; the trunk to `y` touches the arc between `y'` and `y` on the side of `y'` (force -1 on both rays). -/
def Q13_fork : Prop := ∀ (c : ℝ) (ν : Measure (ℂ × ℂ × ℂ)), TwoTargets ν → ∀ᵐ w ∂ν.prod (levelLaw c),
  let x := w.1.1; let y := w.1.2.1; let y' := w.1.2.2; let d := geometricMarks x y; let g := geo c x y w.2
  ∃ n ch, S05.rawCut 2 d g n = some ch ∧ ch.positive = false ∧
    Free (signedExploration c x y w.2) ch.time ∧
    ∃ t, SameUntil x y y' g (geo c x y' w.2) ch.time t ∧
      Continues c w.2 x y' (geo c x y' w.2) t ch.chart (S05.incomingPrime d g ch) (S05.primePreimage ch.chart y')

/-! ## Consequences used elsewhere -/

/-- **The constant of a loop in RAW time**: read at the end of the loop.
from: Q13_stop (the end of the k-th tour longer than 1/m is a stopping time), `labelRule_revealed`, Q13_transport. -/
def Q13_constant_raw : Prop := ∀ z ∈ F04.positiveQuadrant, ∀ c, ∀ᵐ w ∂signedInputLaw z c,
  let F := signedExploration c w.1.1.2 w.1.2 w.2
  ∀ j ch, S05.rawCut 2 w.1 F.geometry j = some ch → ch.positive = true →
    (F.revealed ch.time).label (S10.cellIndexAt dWin (F.revealed ch.time) (ch.chart 0)) = cutConst c ch

/-- The law of the constants: a positive component has the inherited constant of S07, which is read at the QUANTUM time of the end of the loop.
from: Q13_constant_raw, Q17_return (S44StatementsContacts), Q13_transport (`constant_of`, proved in `S44Glue.lean`). -/
def Q13_constant : Prop := ∀ z ∈ F04.positiveQuadrant, ∀ c, ∀ᵐ w ∂signedInputLaw z c,
  let s := initialLaunch w.1 c w.2
  ∀ j ch, s.branch.exploration.offspring j = some ch → inheritedConstant s ch = cutConst c ch

/-- **Q13, fair signs**: `S43.U6_1a_signs`, stated there with its proof (sign of the first loop which separates the points; the trunk of a
component gives the induction). from: Q13_fresh, Q13_layer, Q13_chart, symmetry `h ↦ -h` in one component. -/
def Q13_signs : Prop := ∀ c : ℝ, S43.FairLabels dWin c

example (c : ℝ) (x y : ℂ) (τ : SignedRecord → ℝ≥0) (H : LocalAt c x y τ) : ∀ᵐ h ∂levelLaw c,
    S10.ValidLayer dWin ((signedExploration c x y h).revealed (τ (signedExploration c x y h))) := by
  filter_upwards [H.1] with h hh using hh.1

end CriticalFK.S44
