import CriticalFK.P2063Slices
import CriticalFK.P2063Hit
import CriticalFK.P2063Root

/-! P2063, plan: `P2011.Gap2` from four pieces about the root caller of one side and its children in the placements of the coupling (`Coupled`, no
drawing and no paired sample is left in them). Proved here: identification of the drawing, whole disk, rim, path, sizes, mesh, all clauses `jump` and `kid`
from the pieces, all statements about points outside. `Gap2_repaired` needs no `Gap1`. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2063
open I01 P579 P1491 P2011 S48

/-- THE RINGS OF THE ROOT CALLER ARE BALANCED (`Coupled.Slices`). Then the proof has three lines: `intro Ω Z _ _ _ _ T Φ _ _; exact .of_forall fun q S red =>
slices_of S S.run.frames.2.1 red` (`P2063Slices.slices_of`).
Without the repair the statement is believed to be true, but the proof is long: an unbalanced ring of macroscopic size would turn the labels of the rim
of the child; the split points of the explorations of the child lie dense on its rim, their numbers are known from the clause `path` of `S48.CallerNear` at the
child and their places from the cells of the grandchildren, so the labels are not turned. The repair is the right way: `P2062Estimates` line 149 calls `P660.placed` with
`B = SlicedUpTo` already and drops the event; `P2062Run.run_remark` has to carry it along (the marks are not read), `P2064` does not read the field. -/
def Gap1 : Prop := Almost fun S red => S.Slices red

/-- THE STEP OF A FIXED JUMP (`Coupled.StepAt`). The child number `i` of the root caller is detached by a step which matches the jump of rank `i`, side by side.
Proof. (1) The child `d` at `[i]` exists and `|d| / K → c'.perimeter > 0` (`K` = perimeter of the root caller): `S.run.placed` at `[]` and `[i]`, as in
`P2063Kids.kid_ratio`. It is not the terminal caller (`P1380.terminal_small`), so it comes from a step `u` of `callerTrace` (`P1380.from_trace`, there for `requestTrace`;
`P1702Area.side_caller`, `P1374.side_caller` for the addresses); choose `σ j = u`. (2) Children after `l h` are small by the last clause of `PathNearLate`
at `take u` and `take (u+1)`, so `u` is early. (3) By `Slices` (whole ring) the increment of `u` is near to plus or minus the child size; `P488.step_jump` gives a jump of the limit path at
a time near `stepTime u`, same side, nearly the same size. (4) Only one jump has the size of rank `i`: `P1379.isolated`, `P660.rankSet_ae`, `P1178.regularPair_ae`,
`P156.bigTimes_finite`. (5) `sideLeft`: the estimate `h3` inside the proof of `P488.step_jump` (left limits, `P163.timeChange_left_close`). -/
def Gap2 : Prop := Almost fun {_ _} _ _ {_ Φ q} S red => S.Slices red → ∀ i c', (stepOf Φ q red).piece (bySize (stepOf Φ q red).path i) = some c' →
  ∃ σ, S.StepAt red i c' σ

/-- THE RIM OF A CHILD BEHIND A BRIDGE (`Coupled.KidRim`, negative jump). Proof. (1) The step `σ j` is a bridge on the side `a`, since the jump is negative (`P489.exists_isJ`,
`IsJ.neg`). The slots of the child are the slots of the frontier of the state `σ j` of heights between `sidePath` and `sideLeft` (`P1193.childSpot` says which: left
`d.left - 1 - h`, right `h - (d.right - j)`; `P799.BridgeBoundaries`, `P1230`), and one new edge at an end. (2) `P1491.LabelFine` in the frame of the capped disk (carry it to `S.H`
with `P660.Beside` as in `P2063Root.root_slot` or `P2064Mate.term_dart`) puts the occurrence of height `h` near `Bstate a t post h'`; the side length tells that `(t, post)` comes from before the
jump. (3) `P2064Limit.label_lim` with a subsequence argument: the place is near `Bstate a c'.time false x`. (4) `P489.IsJ.state_neg`: this is `c'.image (x - sidePath)`,
turned according to `S48.forward`. The end slots follow by continuity and small flags. -/
def Gap3 : Prop := Almost fun {_ _} _ _ {_ Φ q} S red => ∀ i c', (stepOf Φ q red).piece (bySize (stepOf Φ q red).path i) = some c' → c'.positive = false →
  ∀ σ, S.StepAt red i c' σ → S.KidRim red i c'

/-- THE RIM OF A CHILD INSIDE OF A RING (`Coupled.KidRim`, positive jump). Proof. (1) The step `σ j` is a face step on the side `a` (`P489.IsJ.posi`). The new slots of the state
`σ j + 1` have heights from `sideLeft` to `sidePath`; as in `Gap3` with `LabelFine` and `P2064Limit.label_lim` for the state AFTER the jump they lie near `Bstate a c'.time true x`, and
`P489.IsJ.state_pos'` gives `c'.image (x - sideLeft)`. (2) The inner triangles over a short set of outer ones: `P1172.Family.ring` in `DartFine` makes the slice small
(`I01.facePanel`, `P1343Ring.label_sits`, `P2064Draw.ring_corner` for the vertices of the child in it), so the slot `l` of the child lies near the outer slot under it. (3) By `Slices` the number of
this outer slot is `l` up to `ε K` (monotone in `l`), in the direction of `S48.forward`: `P1172.baseNumber`, `I01.faceBase`. The modulus of `DartFine`: `P1172.fineAt_mono`, `P1172.modulus`. -/
def Gap4 : Prop := Almost fun {_ _} _ _ {_ Φ q} S red => S.Slices red → ∀ i c', (stepOf Φ q red).piece (bySize (stepOf Φ q red).path i) = some c' →
  c'.positive = true → ∀ σ, S.StepAt red i c' σ → S.KidRim red i c'

section
variable {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- All clauses where the rings are balanced. -/
theorem clauses_ae (hM : CriticalFK.S48.FanMesh) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (hΦ : IsFan Φ) (h0 : Φ.start = none) :
    ∀ᵐ q ∂pairFanLaw Φ, ∀ (S : Coupled Φ q) (red : Bool), S.Slices red → Clauses S red := by
  filter_upwards [nice_ae hΦ, deep_ae hM hΦ, marks_ae hΦ, g2 Ω Z T Φ hΦ h0, g3 Ω Z T Φ hΦ h0, g4 Ω Z T Φ hΦ h0] with q a1 a2 a3 b2 b3 b4 S red hS
  have hR := rim_of h0 S red a1.1 (a3 red)
  have hK : ∀ i c', (stepOf Φ q red).piece (bySize (stepOf Φ q red).path i) = some c' → S.KidRim red i c' := fun i c' hc => by
    obtain ⟨σ, hσ⟩ := b2 S red hS i c' hc
    cases hp : c'.positive with
    | false => exact b3 S red i c' hc hp σ hσ
    | true => exact b4 S red hS i c' hc hp σ hσ
  exact ⟨hR, far_of S red (a2 red) hR, fun i c' hc => (b2 S red hS i c' hc).imp fun σ hσ => ⟨hσ, balanced_of S red a1.1 hS hc hσ⟩, hK,
    fun i c' hc => kidFar_of S red a1.1 (a2 red) hc (hK i c' hc)⟩
end

/-- **`P2011.Gap2` for the repaired `Run`**: the event `P1311.SlicedUpTo` of `P660.placed` is a hypothesis on the scene. -/
theorem Gap2_repaired (hM : CriticalFK.S48.FanMesh) (g2 : CriticalFK.P2063.Gap2) (g3 : CriticalFK.P2063.Gap3) (g4 : CriticalFK.P2063.Gap4) :
    ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
      IsFan Φ → Φ.start = none → ∀ᵐ q ∂pairFanLaw Φ, ∀ S : Scene Φ q, (∀ ε > 0, ∀ᶠ j in atTop, P1311.SlicedUpTo ε (S.P j) (S.x j)) →
        ∃ σ, S.EarlyAt σ := by
  intro Ω Z _ _ _ _ T Φ hΦ h0
  filter_upwards [nice_ae hΦ, clauses_ae hM g2 g3 g4 hΦ h0] with q a1 a2 S hS
  exact early_of S a1.1 a1.2 (a2 _ _ (slices_of (ofScene S) hS _))

/-- **The target from the four pieces.** -/
theorem Gap2_plan (hM : CriticalFK.S48.FanMesh) (h1 : CriticalFK.P2063.Gap1) (h2 : CriticalFK.P2063.Gap2) (h3 : CriticalFK.P2063.Gap3)
    (h4 : CriticalFK.P2063.Gap4) : CriticalFK.P2011.Gap2 := by
  refine gap2_of_clauses ?_
  intro Ω Z _ _ _ _ T Φ hΦ h0
  filter_upwards [h1 Ω Z T Φ hΦ h0, clauses_ae hM h2 h3 h4 hΦ h0] with q a1 a2 S red
  exact a2 S red (a1 S red)

end CriticalFK.P2063
#print axioms CriticalFK.P2063.Gap2_repaired
#print axioms CriticalFK.P2063.Gap2_plan
