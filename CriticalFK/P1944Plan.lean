import CriticalFK.P1944Kids
import CriticalFK.S02StatementsFinal
import CriticalFK.S10StatementsWalls

/-! P1944: **the plan for `P1854.Gap5`** (the births of the pair of fans are the callers of J'). PROVED here without
gaps: the tree of births (`P1944Tree`), disks which read a domain, regions and addresses (`P1944Read`), numbers and nodes, names (`P1944Slots`), the induction from
birth to birth (`P1944Walk`), all five clauses of `CallersAt` (`P1944Callers`), the null sets (`P1944Laws`, `P1944Kids`).
OPEN: the five pieces below. They do not depend on each other. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1944
open P1854

/-- **Chart: one step down.** No measures. The map of the child is `emb S τ A ∘ cht` on the closed disk (`P1944.step_eq`, `step_closed`, `Read.embed`), so it is
continuous there and `toMap` is not junk. Injective on the closed disk: `Read.inj`, and `cht` is injective there: on the circle by `P650.Fits.label` with `S07.JordanJump`
(`JumpGeometry`), inside by `Fits.conf`, a point inside and one on the circle have different images by the open mapping theorem.
`Fits`: composition of uniformizations, D' = the preimage of the region (open, `P223.Fits.coord_conf`). `pos`: a jump is not 0 (`exists_piece`). `liou`: `KidOK`
gives the disk of the piece; units: `P494.scaleDisk_eq`, length = size of the jump. `scalar`: `P650.fld` is the field read through `cht` minus `S44.cutConst 0 c`;
composition of `PullAdd` as in `P1946.pulls_move`. `NoPointPart` at the pole: `P231Point` (`noPoint_move`), generalised from automorphisms to a conformal map near one
interior point. -/
def Gap1 : Prop := ∀ (S : Scene) (τ : Tapes) (A : Adr) (D : Window) (m : ℝ) (T : Fld D) (i : ℕ) (c : S05.PinchDisk S05.D),
  StepFacts (smpAt S τ A) → Read S τ A D m T → piece (smpAt S τ A) i = some c →
    ∃ D' : Window, points D' = pt ⁻¹' (emb S τ (A.1,A.2 ++ [i]) '' Metric.ball 0 1) ∧ D' ≤ D ∧
      Read S τ (A.1,A.2 ++ [i]) D' (m + S44.cutConst 0 c / S10.heightGap) (restrictField D' T)

/-- **Family: fresh children and rays.** Below a birth B the address B ++ r lives on the rim of B; its sample runs to the first target which is left. Follow one
target j down its chain of addresses: as long as j is left, the ray from the source of B to j goes on as the ray of the sample or forks off at a negative jump:
`P1854.ForkFacts` (`Follows`), proved for all addresses at once from `S44.Q13_target`, `S44.Q13_fork` with the null sets of `ChainAt.sample` and `ChainAt.next`
(as in `P1854.Gap4`, P1943). `down`: the piece i at B ++ r is a piece of the ray to the first target there. `up`: a new piece of the ray to j is cut off before j
leaves the rim: the first index which is left strictly increases, so after at most j forks j is the first. New (no old rim): `S48.Rim.pass`, `Rim.whole`
against `S10.originalTargets`. Before the fork the pieces agree: same increments, same trunk. -/
def Gap2 : Prop := (∀ a, ChainAt a) → ∀ᵐ ζ ∂seedLaw, ∀ B, Born ζ.1 ζ.2 B → Family ζ.1 ζ.2 B

/-- **Rays and sweep in one disk.** A free field with boundary value 0 in the unit disk and a dense set of uniform targets, independent of it. The positive pieces of
the branches and the negative ones without old rim are the cells of the second half layer: `S10.P6_7_capture` (finite capture, converse) with the constant 0,
`S10.P5_7_line`, `S10.D6_6`, `S10.L6_5` (see `P212.P6_7_capture_of`, `P1853Tour`). Label of the cell: 0 for a return, -2 or 2 for the inside of a loop, by the
side of the jump (`S44.cutConst`, `K13.side_rule`). Dense targets: `P652.marks_dense`; marks and disk give any source and targets on the circle, the field does not see
them (Fubini). -/
def Gap3 : Prop := ∀ᵐ x ∂germLaw.prod markLaw, Shown x.1.1 x.1.2 x.2

/-- **Covariance of the sweep.** For a fixed chart q of a domain D, almost every free field h in the disk has its first two half layers mapped by q to those of the field
T in D which q reads as h + k: `P227.chart_layer`, `P1864.chart_full`, `P227.halfLayer_shift`, `P223InvSweep`; the cells of mapped sets are mapped. Then Fubini:
the field at A is independent of the chart at A (`ChainAt.fresh`, `IsScene.free`), measurable form as in `P1864LayerAe`. T is given by its reading off the pole (`Read.scalar`, `P227.Tame`). -/
def Gap4 : Prop := (∀ a, ChainAt a) → ∀ Λ, IsScene Λ → ∀ᵐ p ∂Λ.prod tapesLaw, ∀ (A : Adr) (D : Window) (k : ℤ) (T : Fld D),
  P227.Tame (chartAt p.1 p.2 A) D → Read p.1 p.2 A D k T → Twin (chartAt p.1 p.2 A) (giftAt p.1 p.2 A).field D k T

/-- **Walls of the signed field as a tree.** Fair fields (`P231.ae_fair`, `P209.ae_nice`, lifts `P208.selected_liftAtWall_of`). `tame`: `P227Tame`, `P227.walls_ae`.
`int`: `P231.present_int`. `live`: `P1864.live_mean`, `P231.active_not_wall`. `term`: `P231.terminal_wall`, the mean of the side by the label; left is the lower
side (`K13.side_rule`). `same`: two lifts of J' on a connected set differ by a constant, `P231.lifts_on`, `P1901Shift`. `name`: `P1853.slot_unique`, `P1853.odd_slot`.
`ind`: induction on the number of walls between the central wall and W (`P209.sep_finite`), below one side on the length of the address; every direct child is a
finished node (`S10.ReachesOriginalChildren`, `P1864.plate_end`). -/
def Gap5 : Prop := S10.P6_1 → ∀ᵐ J ∂S10.auxiliaryLaw, ∀ r R, S11.comparisonWalls J r = some R → S10.WallParity false R → WallTree J r

/-- **The plan.** -/
theorem callers_plan (c0 : CriticalFK.P1854.Gap1) (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (g1 : CriticalFK.P1944.Gap1)
    (g2 : CriticalFK.P1944.Gap2) (g3 : CriticalFK.P1944.Gap3) (g4 : CriticalFK.P1944.Gap4) (g5 : CriticalFK.P1944.Gap5) : CriticalFK.P1854.Gap5 := by
  intro Λ h hN
  filter_upwards [world_ae hC h6 c0 g1 (g2 c0) g3 (g4 c0 Λ h) (g5 h6) h hN] with p hp
  exact callers_of hp

end CriticalFK.P1944
#print axioms CriticalFK.P1944.callers_plan
