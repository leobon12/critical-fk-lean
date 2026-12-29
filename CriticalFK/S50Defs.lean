import CriticalFK.S08DefsCuts
import CriticalFK.S41DefsLaws
import CriticalFK.S46Statements
import CriticalFK.P204Interface

/-! S50, definitions: the arcs of a loop.

**Start**: the cut records of S08 (`S08.CriticalCutIdentity`, the end of part E). They count ALL loops, on a sphere of area one, without area
marks, with a uniform phase. So of HF0 only the two length marks remain.

**The picture.** Two points `p, q` chosen by length on the loop `L`. Four curves from `p` to `q`, in cyclic order
`b | ξ | a | η | b`: the two arcs `b`, `a` of `L`; `ξ` in the first disk, `η` in the second, each an independent `SLE_4(-1;-1)`.
Between neighbours: chains of weight 1. The first disk is the region between `b` and `a`, the second the one between `a` and `b`; `M` between
`ξ` and `η`, `V` between `b` and `η`, `W` between `ξ` and `b`; and the sphere slit along `b` is the region "between `b` and `b`".

**All regions are read in the half-plane** by one notion, `View`: chart with 0 ↦ p, ∞ ↦ q, left ray ↦ left curve, right ray ↦ right curve, and
the canonical dilation of S41.
So the finished statements `S41.U4_*` on the half-plane apply to the slit sphere, and the sphere itself occurs once only (`F2_zip`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S50
open ST3 (LoopCollection Loop)
open S41 (Cut)

/-! ## Cut records of S08 -/

/-- `J` is a law of cut records as in `S08.CriticalCutIdentity`. -/
def IsCut (J : Measure S08.CutRecord) : Prop :=
  J.map Prod.fst = S08.decoratedLoopPalm (ST2.Pcrit : Measure ST2.State) (ST3.cle4Law : Measure LoopCollection) ∧
  J.map (fun r => (r.2.1, r.2.2.2)) = S08.decoratedPairLaw (S08.quantumPairLaw 2 S08.criticalPalmConstant)
    (ST3.nestedDiskLaw 1 zero_lt_one : Measure LoopCollection) ∧
  (∀ᵐ r ∂J, r.Valid 2) ∧ AEMeasurable Prod.fst J ∧ AEMeasurable (fun r => (r.2.1, r.2.2.2)) J

namespace Rec
/-- The sphere, the loop, the side of the first disk. -/
def state (r : S08.CutRecord) : ST2.State := r.1.1
def loop (r : S08.CutRecord) : Loop := r.1.2.2.1
def side (r : S08.CutRecord) : Bool := r.1.2.2.2
/-- Length of the loop. -/
def per (r : S08.CutRecord) : ℝ := r.2.1.1.1
/-- The first disk. -/
def disk (r : S08.CutRecord) : S04.DiskState := r.2.1.2.1.1
/-- The point of the loop at the fraction `t` of the length, counterclockwise around the first disk (which is on the left). -/
def point (r : S08.CutRecord) (t : ℝ) : Sph :=
  S08.closureExtension (r.2.2.1 false) (S04.boundaryLabel ((disk r).2.2 : Measure ℂ) (-1) t)
/-- Length on the loop, as a measure on the sphere. -/
def length (r : S08.CutRecord) : Measure Sph := ((disk r).2.2 : Measure ℂ).map (S08.closureExtension (r.2.2.1 false))
/-- The arc from `t` to `t + u`, with the first disk on its left. -/
def arc (r : S08.CutRecord) (t u : ℝ) : Curve := Curve.ofFun fun v => point r (t + u * v)
end Rec

/-! ## Two length marks -/

/-- A record with the numbers `t` (place of `p`) and `u` (from `p` to `q`), as fractions of the length. -/
abbrev Marks := S08.CutRecord × ℝ × ℝ
namespace Marks
/-- The arc `a` from `p` to `q`; the first disk is on its left. -/
def fore (z : Marks) : Curve := Rec.arc z.1 z.2.1 z.2.2
/-- The arc from `q` back to `p`, again with the first disk on the left. -/
def rest (z : Marks) : Curve := Rec.arc z.1 (z.2.1 + z.2.2) (1 - z.2.2)
/-- The curve `b`: the same arc, from `p` to `q`. -/
def back (z : Marks) : Curve := (rest z).rev
end Marks

/-- **The loops with two marks, each with the measure "length"** (total mass `per²` on each loop). -/
def marked (J : Measure S08.CutRecord) : Measure Marks :=
  (J.prod ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))).withDensity fun z => ENNReal.ofReal (Rec.per z.1 ^ 2)

/-! ## Regions between two curves -/

/-- `f` is a chart of the region `U` to the right of `l` and to the left of `r`, both from `x` to `y`. As `IGBlueprint.IsBetween`, but the
two curves may touch each other elsewhere (then `f` is not injective on the closure), and `l = r` is allowed: the slit sphere. -/
def IsGap (l r : Curve) (U : Region) (f : SphereMap) : Prop :=
  ChordChart f U l.start l.finish ∧ r.start = l.start ∧ r.finish = l.finish ∧ IsComp (l.trace ∪ r.trace)ᶜ U ∧
    bank f .left = l.openTrace ∧ bank f .right = r.openTrace

/-- The field `u` on the half-plane is the sphere `x` seen through `f`. As in `S08.InteriorCut`, a Möbius map `N` moves ∞ out of the region. -/
def SurfaceIn (x : ST2.State) (f : SphereMap) (u : HField) : Prop :=
  ∃ (N : Sph ≃ₜ Sph) (φ : ℂ → ℂ), ST2.IsMobius N ∧ DifferentiableOn ℂ φ H ∧ InjOn φ H ∧ (∀ z ∈ H, f (pt z) = N (pt (φ z))) ∧
    u = chg 2 hWin φ (ST2.localField 2 (ST2.recoordinate 2 x.1 N))

/-- **The region between `l` and `r` with the curve `k` in it, read in the half-plane** in the canonical chart. -/
def View (x : ST2.State) (l r k : Curve) (c : Cut) : Prop :=
  ∃ U f, IsGap l r U f ∧ SurfaceIn x f c.1 ∧ S41.medianRadius 2 c.1 = 1 ∧ halfChord c.2 ∧ c.2.Simple ∧ c.2.map f = k

/-! ## The sample -/

/-- Marks; the sphere with `b`; the slit sphere with the three lines `(ξ, a, η)`; the first disk with `ξ` and the second with `η`; `V` with `ξ`, `W` with `η`,
`M` with `a`. All except the first two parts are fields and curves on the half-plane. -/
abbrev Fan := Marks × (ST2.State × Curve) × (HField × S46.Triple) × (Cut × Cut) × (Cut × Cut × Cut)
namespace Fan
def marks (y : Fan) : Marks := y.1
def sphere (y : Fan) : ST2.State × Curve := y.2.1
/-- The sphere slit along `b`, and the lines in it. -/
def slit (y : Fan) : HField := y.2.2.1.1
def lines (y : Fan) : S46.Triple := y.2.2.1.2
def one (y : Fan) : Cut := y.2.2.2.1.1
def two (y : Fan) : Cut := y.2.2.2.1.2
def left (y : Fan) : Cut := y.2.2.2.2.1
def right (y : Fan) : Cut := y.2.2.2.2.2.1
def mid (y : Fan) : Cut := y.2.2.2.2.2.2
/-- The chain between `b` and `ξ`, the one between `η` and `b`. -/
def first (y : Fan) : Chain (Bead 2) := y.one.side 2 .left
def last (y : Fan) : Chain (Bead 2) := y.two.side 2 .right

/-- The parts belong together: one pair of curves `ξ, η` on the sphere, and all regions are read as said above. -/
def Valid (y : Fan) : Prop :=
  y.sphere = (Rec.state y.marks.1, y.marks.back) ∧ ∃ ξ η : Curve,
    let x := y.sphere.1; let b := y.sphere.2; let a := y.marks.fore
    View x b a ξ y.one ∧ View x a b η y.two ∧
    View x b b ξ (y.slit, S46.left y.lines) ∧ View x b b a (y.slit, S46.middle y.lines) ∧ View x b b η (y.slit, S46.right y.lines) ∧
    View x b η ξ y.left ∧ View x ξ b η y.right ∧ View x ξ η a y.mid
end Fan

/-- **The sample over `J`**: marks by length; `ξ` and `η` are lines `SLE_4(-1;-1)`, independent of each other and of all the rest. -/
structure IsFan (J : Measure S08.CutRecord) (P : Measure Fan) : Prop where
  base : P.map Fan.marks = marked J
  valid : ∀ᵐ y ∂P, y.Valid
  lines : P.map (fun y => ((y.marks, y.one.1, y.two.1), (y.one.2, y.two.2))) =
    (P.map fun y => (y.marks, y.one.1, y.two.1)).prod ((S41.trunkLaw 2).prod (S41.trunkLaw 2))

/-- `Given` for infinite measures: all non-negative tests, not only rectangles (which do not determine a measure without windows). -/
def Resamples {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] (P : Measure Ω) (F : Ω → X) (G : Ω → Y)
    (K : X → Measure Y) : Prop :=
  AEMeasurable F P ∧ AEMeasurable G P ∧ AEMeasurable K (P.map F) ∧ ∀ T : X × Y → ℝ≥0∞, Measurable T →
    ∫⁻ ω, T (F ω, G ω) ∂P = ∫⁻ ω, (∫⁻ y, T (F ω, y) ∂K (F ω)) ∂P

/-! ## Growing an arc until it leaves a ball -/

/-- `c` is the component of `(α ∪ β) ∩ B` which contains `α`, with the direction of `α`; `d` is the rest of the loop. -/
structure Grown (B : Window) (α β c d : Curve) : Prop where
  simple : c.Simple ∧ d.Simple
  comp : c.openTrace = connectedComponentIn ((α.trace ∪ β.trace) ∩ onSphere B) α.start
  inside : ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧ c.part s t = α
  ends : d.start = c.finish ∧ d.finish = c.start
  trace : c.trace ∪ d.trace = α.trace ∪ β.trace
  disjoint : Disjoint c.openTrace d.openTrace

/-! ## Loops, sides, levels -/

/-- The mean number of loops: counting measure on the loops of nested CLE4 on the sphere, averaged. -/
def loopMass : Measure Loop := (ST3.cle4Law : Measure LoopCollection).bind S08.loopCounting

/-- A wall without its auxiliary point: the loop, the side on the left (`true`: the one of ∞, as in `S08.sideDomain`), the level. -/
def code (W : S10.Wall) : Loop × Bool × ℤ := (W.loop, decide (W.left = S08.sideDomain W.loop true), W.level)

/-- The two levels of the parity `p` modulo 4, each with probability 1/2. -/
def levelLaw (p : Bool) : Measure ℤ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (if p then 0 else 1) + (1 / 2 : ℝ≥0∞) • Measure.dirac (if p then 2 else 3)

/-- A measurable way to write an oriented loop as a wall (of level 0). Only for loops which avoid ∞: for the others the side of ∞
is empty (H10, 1); they have `loopMass` 0. -/
def IsWallOf (w : Loop × Bool → S10.Wall) : Prop := Measurable w ∧ ∀ (L : Loop) (s : Bool), L.IsSimple → pole ∉ L.trace →
  (w (L, s)).loop = L ∧ (w (L, s)).leftPoint ∈ S08.sideDomain L s ∧ (w (L, s)).level = 0

/-- The `n`-th arc in the ball, and the rest of the loop. -/
def armPair (B : Window) (w : Loop × Bool → S10.Wall) (n : ℕ) (z : Loop × Bool) : Curve × Curve :=
  ((S10.arcAt B (w z) n).arc, S10.complementaryArm (w z) (S10.arcAt B (w z) n).arc)

/-! ## Checks -/

/-- Part E gives a law of records. -/
theorem critical_iff : S08.CriticalCutIdentity ↔ ∃ J, IsCut J := Iff.rfl
/-- The arc `b` ends where `a` ends. -/
example (z : Marks) : z.2.1 + z.2.2 + (1 - z.2.2) * 1 = z.2.1 + 1 := by ring
example (r : S08.CutRecord) : Rec.per r = r.2.1.1.1 := rfl
/-- The levels have the parity `p` in the sense of `S10.WallParity`. -/
example (p : Bool) : ∀ᵐ k ∂levelLaw p, k % 2 = (if p then 0 else 1) ∧ 0 ≤ k ∧ k < 4 := by
  unfold levelLaw
  rw [ae_add_measure_iff]
  constructor <;> refine Measure.ae_smul_measure ?_ _ <;> cases p <;> simp [ae_dirac_eq]

end CriticalFK.S50
