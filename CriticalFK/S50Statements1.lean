import CriticalFK.S50Defs
import CriticalFK.S41StatementsWeld

/-! S50, statements 1: two length marks (HF0), and the three conditional laws of the lines `ξ, a, η` (HF2). `J` is always a law of cut records of part E (`IsCut`), `P` the sample over it (`IsFan`).

Order of HF2. Surfaces: `F2_mid_in`, `F2_left_in`, `F2_right_in` say that one line in one region is independent of the surface of this region AND of the rest,
as abstract surfaces. Then `F2_slit` (rigidity in the half-plane), `F2_zip` (the slit is closed) and `F0_marks` say that the rest determines the sphere. Together:
`F2_mid`, `F2_left`, `F2_right`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S50
open ST3 (LoopCollection Loop)
open S41 (Cut)

/-! ## HF0: two marks -/

/-- **HF0, the sample exists**: the charts are Borel functions of the marks and the surfaces.
from: `S04.boundaryLabel` for a `S04.CircleLength`; the closed charts of the two disks in `S08.CutRecord.Valid`; `S41.Q3_chart` (canonical dilation, for all
dilations at once); `P204.slitChart_spec_of_simple` (chart of the slit sphere); regions between two of the curves: Jordan domains, or (`b`, `η` touch) the slit
half-plane; which lines touch: `S41.Q5_geometry`. A curve in a chart is a Borel function: Lusin-Souslin. -/
def F0_fan : Prop := ∀ J, IsCut J → ∃ P, IsFan J P

/-- **HF0, the two disks**: let the area `A` of the sphere be free, with the density `A⁻² dA`. Then the two disks, seen from `p` and `q`, have the law
`c ∫ dβ dα D_2(β,α) ⊗ D_2(α,β)`: a product, given the lengths `α` of `a` and `β` of `b`. (`l⁻⁵ · l² = l⁻³`, and `|D_2(α,β)| = l⁻²`; `S50Checks`.)
from: `S08.quantumPairLaw`, uniform phase; `S41.Q3_disk` (`D_2` is the disk with two marks chosen by length); scaling as in `S08.scalePair`;
`S41.beadAt`. -/
def F0_disks : Prop := ∀ J P, IsCut J → IsFan J P → ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ∀ G : Bead 2 × Bead 2 → ℝ≥0∞, Measurable G →
  ∫⁻ A in Ioi (0 : ℝ), ENNReal.ofReal (A ^ (-2 : ℝ)) *
      ∫⁻ y, G (Bead.of 2 (shift y.one.1 (Real.log A / 2)), Bead.of 2 (shift y.two.1 (Real.log A / 2))) ∂P =
    c * ∫⁻ l in S41.quadrant, (∫⁻ h, (∫⁻ h', G (Bead.of 2 h, Bead.of 2 h') ∂S41.beadAt 2 2 l.swap) ∂S41.beadAt 2 2 l)

/-- **HF0, the marks of the chart are fresh**: the three points 0, 1, ∞ of the sphere are area points which know nothing of the loop, of `p, q` and of the lines.
So the chart of the sphere may be chosen again, given all the rest.
from: `S01.U2_4_Resampling` (`ST2.ResamplingInvariant`), `S43.WholePlaneMobius`, `S49.E5_move`; surfaces and lines in the half-plane do not see the chart. -/
def F0_marks : Prop := ∀ J P, IsCut J → IsFan J P → ∀ T : (ST2.State × Curve) × (HField × S46.Triple) → ℝ≥0∞, Measurable T →
  ∫⁻ y, T (y.sphere, (y.slit, y.lines)) ∂P =
    ∫⁻ y, (∫⁻ m, T ((ST2.resampledState y.sphere.1 m, y.sphere.2.map (ST2.normalizingMap m).symm), (y.slit, y.lines))
      ∂ST2.threeAreaMarks (y.sphere.1.2 : Measure Sph)) ∂P

/-! ## HF2: one line, independent of its region and of the rest -/

/-- **HF2, the middle disk** (F2): the arc `a` in the region `M` between `ξ` and `η` is a line `SLE_4(-1;-1)`, independent of the surface `M` and of the two other
chains.
Proof: by C1 in both disks the four chains have the law `c ∫ dβ dX dα dY` of a product; the two chains at `a` are, by C1 backwards, the two sides of a line in a disk
`D_2(X,Y)`. The two configurations in `M` have the same pieces, so they are equal: here `a` must be a good curve in `M`.
from: F0_disks, `S41.C1`, `S41.U4_inverse`, `S41.U4_weldable`; local regularity of `a`: `S49.LoopsRemovable`, `S49.LoopNames` (whole-loop law), `P614.Regular` transported to the middle-disk chart.
Together with `P302.ae_nice`, use a common half-plane removable class (`P635.halfRegular_remClass`) for the mixed loop/SLE comparison. -/
def F2_mid_in : Prop := ∀ J P, IsCut J → IsFan J P →
  Resamples P (fun y => (Bead.of 2 y.mid.1, y.first, y.last)) (fun y => y.mid.2) fun _ => S41.trunkLaw 2

/-- **Two curves, one after the other** (deterministic): rigidity (`S41.U4_rigid`) when the seam is known to be removable only off a second set `A`, which is itself
removable. H06, F3: `ξ` is good off `a`, and `a` is good everywhere. The hypothesis on `φ` says that the homeomorphism made from the pieces carries `A` to `A'`.
from: the homeomorphism in the proof of `S41.U4_rigid` (`P436.glue_bij`, `P436.field_piece`, `P436.field_eq`), then `S41.PairRem` twice. -/
def F2_rigid : Prop := ∀ (x y : Anc.Weld) (A A' : Set ℂ), S41.Weldable2 x → S41.Weldable2 y → IsOpen (H \ A) →
  S41.PairRem (H \ A) x.c.finiteTrace y.c.finiteTrace → S41.PairRem H A A' → x.sides 2 = y.sides 2 →
  (∀ φ : ℂ → ℂ, φ 0 = 0 → ContinuousOn φ S41.closedH → BijOn φ S41.closedH S41.closedH → DifferentiableOn ℂ φ (H \ x.c.finiteTrace) →
    φ '' x.c.finiteTrace = y.c.finiteTrace →
    chg 2 (win (H \ x.c.finiteTrace)) φ y.h = restrictField (win (H \ x.c.finiteTrace)) x.h → MapsTo φ (H ∩ A) A') →
  ∃! t : ℝ, 0 < t ∧ y = x.dilate 2 t

/-- **HF2, the line `ξ`** (F3): in the region `V` between `b` and `η`, `ξ` is a line `SLE_4(-1;0)`, independent of the surface `V` and of the last chain.
Proof: the chain between `b` and `ξ` and the disk `M` are, by C2 backwards, the two sides of such a line in a surface `D_3(β,Y)`; in this reference surface put also
`a' = SLE_4(-1;-1)` between `ξ'` and the right ray. Then `a'` is a line `SLE_4(0;-1)` there (three level lines), so it is good.
from: F0_disks, F2_mid_in, F2_rigid, `S41.C1`, `S41.C2` (`back = false`, bank `.left`), `S46.TripleOfLines` (`middleGivenRight`), `S49.LoopsRemovable`, `S49.LoopNames`
(local regularity `P614.Regular`, transported to the chart; reference lines: `P302.ae_nice`, in the same half-plane removable class). -/
def F2_left_in : Prop := ∀ J P, IsCut J → IsFan J P →
  Resamples P (fun y => (Bead.of 2 y.left.1, y.last)) (fun y => y.left.2) fun _ => S41.lineTouching .left

/-- **HF2, the line `η`** in the region `W` between `ξ` and `b`: the mirror image. from: F2_left_in, with the two sides of the loop exchanged (`J` with the sides
exchanged is a law of cut records again: `S08.fairSide`, phase; the record of the other side) and `S41.Q3_reflect`; or the same proof. -/
def F2_right_in : Prop := ∀ J P, IsCut J → IsFan J P →
  Resamples P (fun y => (Bead.of 2 y.right.1, y.first)) (fun y => y.right.2) fun _ => S41.lineTouching .right

/-! ## HF2: the rest determines the sphere -/

/-- **HF2, rigidity of the slit sphere**: it is a surface on the half-plane, cut by `η` into `V` and the last chain, by `ξ` into the first chain and `W`, and by both into
the first chain, `M` and the last chain. One Borel function for each of the three ways.
from: `S41.U4_inverse` for the cuts `(slit, η)`, `(slit, ξ)`, and `(V, ξ)` for the third function. Goodness of `η`: it does not meet `ξ`, so near each of its points
in the open half-plane the slit sphere is `W`, where `η` is a line (F2_right_in, `P302.ae_nice`, `P302.Mild.mono`, `P302.Mild.image`); the same for `ξ` in `V`
(F2_left_in). `Weldable2`: equal lengths on both sides from `S41.Q6_match`, `S41.Q9_match`. -/
def F2_slit : Prop := ∀ J P, IsCut J → IsFan J P →
  (∃ g : Bead 2 × Chain (Bead 2) → HField × Curve, Measurable g ∧
    ∀ᵐ y ∂P, g (Bead.of 2 y.left.1, y.last) = (y.slit, S46.right y.lines)) ∧
  (∃ g : Bead 2 × Chain (Bead 2) → HField × Curve, Measurable g ∧
    ∀ᵐ y ∂P, g (Bead.of 2 y.right.1, y.first) = (y.slit, S46.left y.lines)) ∧
  ∃ g : Bead 2 × Chain (Bead 2) × Chain (Bead 2) → HField × Curve × Curve, Measurable g ∧
    ∀ᵐ y ∂P, g (Bead.of 2 y.mid.1, y.first, y.last) = (y.slit, S46.outside y.lines)

/-- The two banks of the slit are closed by length: the points `s` and `-t` of the real line are the same point of `b` exactly when they are at the same length
from 0. -/
def Zipped (h : HField) (f : SphereMap) : Prop := ∀ s t : ℝ, 0 < s → 0 < t →
  (f (realPt s) = f (realPt (-t)) ↔ S41.lenM 2 h (Ioc 0 s) = S41.lenM 2 h (Ico (-t) 0))

/-- The field of the sphere has no part on thin sets, in every chart. -/
def Tame (x : ST2.State) : Prop := ∀ N : Sph ≃ₜ Sph, ST2.IsMobius N → NegSobolev (1 / 8) (ST2.localField 2 (ST2.recoordinate 2 x.1 N))

/-- **HF2, the slit is closed** (deterministic): the slit surface determines the sphere with `b`, up to a Möbius map.
from: `f' ∘ f⁻¹` is a homeomorphism of the sphere, conformal off `b`, by `Zipped`; `S41.PairRem`, the two ends are removable points; `MoT.S16C7A.similarity`
(a homeomorphism of the sphere which is conformal off a removable set is a Möbius map, after a normalisation); field: `MoT.S15O1.field_unique`. -/
def F2_zip : Prop := ∀ (x x' : ST2.State) (b b' : Curve) (U U' : Region) (f f' : SphereMap) (h : HField),
  b.Simple → b'.Simple → pole ∉ b.trace → pole ∉ b'.trace → IsGap b b U f → IsGap b' b' U' f' → SurfaceIn x f h → SurfaceIn x' f' h →
  Zipped h f → Zipped h f' → S41.PairRem univ b.finiteTrace b'.finiteTrace → Tame x → Tame x' →
  S15O1.IsThin ⊤ b.finiteTrace → S15O1.IsThin ⊤ b'.finiteTrace →
  ∃ N : Sph ≃ₜ Sph, ST2.IsMobius N ∧ (∀ z ∈ closure half, f' z = N (f z)) ∧ b' = b.map N ∧
    ST2.FieldTransform 2 N (ST2.localField 2 x.1) (ST2.localField 2 x'.1)

/-! ## HF2: the three conditional laws on the sphere -/

/-- **HF2, `a` given the rest**: in the sphere slit along `b`, read in the half-plane, `a` given (sphere, `b`, `ξ`, `η`) is `SLE_4(-1;-1)` between `ξ` and `η`.
from: F2_mid_in, F2_slit, F2_zip (`Zipped`, goodness of `b`: local regularity in `S49.LoopsRemovable`, `S49.LoopNames`, `P614.regular_part`), F0_marks. -/
def F2_mid : Prop := ∀ J P, IsCut J → IsFan J P →
  Resamples P (fun y => (y.sphere, S46.outside y.lines)) (fun y => S46.middle y.lines) fun v => S46.middleKernel v.2

/-- **HF2, `ξ` given (sphere, `b`, `η`)**: the conditional law which `IGBlueprint.Bichord 4 S46.outerWord` asks of the left curve.
from: F2_left_in, F2_slit, F2_zip, F0_marks; `S41.lineTouching .left` in the domain between the left ray and `η` (a line which does not see the marks: `shoreLaw` of
`S46.outerWord`; dilations). -/
def F2_left : Prop := ∀ J P, IsCut J → IsFan J P →
  Resamples P (fun y => (y.sphere, S46.right y.lines)) (fun y => S46.left y.lines) fun v => shoreLaw 4 S46.outerWord (alongRay .left) v.2 true false

/-- **HF2, `η` given (sphere, `b`, `ξ`)**. from: F2_right_in, F2_slit, F2_zip, F0_marks. -/
def F2_right : Prop := ∀ J P, IsCut J → IsFan J P →
  Resamples P (fun y => (y.sphere, S46.left y.lines)) (fun y => S46.right y.lines) fun v => shoreLaw 4 S46.outerWord v.2 (alongRay .right) false true

end CriticalFK.S50
