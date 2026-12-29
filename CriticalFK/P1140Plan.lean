import CriticalFK.P1086Plan
import CriticalFK.P1140Topo
import CriticalFK.P202Lift
import CriticalFK.P204LocalRegularity
import CriticalFK.P38CompactMeas
import CriticalFK.P38WindowBoundary
import CriticalFK.P203SignedReadout
import ThickPoints.HaZero

/-! P1140: plan for the conditional characters of the actual labelled carpet (`P1086.Gap3`).

A side of a wall without the pole is a bounded disk, and its carpet is the canonical two-valued set.
The other side of `W` has the carpet of the side of the direct parent `P` which contains `W`
(`Par.carpet_eq`), and `P` is a counted wall as well. So its law is read at `P`, with the side of `P`
which contains the pole added. No comparison of rerooted trees is used. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1140
open S10 P801 P1086

/-- The wall around cell `i` of a layer in `V` whose outer height is `d`, named as in
`P203.nodeWall`. -/
def cellWall (d : ℝ) (V : Window) (A : Layer) (i : ℕ) : S10.Wall :=
  ⟨P38.compactJordanReader (P38.windowBoundary (cell V A i)),
    if d < A.label i then pole else pt (rationalPoint i), P203.midpointResidue d (A.label i)⟩

/-- What is needed about the actual carpet on a side without the pole. The label of the actual carpet
at EVERY rational point is the canonical label of the cell of this point (zero outside the cells). -/
structure InnerGood (x : PalmSample) (t : Side) : Prop where
  small : SmallCarpet ⊤ (carpetLayer x t).trace
  trace : (carpetLayer x t).trace = (sideLayer x t).trace
  label : ∀ n, (carpetLayer x t).label n =
    layerMean (sideWindow x.2 t) (sideLayer x t) (rationalPoint n)
  child : ∀ i, CellIndex (sideWindow x.2 t) (carpetLayer x t) i → ∃ q, ChildAt x t i q ∧
    q.1 = cellWall (x.2.datum t) (sideWindow x.2 t) (carpetLayer x t) i ∧
    realSideMean (liftAtWall x.1.1 x.2) q.1 q.2.opp = x.2.datum t

/-- The character at a wall on its side `t` without the pole and on the opposite side together, given
the wall and the labelled carpet of the side `t`. The test keeps off the carpet and the loop. -/
def TwoSideOff (Q : Measure WallSample) (t : Side) : Prop :=
  ∀ (φ : PlaneTest) (C : Set (S10.Wall × Layer)), MeasurableSet C →
    wallCampbell Q ((fun x => (x.2, carpetLayer x t)) ⁻¹' C) < ∞ →
    (∀ y ∈ C, pole ∉ y.1.side t ∧ tsupport φ ⊆
      (points (sideWindow y.1 t) \ y.2.trace) ∪ points (sideWindow y.1 t.opp)) →
    ∫ x in (fun x => (x.2, carpetLayer x t)) ⁻¹' C, cis (liftAtWall x.1.1 x.2 φ) ∂wallCampbell Q =
      ∫ x in (fun x => (x.2, carpetLayer x t)) ⁻¹' C,
        charGaussian ((∫ z, layerMean (sideWindow x.2 t) (carpetLayer x t) z * φ z) +
            x.2.datum t.opp * ∫ z in points (sideWindow x.2 t.opp), φ z)
          (greenCov (points (sideWindow x.2 t) \ (carpetLayer x t).trace) φ φ +
            greenCov (points (sideWindow x.2 t.opp)) φ φ) ∂wallCampbell Q

/-- The character on one side of a wall, given the wall and the labelled carpet of this side, for
tests which keep off the carpet. Both kinds of sides are allowed. -/
def PalmOff (Q : Measure WallSample) (s : Side) : Prop :=
  ∀ (φ : PlaneTest) (C : Set (S10.Wall × Layer)), MeasurableSet C →
    wallCampbell Q ((fun x => (x.2, carpetLayer x s)) ⁻¹' C) < ∞ →
    (∀ y ∈ C, tsupport φ ⊆ points (sideWindow y.1 s) \ y.2.trace) →
    ∫ x in (fun x => (x.2, carpetLayer x s)) ⁻¹' C, cis (liftAtWall x.1.1 x.2 φ) ∂wallCampbell Q =
      ∫ x in (fun x => (x.2, carpetLayer x s)) ⁻¹' C,
        charGaussian (∫ z, layerMean (sideWindow x.2 s) (carpetLayer x s) z * φ z)
          (greenCov (points (sideWindow x.2 s) \ (carpetLayer x s).trace) φ φ) ∂wallCampbell Q

/-- `P1086.FibreCharacters` only for tests which keep off all the traces in the event. -/
def OffCharacters (U : Window) (P : Measure (Fld U × Layer)) : Prop :=
  ∀ B : Set Layer, MeasurableSet B → ∀ φ : Test U,
    (∀ A ∈ B, Disjoint (tsupport φ) A.trace) →
    (∫ y in Prod.snd ⁻¹' B, cis (y.1 φ) ∂P) =
      ∫ y in Prod.snd ⁻¹' B, charGaussian (∫ z, layerMean U y.2 z * φ z)
        (greenCov (points U \ y.2.trace) φ φ) ∂P

/-- On a bounded side the actual labelled carpet is the canonical one. In a disk sample a.s.: the wall
is a node wall, its side the node domain, its direct children the walls of the child nodes with the
names `cellWall` (P203SignedReadout.nodeWall; midpointResidue has period 4λ in both heights), and the
layer trace lies in S10.fullCarpet, so U6_1c_disk gives SmallCarpet. Put this, with one real lift and
one multiple of 4λ for each wall, into one property of (local field, walls in the ball n+1): extend
P1139Disk.LocalFacts / Good and pass it to Q by P1139Transfer.transfer (any property is allowed). At a
counted wall P1139Bdry.lift_boundaryHeight and uniqueness of BoundaryHeight
(P38BoundaryAlignment) identify the local lift with liftAtWall; P38HeightShift moves the height by the
period; labels: P1138.label_eq, P205Level.level_unique. -/
def Gap1 : Prop := ∀ (p : Bool) (Q : Measure WallSample), Inputs p Q →
  ∀ᵐ x ∂wallCampbell Q, ∀ t, pole ∉ x.2.side t → InnerGood x t

/-- Exhaustion at the pole. This is P1064.Gap4 with the premises of `Inputs`; once that is proved it is
one line. StableDiskCouplings gives for each r, ε a buffer n such that for all large R, outside
probability ε, a node domain of the disk contains the ball r and lies in the ball n (marginal of
CommonSignedCell). The event is read from the walls in the ball n+1 and is Borel
(P209Names, P204ArmMeas); pass it to Q by P1139Transfer.transfer_bound, let ε → 0, and take all
integers r. -/
def Gap2 : Prop := ∀ (p : Bool) (Q : Measure WallSample), Inputs p Q →
  ∀ᵐ x ∂Q, RootExhaustion pole x.2

/-- Characters at a wall seen from its bounded side. Disintegrate (wall, lift, carpet) over the wall:
P1139Side.pair_one and P1112.prod_of_core give, for a.e. W, two independent Gaussian fields on the two
sides. By InnerGood the carpet layer is a measurable function of the canonical layer of the field on
side t (labels through layerMean at rational points), so for a.e. W the character on side t is
S43.U6_1a (TwoValuedMap; side_boundedDisk), and the opposite side is an independent factor. Split the
test into its two parts; greenCov of a set only sees the test there (P201Green, P201GreenB.gv_union).
Integrate over W again; measurability as in P209Disint and P201Cells. -/
def Gap3 : Prop := ∀ (p : Bool) (Q : Measure WallSample), Inputs p Q →
  (∀ s, AEMeasurable (carpetReadout s) (wallCampbell Q)) →
  (∀ᵐ x ∂wallCampbell Q, ∀ t, pole ∉ x.2.side t → InnerGood x t) →
  ∀ t, TwoSideOff Q t

/-- Change of the counted wall. If pole ∉ W.side s, use TwoSideOff at W. Else exhaustion and
`exists_par` give the direct parent P with side t; count W as the pair (P, cell index i). By
InnerGood.child, W = cellWall of (P.datum t, sideWindow P t, carpetLayer P t, i), and the lifts differ
by δ = P.datum t - W.datum s (P1017Geometry.actualLevel_change_lift, level_unique). By
`Par.carpet_eq` and `Par.child_cases` the carpet layer of W on side s is a measurable function of the
same data: same trace, labels P.datum t.opp - δ on the far side of P, old label - δ on the other
cells, 0 elsewhere. δ takes finitely many values. Apply TwoSideOff at P to the preimage event for each
t, i, and sum with wallCampbell = sum over slots. Measurability of cellWall: P38WindowBoundary,
P38CompactMeas, P1138Cells. -/
def Gap4 : Prop := ∀ (p : Bool) (Q : Measure WallSample), Inputs p Q →
  (∀ s, AEMeasurable (carpetReadout s) (wallCampbell Q)) →
  (∀ᵐ x ∂wallCampbell Q, ∀ t, pole ∉ x.2.side t → InnerGood x t) →
  (∀ᵐ x ∂Q, RootExhaustion pole x.2) →
  (∀ t, TwoSideOff Q t) → ∀ s, PalmOff Q s

/-- From the counted walls to almost every fibre. For the countable core of tests (P1112.core) and a
countable generating π-system of layer events, apply PalmOff on the Borel sets of (W, A) for which the
test lies in the side off the trace, and disintegrate with carpetKernel_joint; then all layer events
by the π-λ theorem. For any test φ cut the event B by the distance 1/k of φ from the trace: on each
part P1112.exists_core gives core tests in the 1/k-neighbourhood converging to φ, and the variance
P201.gv is continuous there (P209.sideWindow_adm). Let k → ∞. Measurability of mean and variance in
(W, A): P209Disint, P201Cells.meas_layerMean. -/
def Gap5 : Prop := ∀ (p : Bool) (Q : Measure WallSample), Inputs p Q →
  (∀ s, AEMeasurable (carpetReadout s) (wallCampbell Q)) →
  ∀ s, PalmOff Q s → ∀ (E : Set S10.Wall), MeasurableSet E →
  ∀ hf : wallCampbell Q (Prod.snd ⁻¹' E) < ∞,
  letI := carpetJoint_finite hf s
  ∀ᵐ W ∂(carpetJoint Q E s).fst, OffCharacters (sideWindow W s) (carpetFibre Q E s W)

/-- Tests which cross the carpet; one window, no walls. Remove from φ the grid pieces
(P200Grid.piece, sum_tile, piece_scaled) of mesh 2^(-n) near the trace; which pieces are removed is a
finite Borel partition of the layers, and on each part OffCharacters applies. SmallCarpet bounds the
number of pieces by 2^(n(2-d)), NegativeRegularity bounds the field on each by 2^(-n(2-ε)), so the
removed part tends to 0 (P200Grid.one_scale is the pattern). The mean converges because the labels are
bounded and the trace is null; the variance by an L² bound for tests in one compact set of an
admissible window: P201.gv_le_l2 has bounded windows; in general cover the compact set by finitely many
disks and use the Poincaré inequality on each with one fixed test. -/
def Gap6 : Prop := ∀ (U : Window) (c : ℝ) (P : Measure (Fld U × Layer)),
  LQGMetric.ZBAdmissible U → FibreGeometry U c P →
  (∀ᵐ y ∂P, SmallCarpet U y.2.trace ∧ NegativeRegularity y.1) →
  OffCharacters U P → FibreCharacters U P

/-- On both sides of almost every counted wall the carpet is small near every compact set. -/
theorem ae_small {p : Bool} {Q : Measure WallSample} (hg : P203.SphereGeometry p Q)
    (hI : ∀ᵐ x ∂wallCampbell Q, ∀ t, pole ∉ x.2.side t → InnerGood x t)
    (hR : ∀ᵐ x ∂Q, RootExhaustion pole x.2) :
    ∀ᵐ x ∂wallCampbell Q, ∀ s, SmallCarpet ⊤ (carpetLayer x s).trace := by
  refine (P208.ae_wallCampbell_iff Q _).2 ?_
  filter_upwards [(P208.ae_wallCampbell_iff Q _).1 hI, hR, hg.valid, hg.avoids_pole]
    with x hx hr hv hp W hW s
  by_cases hs : pole ∈ W.side s
  · obtain ⟨R, r, hRo, hRp, hRs⟩ := hr W.loop.trace (P209.isClosed_trace W.loop).isCompact (hp W hW)
    obtain ⟨P, t, h⟩ := exists_par hv hp hW hs hRo hRp hRs
    have h1 := (hx P h.occ t h.inn).small
    rw [carpetLayer_trace (x := (x, P)) hv h.occ] at h1
    rw [carpetLayer_trace (x := (x, W)) hv hW]
    change SmallCarpet ⊤ (pt ⁻¹' sideCarpet x.2 W s)
    rw [h.carpet_eq hv hp]
    exact h1
  · exact (hx W hW s hs).small

/-- The lifts at the counted walls are regular. -/
theorem ae_regular {p : Bool} {Q : Measure WallSample} (h : Inputs p Q) :
    ∀ᵐ x ∂wallCampbell Q, NegativeRegularity (liftAtWall x.1.1 x.2) := by
  have h1 := P202.ae_lift_regular
  rw [← h.geometry.field] at h1
  refine (P208.ae_wallCampbell_iff Q fun x => NegativeRegularity (liftAtWall x.1.1 x.2)).2 ?_
  filter_upwards [(P208.ae_wallCampbell_iff Q _).1 h.lift,
    ae_of_ae_map measurable_fst.aemeasurable h1] with x hx hJ W hW
  exact hJ _ (hx W hW).1

instance carpetKernel_markov (Q : Measure WallSample) (E : Set S10.Wall) (s : Side)
    [IsFiniteMeasure (carpetJoint Q E s)] : IsMarkovKernel (carpetKernel Q E s) := by
  unfold carpetKernel
  infer_instance

/-- Any almost sure property of wall, lift and carpet passes to almost every fibre. -/
theorem ae_fibre {Q : Measure WallSample} {E : Set S10.Wall} {s : Side}
    (hm : AEMeasurable (carpetReadout s) (wallCampbell Q))
    (hf : wallCampbell Q (Prod.snd ⁻¹' E) < ∞) {Φ : PlaneField × Layer → Prop}
    (h : ∀ᵐ x ∂wallCampbell Q, Φ (liftAtWall x.1.1 x.2, carpetLayer x s)) :
    letI := carpetJoint_finite hf s
    ∀ᵐ W ∂(carpetJoint Q E s).fst, ∀ᵐ y ∂carpetKernel Q E s W, Φ y := by
  let := carpetJoint_finite hf s
  have := P206.palm_standardBorel
  have := P206.wall_standardBorel
  have := P223.layer_standardBorel
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  have : IsFiniteMeasure ((wallCampbell Q).restrict (Prod.snd ⁻¹' E)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hr := hm.restrict (s := Prod.snd ⁻¹' E)
  have h1 : ∀ᵐ y ∂carpetJoint Q E s, Φ y.2 := by
    unfold carpetJoint
    rw [Measure.map_congr hr.ae_eq_mk]
    refine ThickPoints.Ha.ae_map_of_ae hr.measurable_mk ?_
    filter_upwards [ae_restrict_of_ae h, hr.ae_eq_mk] with x hx he
    rw [← he]; exact hx
  rw [← carpetKernel_joint Q E s] at h1
  exact Measure.ae_ae_of_ae_compProd h1

theorem Gap3_plan (h1 : CriticalFK.P1140.Gap1) (h2 : CriticalFK.P1140.Gap2)
    (h3 : CriticalFK.P1140.Gap3) (h4 : CriticalFK.P1140.Gap4) (h5 : CriticalFK.P1140.Gap5)
    (h6 : CriticalFK.P1140.Gap6) : CriticalFK.P1086.Gap3 := by
  intro p Q h hm E hE hf s
  let := carpetJoint_finite hf s
  intro hgeom
  have hI := h1 p Q h
  have hR := h2 p Q h
  have hoff := h5 p Q h hm s (h4 p Q h hm hI hR (h3 p Q h hm hI) s) E hE hf
  have hreg := ae_fibre (Φ := fun y => SmallCarpet ⊤ y.2.trace ∧ NegativeRegularity y.1) (hm s) hf
    (((ae_small h.geometry hI hR).mono fun x hx => hx s).and (ae_regular h))
  filter_upwards [hgeom, hoff, hreg] with W hW hO hr
  refine h6 _ _ _ (P209.sideWindow_adm hW.1 s) hW.2.2 ?_ hO
  have := P223.layer_standardBorel
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  have : StandardBorelSpace (Fld (sideWindow W s)) := LQGMetric.standardBorelSpace_distOn _
  have hrm : Measurable fun y : PlaneField × Layer => (restrictField (sideWindow W s) y.1, y.2) :=
    ((Lib.N2_3R.measurable_restrictField le_top).comp measurable_fst).prodMk measurable_snd
  unfold carpetFibre
  refine ThickPoints.Ha.ae_map_of_ae hrm ?_
  filter_upwards [hr] with y hy
  exact ⟨fun K hK _ => hy.1 K hK (subset_univ _), P204.negativeRegularity_restrict hy.2 _⟩

end CriticalFK.P1140
