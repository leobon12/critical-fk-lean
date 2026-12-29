import CriticalFK.S48DefsSphere

/-! S48, from one disk to the marked spheres of exact size. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S48
open S09

/-- **R0.** Nearness off the image of one piece is an event up to null sets (as `NearMeasurable`); used to get the
measurable set `U` of `Outside.Good` from an almost sure statement.
from: the inputs and the method of NearMeasurable. -/
def NearOffMeasurable : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (T : TreeSpace Ω), IsDiskTree T → ∀ (j : ℕ) (ε : ℝ), 0 < ε →
    ∀ D : S08.Filling,
      NullMeasurableSet {ω | NearOff ε (T.map ω j '' Metric.closedBall 0 1) D (T.disk ω)} T.law

/-- **R1, p. 83.** One small open piece, fresh given the outside on both sides. The piece is the first jump of size in
`(δ, 2δ)`, chosen by the limit path alone. The kernels depend on `ε`; the constant `c` is a lower bound of its length.
`U`: the sample and the outside are not yet close; `W`: vertices of the finite disk with far labels are equal, or the
filling has a large pinch (tested with the labels of an independent reference sample in `Out`). Areas outside: `N u + V(C) u` has the limit law of `a + s² A` with conditionally
independent second terms, and `liminf N u ≥ a`.
from: CapSphere (exact caps for LevelMap and LevelLifts; P493), StepOpen (with DiskTheorem for `Coupled`), StepConsistency, StepArea (method), LevelMap, LevelLifts,
NearHomeomorphism, LevelNear, UnpinchedFrame, NearOffMeasurable, S09.L5_12_fresh, S09.WeakAreaTransfer, S07.L5_1 (jumps). -/
def ReservoirTheorem : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : TreeSpace Ω), IsDiskTree T →
    ∀ ε > 0, ∃ c > 0, ∀ δ > 0, ∀ᶠ k in atTop, ∃ O : Outside Ω, O.Good T ε c δ k

/-- **E1, p. 84.** Exact volume, both sides at once. The outside of the open piece of the tested side is reweighted by the
local limit density; the bad events are bounded with the ONE-SIDED bounds, whose constant depends on `a` only,
before the constants are chosen in the order `ε`, `c(ε)`, `δ(c)` (also the error of DiskTheorem on the other disk), `n`. The root label `u` is uniform.
from: ReservoirTheorem, DiskTheorem, TreeExists, S09.ReservoirLocalLimit, S09.ScaleDensityIdentity, S09.U5_18a,
S03.U3_ringConcentration, P191.marked_blue_bound, P191.red_side_bound, S08.U5_9_measurable, S04.U4_3_intrinsic_version. -/
def ExactPairs : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∀ side : Bool, ∀ ε > 0, ∀ᶠ n in atTop,
    P191.CoupledUpTo ε (normalizedFinite (codeWindow a b side n)) (normalizedFinite (pairWindow a b)) (PairNear ε n)

/-- **E2a.** The frame of a filling extends over the half ring of the cut sphere. Deterministic; the wedges of the ring
at the vertices of the filling are put into the neighbouring ring triangles of the frame.
from: CapSphere, S03.U3_ring, X-Schoenflies (P30, F06), ST4.FiniteSetup. -/
def CollarTransfer : Prop :=
  ∀ (x : FiniteMarked) (t : ST1.Flag x.1.1) (c : P191.CutCode) (e), CutDarts x t c e → 0 < c.1.1 → 0 < c.1.2 →
    ∀ (side : Bool) (F : Frame (codeDisk c side)), ∃ G η, Collar x c e side F G η

/-- **E2b.** Slots run counterclockwise, so a frame with near boundary labels preserves the orientation.
from: S09DefsPlacements (PositivePlacement), S03DefsTutte (`tutteNext` runs clockwise), degree of circle maps. -/
def BoundaryOrientation : Prop :=
  ∀ y : LoopDisk, RegularDisk y → ∃ ε > 0, ∃ K : ℕ, ∀ (D : S08.Filling) (F : Frame D), K ≤ D.1 →
    BoundaryNear ε F y → PositivePlacement (capSample F.cap) F.place

/-- **E3, p. 85.** Lengths of the loops inside of a side, on the sphere and in the side disk.
from: S08.P5_9, P189 (S09.GoodReading, ProperPair), S04.U4_3_intrinsic_version. -/
def LengthAgreement : Prop :=
  ∀ J : Measure S08.CutRecord, J.map Prod.fst = S08.decoratedLoopPalm (ST2.Pcrit : Measure ST2.State)
      (ST3.cle4Law : Measure ST3.LoopCollection) →
    J.map (fun r => (r.2.1, r.2.2.2)) = S08.decoratedPairLaw (S08.quantumPairLaw 2 S08.criticalPalmConstant)
      (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection) →
    AEMeasurable Prod.fst J → AEMeasurable (fun r : S08.CutRecord => (r.2.1, r.2.2.2)) J →
    (∀ᵐ r ∂J, r.Valid 2) →
    ∀ᵐ r ∂J, (∀ side, RegularDisk (sideDisk (r.2.1, r.2.2.2) side 0)) ∧
      ∀ (side : Bool) (i : ST3.Occurrence (r.2.2.2 side)) (j : ST3.Occurrence r.1.2.1),
        (ST3.occurrenceLoop j).trace = S08.closureExtension (r.2.2.1 side) ''
          {z : ℂ | OnePoint.some z ∈ (ST3.occurrenceLoop i).trace} →
        intrinsicLength r.1.1 (ST3.occurrenceLoop j) =
          r.2.1.1.1 * cutLength (sideDisk (r.2.1, r.2.2.2) side 0).1.1 (ST3.occurrenceLoop i)

/-- Flags which are small in the disc: the star adds only a thickening (P486). -/
theorem flagStar_subset {D : S08.Filling} (F : Frame D) {ε : ℝ} (h : FlagsNear ε ∅ F) (S : Set ST3.Sphere) :
    flagStar F S ∩ closedDisc ⊆ Metric.thickening ε S := by
  rintro z ⟨hz, hd⟩
  simp only [flagStar, mem_iUnion, mem_ofPred_eq] at hz
  obtain ⟨t, ⟨w, ⟨q, rfl⟩, hw, hq⟩, p, rfl⟩ := hz
  rcases h t with h | h
  · exact Metric.mem_thickening_iff.2 ⟨_, hw, h p q hd hq⟩
  · exact (InsideOne.empty h).elim

/-- The star is closed, so `AreaNear` applies to it (P486). -/
theorem flagStar_closed {D : S08.Filling} (F : Frame D) (S : Set ST3.Sphere) : IsClosed (flagStar F S) := by
  refine (Set.toFinite _).isClosed_biUnion fun t _ => ?_
  have : CompactSpace ST1.Triangle := inferInstance
  exact (isCompact_range (F.place.continuous.comp
    (continuous_quot_mk.comp (continuous_const.prodMk continuous_id)))).isClosed

/-- **E4, p. 85.** Along subsequences the marked spheres have one coupling in which both sides become near. This replaces
`P191.SideCoupling` (which would need the measurability of its event). For the fair side `true` the pair is
exchanged (its law is symmetric): side `false` of a code always goes to `S08.sideDomain _ false`. The three marked
points are coupled last, by the areas.
from: ExactPairs, CollarTransfer, BoundaryOrientation, LengthAgreement, P191.marked_cut_law, S08.P5_9, S02.CLE4SphereLaw, P191.couple_sequence, P192.ae_map_push,
P191.exists_correction, P191.exists_frame, S03.U3_ring. -/
def SidesAlong : Prop :=
  ∀ a b : ℝ, 0 < a → a < b →
    sphereMarkedLaw {y | intrinsicLength y.1.1.1 y.2.1 = a ∨ intrinsicLength y.1.1.1 y.2.1 = b} = 0 →
    sphereWindowLaw a b univ ≠ 0 → ∀ r : ℕ → ℕ, StrictMono r → ∃ s : ℕ → ℕ, StrictMono s ∧
      ∃ Q : Measure ((ℕ → FiniteMarked) × SphereMarked), IsProbabilityMeasure Q ∧
        (∀ j, Q.map (fun x => x.1 j) = normalizedFinite (finiteWindowLaw a b (r (s j)))) ∧
        Q.map Prod.snd = normalizedFinite (sphereWindowLaw a b) ∧
        ∀ᵐ x ∂Q, ∀ ε > 0, ∀ᶠ j in atTop, P191.SidesNear ε (x.1 j) x.2

/-- The darts of a cut sphere exist. -/
theorem cutDarts_of_ringCut {x : FiniteMarked} {t : ST1.Flag x.1.1} (hb : t.2 = false) (ht) (c : P191.CutCode)
    (h : S03.IsRingCut ⟨x.1.2.1, x.2.1, t, ht⟩ c.2.1 c.2.2.1 c.2.2.2) : ∃ e, CutDarts x t c e := by
  obtain ⟨h1, h2, T, e, e1, e2, e3, -, h0, f, f1, f2, f3, i, hi, f4⟩ := h
  refine ⟨e.symm.trans f, hb, h0, Prod.ext h1 h2, ht, fun a => ?_, fun a => ?_, fun a => ?_, i, hi, f4⟩
  · obtain ⟨a, rfl⟩ := e.surjective a
    rw [← e1]; simp [f1]
  · obtain ⟨a, rfl⟩ := e.surjective a
    rw [← e2]; simp [f2]
  · obtain ⟨a, rfl⟩ := e.surjective a
    rw [← e3, f3]; simp

end CriticalFK.S48
