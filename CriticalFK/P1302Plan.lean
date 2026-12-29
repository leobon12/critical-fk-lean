import CriticalFK.P1302Uniform
import CriticalFK.P1302Cells
import CriticalFK.P1302Sizes
import CriticalFK.P1302PlacesFew
import CriticalFK.P1302Tied
import CriticalFK.P1302Block
import CriticalFK.P161
import CriticalFK.P73Proofs

/-! P1302: PLAN of the repaired exhaustion, six gaps. `P563.Gap6` is false for the present definitions as they were then; the two missing clauses are installed. `P1302Final` puts both together. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1302
open I01 P562

/-- The chart measure of size j on the charts with separate marks and disjoint pieces. -/
def properMeasure {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode)
    (bound j : ℕ) : Measure (Ω × MosaicMarks) :=
  (finiteChartMeasure p c bound j).restrict {z | Proper c (p.finite j z.1) (p.scale j) z.2}

/-- SIZES STAY IN A TUBE, sample by sample. At almost every (map, marks) there is one K
such that for all large j a chart of type c, IF it exists at size j, has perimeters, rims and outer counts
between P/K and K P, durations between T/K and K T (T = `peelingTime P`), first coordinates below K P.
The chart need not exist for all large j, so argue through the finitely many callers: a child above a
cutoff has a bounded size rank (`PrimaryLabels`: the nodes converge), hence each mosaic caller is one of
finitely many `finiteCaller`s, whose lengths and paths converge. Limits are positive before the
lifetime; `RingBalance` compares the two sides of a ring; marks avoid jump times, the lifetime and each
other for almost every seed; two large jumps have different limit times (J1). `|Y|` is bounded by
perimeters and rims. Files: I01DefsPrimaryExtraction, P661Node, P661Times, P1300Marks. -/
def Gap1 : Prop := SizesStay

/-- DISCREPANCIES ARE TIGHT. No extraction: a statement on `pairLaw P`. While the
sizes are in the tube K, outside of small probability inner minus outer count of every slice is at most
K' √P, the first run of the central ring is at most K', and no sweep cuts off point disks only. The ring of
the r-th large jump, r ≤ bound, has iid geometric runs tilted by f(inner)/f(outer), which is bounded in
the tube: Kolmogorov's maximal inequality for |S_i - i|. The first run has law (r+1) 2^(-r-2). A sweep has
at least T/K steps, each has a positive chance to cut off a disk of positive perimeter. Use `S08.L5_10d`,
`S08.E5_1`, `P1302.raw_law`, `P659.pairLaw_readCode`, `P1302.fresh`. -/
def Gap2 : Prop := DiscTight

/-- MASS OF A TREE OF CALLERS in one critical disk with fresh numbers. An upper bound,
no asymptotics. Addresses are lists of step numbers, prefix closed; `L a` steps are read at a, the disks
cut off at the steps `E a` are explored further. Induction over the tree: given the first L steps the
detached disks and the survivor are independent critical disks (`S08.L5_10b`, `S48.FiniteFresh`), the
factors f(end)/f(start) telescope (`S08.E5_1`), a fresh disk has its own source and list, a negative
child reads LATER entries of the inherited list, siblings read different entries, so each recorded entry
costs 1/rim. Coins of different rings are different. Compare the open gaps of `P657Plan` for
`S48.FanBranch` (whole paths; here they are stopped). -/
def Gap3 : Prop := FanMass

/-- FROM ONE DISK TO THE PALM MAP. Under `pairLaw P` the two sides of the ring are
independent critical disks with fresh numbers, the ring word is uniform: `S48.MixedCut` (proved, P659) with
`mixedCode`. The word may start inside of a red run, hence the factor (first run + 1) in `ringMass`; the
normalizing constant of `mixedCode` is bounded below. `mosaicCaller` descends by (kind, cutoff, rank),
which is a step number once the code is fixed (`entered`); different addresses are different callers by
the last clause of `finiteMosaicAdmissible`. The code reads no private seed of a retained disk
(`P1115Congr`, `P1118.listsOf_seeds`), so the seeds u of `ShadowAt` may be replaced by those of the map.
Files: P659Traces, P659CallerTrace, P659Descend, P564KeyCongr. -/
def Gap4 : Prop := FanMass → PeelingMass

/-- NOTHING IS FORGOTTEN. Deterministic, no law. A flag triangle lies in the cell of one
piece only; the regions of two callers are nested or disjoint, nested means that one address extends the
other (last clause of `finiteMosaicAdmissible`). So the covering clause gives: a step without a piece has no
triangle, neither its ring nor its child; every outer base lies in a slice of its ring. A piece behind a
terminal or inside of a sweep owns a dart or a triangle there (`P1300.ownedDarts`, `Apart`, `LiveSweeps`),
against `Proper`. Files: P659Placement, P659Located, P656Spatial, P551Partition. -/
def Gap5 : Prop := AllFilled

/-- SUM OF THE WEIGHTS over all codes with one key. Explicit sums, no map law. Recorded
words, runs, fillings appear once in `envelope`; the other fillings and runs sum to 1. Powers: a recorded
source or target costs 1/rim ≤ K/P; the central ring P^(-1) (`perimeterDensity`), its first run is at most
K; a designated jump c⁻² f(j) ≤ C/(T P), which pays the sweep before it and one coordinate; the other cuts
of clocks and rings are paid by `markUnit`; a free slice of n bases with given discrepancy has mass at most
C/√n (binomial coefficients). f(end)/f(start) is bounded in the tube. A forgotten step cuts off a disk
without a triangle (`Filled`): total weight θ₀ < 1, exponentially small in its perimeter, so also after a
polynomial loss each costs a factor θ. Callers without pieces have total weight at most 1.
Use `S08.L5_10e`, `P1302.raw_law`, `P529.ReferenceDecorationNormalization_of`, `P529.terminal_mass_sum`. -/
def Gap6 : Prop := WeightSum

/-- With the corrected definitions every realized chart is proper. -/
theorem proper_of_realized (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (h : c.Realized x P m) : Proper c x P m := by
  have h₂ : @P1300.ownedDarts = @MosaicPiece.ownedDarts := by
    funext x p
    cases hr : p.request <;> simp only [P1300.ownedDarts, MosaicPiece.ownedDarts, hr]
  refine ⟨?_, ?_⟩
  · have ht : ∀ a : MosaicRequest, times a = a.times := fun a => by cases a <;> rfl
    have hx : ∀ (r : ℕ) (a : MosaicRequest), markAxis r a = I01.markAxis r a := fun r a => by cases a <;> rfl
    intro i j a b hi hj lo hi' lo' hi'' k h1 h2
    rw [ht] at h1 h2
    rw [hx, hx]
    exact h.1.1.2.2 i j a b hi hj lo hi' lo' hi'' k h1 h2
  · rw [h₂]
    exact h.1.2.2.2.2.2.2.2.2.1.1

#print axioms fresh
#print axioms good_bound
#print axioms markCell_le
#print axioms reference_floor
#print axioms normalizer_tail
#print axioms peeling_of
#print axioms placesFew
#print axioms tubes_of
#print axioms not_Gap6
end CriticalFK.P1302
