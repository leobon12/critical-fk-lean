import CriticalFK.P1067
import CriticalFK.P1860Cut

/-! P1904, part 2 (deterministic): the point of the rim at which the length path crosses lies on the rim of the disk which is cut off there. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1904
open S07 P933

/-- What is used of one branch: it holds for almost every critical cut. -/
structure Fine (p : CutSample) : Prop where
  marks : P112.Marks p.1
  fair : P100.Fair p.2
  ends : P474.EndpointRegular p.2
  mono : Monotone (S05.quantumClock 2 p.1 p.2)
  matched : MatchedJumps (cutReadout 2 p)
  corner : CornerRegular (branchPath (cutReadout 2 p))
  contacts : ExactContacts (cutReadout 2 p)
  zero : (branchPath (cutReadout 2 p)).2.val 0 = P1860.sides p.1

variable {w : P474.FieldInput} {c : ℝ} {a : S07.Side} {u : ℝ} {t : ℝ≥0}

/-- Boundary values of the child lie on the rim of its region. -/
theorem image_rim (hd : P112.Marks w.1) (hg : P100.Fair (inputGeometry c w)) (R : P980.CrossingChild c a u w t) (q : ℝ) :
    R.ch.image q ∈ closure (S05.bornRegion w.1 (inputGeometry c w) (S05.rationalPoint R.index)) := by
  obtain ⟨hcut, -, er⟩ := P100.raw_iff.1 R.raw_eq
  have hchart : P112.Cht (S05.bornRegion w.1 (inputGeometry c w) (S05.rationalPoint R.index)) R.ch.chart := by
    rw [R.pinched, er]; exact hcut.chart hd hg
  have hsrc : R.ch.disk.2 ∈ S04.boundaryCircle := by
    rw [R.pinched]; exact (P112.pinch_run hd hg.1 hg.2 R.raw_eq).2.2.1
  have hq : R.ch.prime q ∈ S04.boundaryCircle := by
    rw [P474.offspring_prime R.offspring]; exact P91.label_mem _ hsrc _
  exact hchart.bdry hq

/-- The crossed point is a boundary value of the child. -/
theorem crossed_rim (F : Fine (S44.signedSample c w)) (hu : 0 < u) (hc : Crossing (P474.inputPath c w) a u t) (R : P980.CrossingChild c a u w t) :
    (parentComponent w.1).point (toBool a) u ∈ closure (S05.bornRegion w.1 (inputGeometry c w) (S05.rationalPoint R.index)) := by
  have hz : (P474.inputPath c w).2.val 0 = P1860.sides w.1 := F.zero
  have hi : sidePath (P474.inputPath c w) a 0 = coordinate a (P1860.sides w.1) := by unfold sidePath; rw [hz]
  have h1 : u < coordinate a (P1860.sides w.1) := hi ▸ hc.2.2.2 0 hc.1.1
  rw [← P1067.contact (z := P1860.sides w.1) hu h1 F.corner hi F.contacts hc R]
  exact image_rim F.marks F.fair R _

end CriticalFK.P1904
