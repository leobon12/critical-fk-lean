import CriticalFK.P800Route

/-! P800: independent missing steps for the conditional filling law.
The measurable readouts, removal of the stopped survivor, and transport to
any measurable word-preserving record are already proved. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P800
open I01 S48 P657

/-- Compare physical signs with fresh chronological coins on one fixed disk.
Use P656.assemble/event_lift/complete_face and P659.loopKey_iff (P659Loops)
to show that each face reads a previously unread complete loop. Apply
P392.FreshQueryProduct_of (P392Fresh), or its finite cylinder argument;
include the final failed query and integrate out unused bridge coins. Use
P480.ex_eq with P656.CallerExplores_of; routeReadout_congr/measurable are proved.
This statement contains no Boltzmann mixture or root tags. -/
def Gap1 : Prop := PhysicalRouteLaw

/-- Mix the fixed-disk comparison after conditioning on the root numbers.
The route reads only coordinates (0,[],i), by routeReadout_congr; the source
and targets read (1,key,0), (2,key,j). Use P348.infinitePi_reindex and
P657.numbersAt_law to separate these even though key depends on the disk.
First-hit sampling supplies a distinct eligible target almost surely.
Use P651.boltzmann_reroot and core_detached (P800Padding), then integrate. -/
def Gap2 : Prop := PhysicalRouteLaw →
  ∀ k, 2 ≤ k → ∀ w, ValidWindow k w →
    (fanLaw k).map (fun x => (observation w x,fillings w x)) =
      ((fanLaw k).map (observation w)).bind (markedKernel Prod.fst)

/-- Recover each root tag from the split, word, source and full target list.
Initialize abstract boundary positions from the source rotation and target;
track surviving original positions through S08 slot updates. Use
P799.bridgeBoundaries_of (P799Boundary), P656.face_boundary/face_new_slots
(P656JoinBoundary) and P799.oldBoundary_after to exclude new slots from
original positions. The first child containing a position gives its tag;
define arbitrary tags on invalid words. -/
def Gap3 : Prop := RecordRecoding

theorem Gap3_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : CriticalFK.P657.Gap3 := by
  apply Gap3_outline (hrec := h3)
  intro k hk w hw
  exact ⟨observation_measurable w,fillings_measurable w,h2 h1 k hk w hw⟩

end CriticalFK.P800

#print axioms CriticalFK.P800.Gap3_plan
#print axioms CriticalFK.P800.core_detached
#print axioms CriticalFK.P800.fillings_measurable
#print axioms CriticalFK.P800.rootRecord_measurable
