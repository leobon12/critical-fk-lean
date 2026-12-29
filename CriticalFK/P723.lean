import CriticalFK.P723Disk
import CriticalFK.P723Transfer
import CriticalFK.P626Plan

/-! P723: the off-contact comparison under the reference law. `P626.Gap5` lacks one
premise: outside regularity for all roots, which the
assembly already has when it uses this piece. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P723
open S49 ST3 P626

/-- The repaired text of `P626.Gap5`. -/
def Gap5 : Prop :=
  E1_loops → PlaneAE PlaneOuterRegular → DiskAE DiskContacts → PlaneAE PlaneContacts

theorem Gap5_repaired_of (hE : S49.E1_polar) (hN : S43.NestedDisk) : P723.Gap5 := by
  intro hl ho H
  have ht := transfer hN hE hl (P := DiskContacts)
    (fun c hc h1 h L hs hsub => diskContacts_rot h1 hc hs hsub)
    (fun h L w hs hsub hw => diskContacts_add hs hsub hw) H
  filter_upwards [ht, ho] with x hx hox
  intro i hs hp h0
  obtain ⟨c, hc, hsub, hP⟩ := hx i hs hp h0
  exact plane_of_disk hc hs hp h0 hsub (hox i hs hp h0) hP

end CriticalFK.P723
#print axioms CriticalFK.P723.Gap5_repaired_of
