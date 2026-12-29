import CriticalFK.P719Good
import CriticalFK.P65Observables
import CriticalFK.P603Slab

/-! Adding a constant preserves the witness class and a good presentation.
The chart assumptions are retained, so no statement is made about junk
coordinate changes outside the loop interior. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P719
open S49 ST3

theorem Presentation.add_constant {G : Set HField} (hG : GoodFields G)
    {h : PField} {L : Loop} (hs : L.IsSimple)
    (hsub : L.trace ⊆ pt '' points pWin)
    (hp : Presentation G h L) (c : ℝ) :
    Presentation G (IGBlueprint.shift h c) L := by
  obtain ⟨k, w, p, b, hk, hw, hb, he⟩ := hp
  refine ⟨IGBlueprint.shift k c, w, p, b, (hG.shift c k).2 hk, hw, hb, ?_⟩
  have hc : Conf b pWin pWin :=
    P626.ringChart_conf hb (P626.disk_inside_subset hs hsub)
  rw [P65.chg_shift 2 hc, P65.chg_shift 2 (P603.conf_rootH hw), he]

theorem Presentation.shift_iff {G : Set HField} (hG : GoodFields G)
    {h : PField} {L : Loop} (hs : L.IsSimple)
    (hsub : L.trace ⊆ pt '' points pWin) (c : ℝ) :
    Presentation G (IGBlueprint.shift h c) L ↔ Presentation G h L := by
  constructor
  · intro hp
    have he := hp.add_constant hG hs hsub (-c)
    simpa only [P603.shift_back] using he
  · exact fun hp => hp.add_constant hG hs hsub c

end CriticalFK.P719

#print axioms CriticalFK.P719.Presentation.shift_iff
