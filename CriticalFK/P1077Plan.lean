import CriticalFK.P1077Defs

/-! Independent one-step probabilistic inputs and their deterministic
iteration. No input assumes the conclusion of another gap. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1077
open S10 P801 P1013

/-- Transfer the sideCarpet identity to every lift used at a counted root.
Use P38.s43_twoValued_heightShift (P38HeightCoupling.lean) for integer
multiples of commonPeriod, and P209.real_lifts (P209Plate.lean). Transfer
the countable family under JointSideLaws on finite wall windows, then use
P1013.ae_wallCampbell_iff (P1013Base.lean) twice to reach all counted walls.
Identify heights by P205.actualLevel_eq (P205Level.lean). -/
def Gap1 : Prop := S43.U6_1a → S10.U6_1c_disk → S10.U6_1c_removal →
  ∀ (p : Bool) (Q : Measure WallSample), PreliminaryCoupling p Q →
    ∀ L : PalmSample → PlaneField, Measurable L →
      (∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2) →
      JointSideLaws Q L →
      ∀ᵐ x ∂wallCampbell Q, CarpetsAgree (L x) x.1.2

/-- Recover physical means from tests supported in the actual cell.
Generalize P209.fibre_reads (P209SideOk.lean) using P202.fibre_cell and
P202.fibre_joint (P202Fibre.lean), and the S43 full coupling. In P209Read.lean,
generalize P209.tame_of (Fits only supplies probability), then use
P209.reads_ae, reads_unique and reads_shift. Use wall angular traces and
P205.actualLevel_eq, transferring measurable events through JointSideLaws. -/
def Gap2 : Prop := S43.U6_1a → S10.U6_1c_disk → S10.U6_1c_removal →
  ∀ (p : Bool) (Q : Measure WallSample), PreliminaryCoupling p Q →
    ∀ L : PalmSample → PlaneField, Measurable L →
      (∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2) →
      JointSideLaws Q L →
      ∀ᵐ x ∂wallCampbell Q, CellHeights (L x) x.1.2

/-- Induct over ActiveNode addresses, restricting the same plane field
using P202.restrict_restrict (P202CarpetMeas.lean). P208.child_of_cell and
P208.cell_of_child (P208ChildCells.lean) identify the actual windows.
Recover spherical domains, including the pole, using Jordan regular
openness. CellHeights gives the next state height; CarpetsAgree supplies
both directions of the one-step match. The global descendant argument is
already P1077.descendants_present. -/
def Gap3 : Prop :=
  ∀ (p : Bool) (S : WallSystem), ValidSystem p S →
    ∀ (h : PlaneField) (W : S10.Wall), Occurs S W →
      ∀ (s : Side) (D : JordanHierarchy), realSideMean h W s = W.datum s →
        CarpetsAgree h S → CellHeights h S → D.tree.domain [] = W.side s →
        RealizesHierarchy (diskHierarchy (sideWindow W s) (W.datum s)
          (restrictField (sideWindow W s) h)) D →
        NodesMatch h S D ∧ ChildrenPresent S D

theorem Gap3_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : CriticalFK.P1013.Gap3 := by
  intro hF hD hR p Q hQ L hm he hj
  have hc := h1 hF hD hR p Q hQ L hm he hj
  have hh := h2 hF hD hR p Q hQ L hm he hj
  have hv : ∀ᵐ x ∂wallCampbell Q,
      ValidSystem p x.1.2 ∧ Occurs x.1.2 x.2 := by
    apply ae_wallCampbell_iff.2
    filter_upwards [hQ.2.2.1] with x hx W hW
    exact ⟨hx.1, hW⟩
  filter_upwards [hc, hh, hv, he, hQ.2.2.2.2.2.2.1] with x hc hh hv he hl s D hd
  have hmean : realSideMean (L x) x.2 s = x.2.datum s := by
    rw [he]
    exact normalized_mean (hv.1.1 x.2 hv.2).1 hl s
  obtain ⟨hn, hchildren⟩ := h3 p x.1.2 hv.1 (L x) x.2 hv.2 s D
    hmean hc hh hd.1 hd.2
  have hroot : D.height [] = x.2.datum s := hd.2.2.2 [] D.root_active
  exact sideTree_of_matches hv.1 hv.2 hd.1 (hroot.trans hmean.symm) hn hchildren

#print axioms Gap3_plan
end CriticalFK.P1077
