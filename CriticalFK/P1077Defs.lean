import CriticalFK.P1013Plan
import CriticalFK.P208ChildCells
import CriticalFK.P208SharedChildren
import CriticalFK.P209Enc

/-! One-step interfaces for identifying canonical cells with counted walls.
The field in these definitions is a single real lift on the whole plane. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1077
open S10 P801 P1013

def physicalLayer (h : PlaneField) (W : S10.Wall) (s : Side) : Layer :=
  twoValued (sideWindow W s) (realSideMean h W s)
    (2 * heightGap) (2 * heightGap) (restrictField (sideWindow W s) h)

/-- Geometric agreement in the chosen lift, at each counted wall. -/
def CarpetsAgree (h : PlaneField) (S : WallSystem) : Prop :=
  ∀ W, Occurs S W → ∀ s,
    pt '' (physicalLayer h W s).trace = sideCarpet S W s \ {pole}

/-- The label of a cell is read from its actual side domain, never from
an unrelated wall's enumeration index. -/
def CellHeights (h : PlaneField) (S : WallSystem) : Prop :=
  ∀ W, Occurs S W → ∀ s i,
    CellIndex (sideWindow W s) (physicalLayer h W s) i →
    ∀ V t, DirectChild S W s V → V.side t ⊆ W.side s →
      cell (sideWindow W s) (physicalLayer h W s) i = sideWindow V t →
      (physicalLayer h W s).label i = realSideMean h V t

def NodesMatch (h : PlaneField) (S : WallSystem) (D : JordanHierarchy) : Prop :=
  ∀ a, D.tree.active a → ∃ V t, Occurs S V ∧
    V.side t = D.tree.domain a ∧ realSideMean h V t = D.height a

def ChildrenPresent (S : WallSystem) (D : JordanHierarchy) : Prop :=
  ∀ a, D.tree.active a → ∀ V t, Occurs S V → V.side t = D.tree.domain a →
    ∀ X u, DirectChild S V t X → X.side u ⊆ V.side t →
      ∃ i, D.tree.active (i :: a) ∧ X.side u = D.tree.domain (i :: a)

/-- Local child coverage reaches every strict descendant: between two
fixed nontrivial sides only finitely many separating walls can occur. -/
theorem descendants_present {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {W : S10.Wall} (hW : Occurs S W) {s : Side} {D : JordanHierarchy}
    (hr : D.tree.domain [] = W.side s) (hc : ChildrenPresent S D) :
    ∀ V, Occurs S V → V.loop.trace ⊆ W.side s →
      ∃ a t, a ≠ [] ∧ D.tree.active a ∧ V.side t = D.tree.domain a := by
  intro V hV hVs
  have hw := (hS.1 W hW).1
  have hv := (hS.1 V hV).1
  obtain ⟨u, hu⟩ := P208.exists_inner_side hw hv hVs
  let C : Set (Set Sph) := {A | ∃ a Y y, D.tree.active a ∧ Occurs S Y ∧
    Y.side y = D.tree.domain a ∧ V.side u ⊆ Y.side y ∧
    W.side s.opp ⊆ Y.side y.opp ∧ Y.side y = A}
  have hfin : C.Finite := (P209.sep_finite hS (P209.side_nontrivial hv u)
    (P209.side_nontrivial hw s.opp) (P209.sides hv u).connA.isPreconnected).subset (by
      rintro A ⟨a, Y, y, -, hY, -, h1, h2, hA⟩
      exact ⟨Y, y, hY, h1, h2, hA⟩)
  obtain ⟨A, ⟨a, Y, y, ha, hY, hYa, hVY, hWY, rfl⟩, hmin⟩ :=
    hfin.exists_minimal ⟨W.side s, [], W, s, D.root_active, hW,
      hr.symm, hu, Subset.rfl, rfl⟩
  by_cases he : Y.loop = V.loop
  · have hYV := P208.occurs_eq_of_loop_eq hS hY hV he
    subst Y
    refine ⟨a, y, ?_, ha, hYa⟩
    intro he
    subst a
    obtain ⟨z, hz⟩ := (P202.trace_connected hv).nonempty
    exact ((P202.side_disj hv y).le_bot ⟨hYa.symm ▸ hr.symm ▸ hVs hz, hz⟩)
  obtain ⟨Z, z, hZ, hZc, hVZ⟩ := P209.exists_child hS hY
    (show P209.Inn S Y y V u from ⟨hV, Ne.symm he, hVY⟩)
  obtain ⟨i, hi, hZi⟩ := hc a ha Y y hY hYa Z z hZc hZ.2.2
  have hZY : Z.side z = Y.side y := hZ.2.2.antisymm (hmin
    ⟨i :: a, Z, z, hi, hZ.1, hZi, hVZ,
      hWY.trans (P208.opposite_side_antitone (hS.1 Z hZ.1).1
        (hS.1 Y hY).1 hZ.2.2), rfl⟩ hZ.2.2)
  obtain ⟨q, hq⟩ := (P202.trace_connected (hS.1 Z hZ.1).1).nonempty
  exact ((P202.side_disj (hS.1 Z hZ.1).1 z).le_bot
    ⟨hZY ▸ P209.inn_trace hS hY hZ hq, hq⟩).elim

theorem sideTree_of_matches {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {W : S10.Wall} (hW : Occurs S W) {h : PlaneField} {s : Side}
    {D : JordanHierarchy} (hr : D.tree.domain [] = W.side s)
    (hm : D.height [] = realSideMean h W s) (hn : NodesMatch h S D)
    (hc : ChildrenPresent S D) : SideTree h S W s D :=
  ⟨hr, hm, fun a _ ha => hn a ha, descendants_present hS hW hr hc⟩

theorem normalized_mean {J : AuxiliaryField} {W : S10.Wall} (hW : W.Valid)
    {h : PlaneField} (hh : LiftAtWall J W h) (s : Side) :
    realSideMean h W s = W.datum s := by
  obtain ⟨φ, hφ, -⟩ := P205.exists_mass_one (0 : ℂ) (show (0 : ℝ) < 1 by norm_num)
  have he := (P205.actualLevel_eq hW hh.1 hh hφ).2
  simp only [sub_self, add_zero] at he
  exact congrArg (fun c => sideHeight c s) he

#print axioms descendants_present
#print axioms sideTree_of_matches
#print axioms normalized_mean
end CriticalFK.P1077
