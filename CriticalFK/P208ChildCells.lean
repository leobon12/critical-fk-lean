import CriticalFK.P208Children
import CriticalFK.P201Cells
import CriticalFK.P202Fibre

noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10 P202

/-- Distinct direct children have disjoint interiors on the parent side. -/
theorem child_sides_disjoint {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {P V X : Wall} {t u v : Side} (hP : Occurs S P)
    (hV : DirectChild S P t V) (hX : DirectChild S P t X)
    (hu : V.side u ⊆ P.side t) (hv : X.side v ⊆ P.side t)
    (hne : V.loop ≠ X.loop) : Disjoint (V.side u) (X.side v) := by
  rw [disjoint_left]
  intro z hzV hzX
  have he : V.side u = X.side v :=
    (child_component hS hP hV hu hzV).symm.trans (child_component hS hP hX hv hzX)
  apply hne
  apply P209.loop_eq_of_trace_eq (hS.1 V hV.1).1.1 (hS.1 X hX.1).1.1
  rw [← (P209.sides (hS.1 V hV.1).1 u).frontierA,
    ← (P209.sides (hS.1 X hX.1).1 v).frontierA, he]

/-- Direct child rims also avoid the other child interiors, so the
closures, not merely the open holes, are pairwise disjoint. -/
theorem child_closures_disjoint {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {P V X : Wall} {t u v : Side} (hP : Occurs S P)
    (hV : DirectChild S P t V) (hX : DirectChild S P t X)
    (hu : V.side u ⊆ P.side t) (hv : X.side v ⊆ P.side t)
    (hne : V.loop ≠ X.loop) : Disjoint (closure (V.side u)) (closure (X.side v)) := by
  have hVu : V.side u ⊆ P209.hol S P t :=
    fun z hz => ⟨V, u, P209.inn_of_child hS hP hV hu, hz⟩
  have hXv : X.side v ⊆ P209.hol S P t :=
    fun z hz => ⟨X, v, P209.inn_of_child hS hP hX hv, hz⟩
  rw [(P209.sides (hS.1 V hV.1).1 u).closureA,
    (P209.sides (hS.1 X hX.1).1 v).closureA,
    disjoint_union_left, disjoint_union_right, disjoint_union_right]
  exact ⟨⟨child_sides_disjoint hS hP hV hX hu hv hne,
    ((P209.child_off hS hP hX).mono_right hVu).symm⟩,
    ⟨(P209.child_off hS hP hV).mono_right hXv, hS.2.2.2 V X hV.1 hX.1 hne⟩⟩

/-- The complementary open set of a represented carpet is exactly the
union of the actual child holes, already for a preliminary system. -/
theorem carpet_off_eq {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {P : Wall} {t : Side} (hP : Occurs S P) {A : Layer}
    (hA : sideCarpet S P t \ {pole} = pt '' A.trace) :
    points (offL (sideWindow P t) A) = pt ⁻¹' P209.hol S P t := by
  have htr : ∀ z : ℂ, z ∈ A.trace ↔ pt z ∈ closure (P.side t) \ P209.hol S P t := by
    intro z
    rw [← P209.sideCarpet_eq hS hP]
    constructor
    · intro hz
      have h : pt z ∈ sideCarpet S P t \ {pole} := by
        rw [hA]
        exact mem_image_of_mem pt hz
      exact h.1
    · intro hz
      have h : pt z ∈ pt '' A.trace := by rw [← hA]; exact ⟨hz, OnePoint.coe_ne_infty z⟩
      exact (P209.hcoe.injective.mem_set_image).1 h
  ext z
  rw [points_offL, Set.mem_sdiff, P209.points_sideWindow (hS.1 P hP).1 t, htr]
  constructor
  · rintro ⟨hz, hn⟩
    by_contra h
    exact hn ⟨subset_closure hz, h⟩
  · exact fun hz => ⟨P209.hol_sub hz, fun hn => hn.2 hz⟩

/-- Each direct child hole is one canonical cell, without assuming
determination of either whole-plane wall system. -/
theorem cell_of_child {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {P : Wall} {t : Side} (hP : Occurs S P) {A : Layer}
    (hA : sideCarpet S P t \ {pole} = pt '' A.trace)
    {V : Wall} {u : Side} (hV : DirectChild S P t V) (hu : V.side u ⊆ P.side t)
    {z : ℂ} (hz : pt z ∈ V.side u) :
    ∃ i, CellIndex (sideWindow P t) A i ∧
      cell (sideWindow P t) A i = sideWindow V u ∧
      z ∈ points (cell (sideWindow P t) A i) := by
  have hVv := (hS.1 V hV.1).1
  have hInn := P209.inn_of_child hS hP hV hu
  have hoff := carpet_off_eq hS hP hA
  have hz1 : z ∈ points (sideWindow P t) \ A.trace := by
    rw [← points_offL, hoff]
    exact ⟨V, u, hInn, hz⟩
  obtain ⟨i, hi⟩ := exists_cell hz1
  have hidx := index_of_mem hi
  refine ⟨i, hidx, TopologicalSpace.Opens.ext ?_, hi⟩
  show points _ = points _
  have e1 : points (cell (sideWindow P t) A i) =
      connectedComponentIn (pt ⁻¹' P209.hol S P t) z := by
    rw [points_cell hidx] at hi ⊢
    rw [connectedComponentIn_eq hi, ← points_offL, hoff]
  rw [e1, P209.points_sideWindow hVv u]
  refine Subset.antisymm ?_ ?_
  · intro w hw
    have hc : IsPreconnected (pt '' connectedComponentIn (pt ⁻¹' P209.hol S P t) z) :=
      isPreconnected_connectedComponentIn.image _ P209.hcoe.continuous.continuousOn
    refine sub_side hVv hc ?_
      ⟨pt z, mem_image_of_mem pt (mem_connectedComponentIn ⟨V, u, hInn, hz⟩), hz⟩
      (mem_image_of_mem pt hw)
    rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ h3
    exact (P209.child_off hS hP hV).le_bot
      ⟨h3, show y ∈ pt ⁻¹' P209.hol S P t from connectedComponentIn_subset _ _ hy⟩
  · have h2 : pt ⁻¹' V.side u = connectedComponentIn (pt ⁻¹' V.loop.trace)ᶜ z := by
      rw [← P209.points_sideWindow hVv u, P209.sideWindow_eq hVv hz, points_component]
      exact P209.comp_plane (P209.isClosed_trace _) z
    refine IsPreconnected.subset_connectedComponentIn (x := z) ?_ hz
      fun w hw => ⟨V, u, hInn, hw⟩
    rw [h2]
    exact isPreconnected_connectedComponentIn


/-- Every nonempty canonical cell is a physical direct-child side. -/
theorem child_of_cell {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {P : Wall} {t : Side} (hP : Occurs S P) {A : Layer}
    (hA : sideCarpet S P t \ {pole} = pt '' A.trace)
    {i : ℕ} (hi : CellIndex (sideWindow P t) A i) :
    ∃ V u, DirectChild S P t V ∧ V.side u ⊆ P.side t ∧
      cell (sideWindow P t) A i = sideWindow V u := by
  have hz : rationalPoint i ∈ points (cell (sideWindow P t) A i) := by
    rw [P201.cell_eq, P201.cel_idx ((P201.cellIndex_iff _ _ _).mp hi)]
    exact P201.self_cmp hi.1
  have hh : rationalPoint i ∈ points (offL (sideWindow P t) A) := cell_le _ _ _ hz
  rw [carpet_off_eq hS hP hA] at hh
  obtain ⟨X, v, hX, hx⟩ := hh
  obtain ⟨V, u, hV, hVc, hxV⟩ := P209.exists_child hS hP hX
  obtain ⟨j, hj, he, hzj⟩ := cell_of_child hS hP hA hVc hV.2.2 (hxV hx)
  have e := cell_unique hz hzj
  exact ⟨V, u, hVc, hV.2.2, e ▸ he⟩

/-- Two occurrences of the same loop in a valid enumeration are equal. -/
theorem occurs_eq_of_loop_eq {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {V X : Wall} (hV : Occurs S V) (hX : Occurs S X) (he : V.loop = X.loop) : V = X := by
  obtain ⟨i, hi⟩ := hV
  obtain ⟨j, hj⟩ := hX
  have hij := hS.2.1 i j V X hi hj he
  subst j
  exact Option.some.inj (hi.symm.trans hj)

/-- At most one side of a valid loop lies inside a fixed valid parent side. -/
theorem inner_side_unique {P V : Wall} (hP : P.Valid) (hV : V.Valid) {t u v : Side}
    (hu : V.side u ⊆ P.side t) (hv : V.side v ⊆ P.side t) : u = v := by
  rcases P209.side_cases u v with h | h
  · exact h.symm
  · subst v
    obtain ⟨z, hz⟩ := (P209.sides hP t).connB.nonempty
    have hzV := opposite_side_antitone hV hP hu hz
    exact False.elim ((P209.sides hP t).disj.le_bot ⟨hv hzV, hz⟩)

/-- Passage between the sphere and the plane preserves closures locally. -/
theorem closure_plane_preimage (A : Set Sph) :
    closure (pt ⁻¹' A) = pt ⁻¹' closure A :=
  ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap.preimage_closure_eq_closure_preimage
    P209.hcoe.continuous A).symm

/-- A physical carpet has cells with pairwise disjoint closures, including
all inactive (empty) indices in the enumeration. -/
theorem child_cells_separated {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {P : Wall} {t : Side} (hP : Occurs S P) {A : Layer}
    (hA : sideCarpet S P t \ {pole} = pt '' A.trace) :
    Pairwise (fun i j => Disjoint
      (closure (points (cell (sideWindow P t) A i)))
      (closure (points (cell (sideWindow P t) A j)))) := by
  intro i j hij
  by_cases hi : CellIndex (sideWindow P t) A i
  · by_cases hj : CellIndex (sideWindow P t) A j
    · obtain ⟨V, u, hV, hu, heV⟩ := child_of_cell hS hP hA hi
      obtain ⟨X, v, hX, hv, heX⟩ := child_of_cell hS hP hA hj
      have hne : V.loop ≠ X.loop := by
        intro he
        have e := occurs_eq_of_loop_eq hS hV.1 hX.1 he
        subst X
        have e := inner_side_unique (hS.1 P hP).1 (hS.1 V hV.1).1 hu hv
        subst v
        have hz : rationalPoint i ∈ points (cell (sideWindow P t) A i) := by
          rw [P201.cell_eq, P201.cel_idx ((P201.cellIndex_iff _ _ _).mp hi)]
          exact P201.self_cmp hi.1
        apply hij (cell_unique hz ?_)
        rw [heX, ← heV]
        exact hz
      rw [heV, heX, P209.points_sideWindow (hS.1 V hV.1).1,
        P209.points_sideWindow (hS.1 X hX.1).1,
        closure_plane_preimage, closure_plane_preimage]
      exact (child_closures_disjoint hS hP hV hX hu hv hne).preimage pt
    · rw [cell_of_not hj]
      change Disjoint _ (closure (∅ : Set ℂ))
      rw [closure_empty]
      exact disjoint_empty _
  · rw [cell_of_not hi]
    change Disjoint (closure (∅ : Set ℂ)) _
    rw [closure_empty]
    exact empty_disjoint _

end CriticalFK.P208
