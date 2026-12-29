import CriticalFK.P1082Trees
import CriticalFK.P1087Geometry
import CriticalFK.P1088Nest

/-! P1089: two side trees of the same wall system on the same side of the same wall have the same
nodes, with the same heights. The wall list alone fixes the sign of each step: the mean on the
outer side of a node is the mean of its parent (`P1088.outer_mean`), so the step is twice the
sign of the side. No comparison of heights modulo the period is used. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P1089
open S10 P801 P202

variable {X : Type*} [TopologicalSpace X]

/-- No active node lies strictly between a node and its child. -/
theorem gap_false (T : P38.SeparatedDomainTree X)
    (hf : ∀ a, T.active a → (frontier (T.domain a)).Nonempty) {i : ℕ} {a e : List ℕ}
    (hi : T.active (i :: a)) (he : T.active e)
    (h1 : closure (T.domain (i :: a)) ⊆ T.domain e)
    (h2 : closure (T.domain e) ⊆ T.domain a) : False := by
  have hcl : ∀ b, T.active b → ¬ closure (T.domain b) ⊆ T.domain b := by
    intro b hb hc
    obtain ⟨x, hx⟩ := hf b hb
    rw [(T.isOpen b).frontier_eq] at hx
    exact hx.2 (hc hx.1)
  obtain ⟨x, hx⟩ := hf _ hi
  obtain ⟨z, hz⟩ : (T.domain (i :: a)).Nonempty :=
    closure_nonempty_iff.1 ⟨x, frontier_subset_closure hx⟩
  have hze := h1 (subset_closure hz)
  rcases P1082.overlap_suffix T hi he hz hze with ⟨r, rfl⟩ | h
  · exact hcl _ hi (h1.trans (T.domain_suffix r _ he))
  · rcases List.suffix_cons_iff.1 h with rfl | ⟨r, rfl⟩
    · exact hcl _ hi h1
    · exact hcl _ he (h2.trans (T.domain_suffix r e (T.parent_active i _ hi)))

variable {p : Bool} {h k : PlaneField} {S : WallSystem}

theorem closure_side {W : Wall} (hW : W.Valid) (s : Side) :
    closure (W.side s) = W.side s ∪ W.loop.trace := (P209.sides hW s).closureA

/-- Every node, the root included, is a side of a listed wall with its mean. -/
theorem node_side {W : Wall} (hW : Occurs S W) {s : Side} {D : JordanHierarchy}
    (hD : SideTree h S W s D) {a : List ℕ} (ha : D.tree.active a) :
    ∃ Z r, Occurs S Z ∧ Z.side r = D.tree.domain a ∧ realSideMean h Z r = D.height a := by
  by_cases h0 : a = []
  · subst h0; exact ⟨W, s, hW, hD.1.symm, hD.2.1.symm⟩
  · exact hD.2.2.1 a h0 ha

theorem frontier_node (hS : ValidSystem p S) {W : Wall} (hW : Occurs S W) {s : Side}
    {D : JordanHierarchy} (hD : SideTree h S W s D) (a : List ℕ) (ha : D.tree.active a) :
    (frontier (D.tree.domain a)).Nonempty := by
  obtain ⟨Z, r, hZ, he, -⟩ := node_side hW hD ha
  rw [← he, (P209.sides (valid_of hS hZ) r).frontierA]
  exact (trace_connected (valid_of hS hZ)).nonempty

/-- Compact containment of a wall of the list in a side. -/
theorem parts_of_closure {V : Wall} (hV : V.Valid) {t : Side} {A : Set Sph}
    (hc : closure (V.side t) ⊆ A) : V.loop.trace ⊆ A ∧ V.side t ⊆ A :=
  ⟨(P209.sides hV t).clA.trans hc, subset_closure.trans hc⟩

/-- **The outer mean of a node is the mean of its parent**, at every depth. -/
theorem outer_deep (hS : ValidSystem p S) (hH : SphericalHierarchy h S) {W : Wall}
    (hW : Occurs S W) {s : Side} {D : JordanHierarchy} (hD : SideTree h S W s D)
    {i : ℕ} {a : List ℕ} (hi : D.tree.active (i :: a)) {V : Wall} {t : Side}
    (hV : Occurs S V) (he : V.side t = D.tree.domain (i :: a)) :
    realSideMean h V t.opp = D.height a := by
  have ha := D.tree.parent_active i a hi
  have hVv := valid_of hS hV
  obtain ⟨Z, r, hZ, hZa, hZh⟩ := node_side hW hD ha
  have hZv := valid_of hS hZ
  have hcV : closure (V.side t) ⊆ Z.side r := by
    rw [he, hZa]; exact D.tree.child_closure i a hi
  obtain ⟨hVt, hVs⟩ := parts_of_closure hVv hcV
  obtain ⟨D', hD', -, hsign⟩ := hH.2 Z hZ r
  obtain ⟨b, hb, hba, hbe, -⟩ := P1087.wall_node hS hZ hD' hV hVt hVs
  obtain ⟨j, c, rfl⟩ := List.exists_cons_of_ne_nil hb
  by_cases hc : c = []
  · subst hc
    rw [P1088.outer_mean hS hH hZ hD' (hsign [] D'.root_active) hba hV hbe, hZh]
  exfalso
  have hca := D'.tree.parent_active j c hba
  obtain ⟨Y, w, hY, hYe, -, -, -, -⟩ := P1087.node_wall hS hD' hc hca
  have hYv := valid_of hS hY
  have hcY : closure (Y.side w) ⊆ Z.side r := by
    rw [hYe, ← hD'.1]
    simpa only [List.append_nil] using
      D'.tree.closure_proper_suffix hc [] (by simpa using hca)
  have hcV' : closure (V.side t) ⊆ Y.side w := by
    rw [hbe, hYe]; exact D'.tree.child_closure j c hba
  have hZW : Z.side r ⊆ W.side s := by
    rw [hZa, ← hD.1]
    simpa only [List.append_nil] using D.tree.domain_suffix a [] (by simpa using ha)
  obtain ⟨hYt, hYs⟩ := parts_of_closure hYv (hcY.trans hZW)
  obtain ⟨e, -, hea, hee, -⟩ := P1087.wall_node hS hW hD hY hYt hYs
  refine gap_false D.tree (frontier_node hS hW hD) hi hea ?_ ?_
  · rw [← he, ← hee]; exact hcV'
  · rw [← hee, ← hZa]; exact hcY

/-- The step from the outer to the inner mean of one wall. -/
theorem side_step (h : PlaneField) (V : Wall) (t : Side) :
    realSideMean h V t = realSideMean h V t.opp + 2 * (t.sign * heightGap) := by
  cases t <;> simp only [realSideMean, sideHeight, Side.sign, Side.opp] <;> ring

/-- **Children of equal nodes are equal**, for two lifts of one wall system. -/
theorem child_match (hS : ValidSystem p S) (hH : SphericalHierarchy h S)
    (hK : SphericalHierarchy k S) {W : Wall} (hW : Occurs S W) {s : Side}
    {D E : JordanHierarchy} (hD : SideTree h S W s D) (hE : SideTree k S W s E)
    {i : ℕ} {a : List ℕ} (hi : D.tree.active (i :: a)) (hEa : E.tree.active a)
    (hd : D.tree.domain a = E.tree.domain a) (hh : D.height a = E.height a) :
    ∃ j, E.tree.active (j :: a) ∧ D.tree.domain (i :: a) = E.tree.domain (j :: a) ∧
      D.height (i :: a) = E.height (j :: a) := by
  have hn : i :: a ≠ [] := List.cons_ne_nil _ _
  obtain ⟨V, t, hV, hVe, hVh, -, hVt, hVs⟩ := P1087.node_wall hS hD hn hi
  have hVv := valid_of hS hV
  obtain ⟨b, hb, hba, hbe, hbh⟩ := P1087.wall_node hS hW hE hV hVt hVs
  have hcl : closure (E.tree.domain b) ⊆ E.tree.domain a := by
    rw [← hbe, hVe, ← hd]; exact D.tree.child_closure i a hi
  have hself : ∀ c, E.tree.active c → ¬ closure (E.tree.domain c) ⊆ E.tree.domain c := by
    intro c hc hcc
    obtain ⟨x, hx⟩ := frontier_node hS hW hE c hc
    rw [(E.tree.isOpen c).frontier_eq] at hx
    exact hx.2 (hcc hx.1)
  obtain ⟨z, hz⟩ := (P209.sides hVv t).connA.nonempty
  have hzb : z ∈ E.tree.domain b := hbe ▸ hz
  have hsuf : ∃ l, l ≠ [] ∧ l ++ a = b := by
    rcases P1082.overlap_suffix E.tree hEa hba (hcl (subset_closure hzb)) hzb with
      ⟨l, hl⟩ | ⟨l, hl⟩
    · refine ⟨l, ?_, hl⟩
      rintro rfl
      rw [List.nil_append] at hl
      subst hl
      exact hself _ hba hcl
    · subst hl
      exact (hself _ hba (hcl.trans (E.tree.domain_suffix l b hEa))).elim
  obtain ⟨l, hl, rfl⟩ := hsuf
  obtain ⟨j, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  by_cases hl0 : l = []
  · subst hl0
    refine ⟨j, hba, hVe.symm.trans hbe, ?_⟩
    have h1 := outer_deep hS hH hW hD hi hV hVe
    have h2 := outer_deep hS hK hW hE (i := j) (a := a) hba hV hbe
    have h3 := side_step h V t
    have h4 := side_step k V t
    have h5 : realSideMean k V t = E.height (j :: a) := hbh
    rw [← hVh, ← h5, h3, h4, h1, h2, hh]
  exfalso
  have hca : E.tree.active (l ++ a) := E.tree.parent_active j (l ++ a) hba
  have hcn : l ++ a ≠ [] := fun h => hl0 (List.append_eq_nil_iff.1 h).1
  obtain ⟨Y, w, hY, hYe, -, -, hYt, hYs⟩ := P1087.node_wall hS hE hcn hca
  obtain ⟨e, -, hea, hee, -⟩ := P1087.wall_node hS hW hD hY hYt hYs
  refine gap_false D.tree (frontier_node hS hW hD) hi hea ?_ ?_
  · rw [← hVe, ← hee, hbe, hYe]; exact E.tree.child_closure j (l ++ a) hba
  · rw [← hee, hYe, hd]; exact E.tree.closure_proper_suffix hl0 a hca

end CriticalFK.P1089
