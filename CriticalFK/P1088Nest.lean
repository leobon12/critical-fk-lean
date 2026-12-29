import CriticalFK.P1015Defs
import CriticalFK.P202Nest
import CriticalFK.P209Half
import CriticalFK.P206SleeveLocal
import CriticalFK.P205Level
import CriticalFK.P208LocalGerms

/-! Nesting facts in one side tree. The mean on the outer side of a first
child is the mean of its parent: the siblings of the child are first children
of its outer side too, and both signs occur among them. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1088
open S10 P801 P202

theorem cl_side {W : Wall} (hW : W.Valid) (s : Side) :
    closure (W.side s) = W.side s ∪ W.loop.trace := (P209.sides hW s).closureA

/-- Nothing in the tree lies strictly between the root and a first child. -/
theorem no_between {X : Type*} [TopologicalSpace X] (T : P38.SeparatedDomainTree X)
    {a : List ℕ} (ha : a ≠ []) (haa : T.active a) {i : ℕ} (hi : T.active [i])
    (hf : (frontier (T.domain [i])).Nonempty)
    (hsub : closure (T.domain [i]) ⊆ T.domain a) : False := by
  rcases List.eq_nil_or_concat' a with he | ⟨b, l, rfl⟩
  · exact ha he
  obtain ⟨x, hx⟩ := hf
  rw [(T.isOpen _).frontier_eq] at hx
  have hl : x ∈ T.domain [l] := T.domain_suffix b [l] haa (hsub hx.1)
  by_cases h : i = l
  · subst h; exact hx.2 hl
  · exact (T.siblings [] i l hi (T.active_suffix b [l] haa) h).le_bot
      ⟨hx.1, subset_closure hl⟩

variable {p : Bool} {h : PlaneField} {S : WallSystem}

/-- A listed wall inside a side is a node, with the side which misses the
boundary of the root as its domain. -/
theorem in_tree {W : Wall} {s : Side} {D : JordanHierarchy} (hW : W.Valid)
    (hD : SideTree h S W s D) {Z : Wall} (hZ : Occurs S Z) (hZv : Z.Valid)
    (hZs : Z.loop.trace ⊆ W.side s) {r : Side} {w : Sph} (hw : w ∈ W.loop.trace)
    (hwr : w ∉ Z.side r) :
    ∃ a, a ≠ [] ∧ D.tree.active a ∧ Z.side r = D.tree.domain a := by
  obtain ⟨a, t, ha, haa, he⟩ := hD.2.2.2 Z hZ hZs
  rcases P209.side_cases r t with rfl | rfl
  · exact ⟨a, ha, haa, he⟩
  · exfalso
    have hwW : w ∉ W.side s := fun hx => (side_disj hW s).le_bot ⟨hx, hw⟩
    have hwZ : w ∈ Z.side r ∪ Z.side r.opp := by
      rw [(P209.sides hZv r).union]; exact fun hx => hwW (hZs hx)
    have h1 := hwZ.resolve_left hwr
    rw [he] at h1
    have h2 := D.tree.domain_suffix a [] (by simpa using haa) (by simpa using h1)
    rw [hD.1] at h2
    exact hwW h2

/-- An address below another node gives a listed wall between them. -/
theorem parent_wall {W : Wall} {s : Side} {D : JordanHierarchy}
    (hD : SideTree h S W s D) {i : ℕ} {b : List ℕ} (hb : b ≠ [])
    (ha : D.tree.active (i :: b)) :
    ∃ Z r, Occurs S Z ∧ closure (D.tree.domain (i :: b)) ⊆ Z.side r ∧
      closure (Z.side r) ⊆ W.side s := by
  obtain ⟨Z, r, hZ, he, -⟩ := hD.2.2.1 b hb (D.tree.parent_active i b ha)
  refine ⟨Z, r, hZ, he ▸ D.tree.child_closure i b ha, ?_⟩
  rw [he, ← hD.1]
  simpa using D.tree.closure_proper_suffix hb []
    (by simpa using D.tree.parent_active i b ha)

theorem side_mean {W V : Wall}
    (hh : IsActualLevel h W (actualLevel h W)) (hv : IsActualLevel h V (actualLevel h V))
    {s t : Side} (he : W.side s = V.side t) :
    realSideMean h W s = realSideMean h V t := by
  have hc : sideChart W s = sideChart V t := by simp only [sideChart, he]
  have H := hh.2 s
  rw [hc] at H
  exact P205.trace_unique H (hv.2 t)

/-- A sibling of a first child is a first child of the outer side. -/
theorem sibling_height (hS : ValidSystem p S) (hH : SphericalHierarchy h S)
    {W : Wall} {s : Side} {D : JordanHierarchy} (hW : Occurs S W)
    (hD : SideTree h S W s D) {i j : ℕ} (hi : D.tree.active [i]) (hj : D.tree.active [j])
    (hij : i ≠ j) {X : Wall} {u : Side} (hX : Occurs S X) (he : X.side u = D.tree.domain [i]) :
    D.height [j] = realSideMean h X u.opp - 2 * heightGap ∨
      D.height [j] = realSideMean h X u.opp + 2 * heightGap := by
  have hWv := valid_of hS hW
  have hXv := valid_of hS hX
  obtain ⟨Y, v, hY, hYe, hYh⟩ := hD.2.2.1 [j] (by simp) hj
  have hYv := valid_of hS hY
  obtain ⟨D', hD', -, -⟩ := hH.2 X hX u.opp
  have hsib : Disjoint (closure (X.side u)) (closure (Y.side v)) := by
    rw [he, hYe]; exact D.tree.siblings [] i j hi hj hij
  have hroot : ∀ l, D.tree.active [l] → closure (D.tree.domain [l]) ⊆ W.side s := fun l hl => by
    rw [← hD.1]; exact D.tree.child_closure l [] hl
  have hXs : X.side u ⊆ W.side s := he ▸ subset_closure.trans (hroot i hi)
  have hYs : Y.side v ⊆ W.side s := hYe ▸ subset_closure.trans (hroot j hj)
  have hYX : Y.loop.trace ⊆ X.side u.opp := by
    intro x hx
    have h1 := disjoint_right.1 hsib ((P209.sides hYv v).clA hx)
    rw [cl_side hXv, mem_union, not_or] at h1
    exact ((P209.sides hXv u).union ▸ h1.2 : x ∈ X.side u ∪ X.side u.opp).resolve_left h1.1
  obtain ⟨w, hw⟩ := (trace_connected hXv).nonempty
  obtain ⟨a, ha, haa, hae⟩ := in_tree hXv hD' hY hYv hYX (r := v) hw
    (fun hx => hsib.le_bot ⟨(P209.sides hXv u).clA hw, subset_closure hx⟩)
  obtain ⟨xu, hxu⟩ := (P209.sides hXv u).connA.nonempty
  obtain ⟨yv, hyv⟩ := (P209.sides hYv v).connA.nonempty
  obtain ⟨i', b, rfl⟩ := List.exists_cons_of_ne_nil ha
  by_cases hb : b = []
  · subst hb
    obtain ⟨V', t', hV', hVe, hVh⟩ := hD'.2.2.1 [i'] (by simp) haa
    have h1 := side_mean (hH.1 Y hY) (hH.1 V' hV') (hae.trans hVe.symm)
    have h2 := D'.steps i' [] haa
    rwa [hD'.2.1, ← hVh, ← h1, hYh] at h2
  exfalso
  obtain ⟨Z, r, hZ, hZY, hZX⟩ := parent_wall hD' hb haa
  rw [← hae] at hZY
  have hZv := valid_of hS hZ
  have hdis : Disjoint (closure (X.side u)) (closure (Z.side r)) := by
    refine Disjoint.mono_right hZX ?_
    rw [cl_side hXv, disjoint_union_left]
    exact ⟨(P209.sides hXv u).disj, (side_disj hXv _).symm⟩
  have hnot : ¬ W.side s ⊆ Z.side r := fun hx =>
    hdis.le_bot ⟨subset_closure hxu, subset_closure (hx (hXs hxu))⟩
  by_cases hc : (W.loop.trace ∩ Z.loop.trace).Nonempty
  · obtain ⟨c, hc1, hc2⟩ := hc
    have hWZ := P208.wall_eq_of_common_point hS hW hZ hc1 hc2
    subst hWZ
    rcases P209.side_cases s r with rfl | rfl
    · exact hnot subset_rfl
    · exact (P209.sides hWv s).disj.le_bot ⟨hYs hyv, hZY (subset_closure hyv)⟩
  have hc' : Disjoint W.loop.trace Z.loop.trace := disjoint_iff_inter_eq_empty.2
    (not_nonempty_iff_eq_empty.1 hc)
  obtain ⟨s', hs'⟩ := P202.exists_side hWv (trace_connected hZv).isPreconnected hc'.symm
  rcases P209.side_cases s s' with rfl | rfl
  · obtain ⟨w0, hw0⟩ := (trace_connected hWv).nonempty
    by_cases h0 : w0 ∈ Z.side r
    · have h0' : w0 ∉ Z.side r.opp := fun hx => (P209.sides hZv r).disj.le_bot ⟨h0, hx⟩
      obtain ⟨a', ha', haa', hae'⟩ := in_tree hWv hD hZ hZv hs' hw0 h0'
      refine no_between D.tree ha' haa' hi ?_ ?_
      · rw [← he, (P209.sides hXv u).frontierA]; exact ⟨w, hw⟩
      · rw [← he, ← hae']
        intro x hx
        have h1 := disjoint_left.1 hdis hx
        rw [cl_side hZv, mem_union, not_or] at h1
        exact ((P209.sides hZv r).union ▸ h1.2 : x ∈ Z.side r ∪ Z.side r.opp).resolve_left h1.1
    · obtain ⟨a', ha', haa', hae'⟩ := in_tree hWv hD hZ hZv hs' hw0 h0
      refine no_between D.tree ha' haa' hj ?_ ?_
      · rw [← hYe, (P209.sides hYv v).frontierA]; exact (trace_connected hYv).nonempty
      · rw [← hYe, ← hae']; exact hZY
  · refine hnot (sub_side hZv (P209.sides hWv s).connA.isPreconnected ?_
      ⟨yv, hYs hyv, hZY (subset_closure hyv)⟩)
    exact (P209.sides hWv s).disj.mono_right hs'

/-- **The outer mean of a first child is the mean of the parent.** -/
theorem outer_mean (hS : ValidSystem p S) (hH : SphericalHierarchy h S)
    {W : Wall} {s : Side} {D : JordanHierarchy} (hW : Occurs S W)
    (hD : SideTree h S W s D)
    (hsign : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → Set.Infinite {i : ℕ | D.tree.active [i] ∧
      D.height [i] = D.height [] + σ * (2 * heightGap)})
    {i : ℕ} (hi : D.tree.active [i]) {X : Wall} {u : Side} (hX : Occurs S X)
    (he : X.side u = D.tree.domain [i]) :
    realSideMean h X u.opp = realSideMean h W s := by
  obtain ⟨j, ⟨hj, hj'⟩, hji⟩ := (hsign 1 (Or.inl rfl)).exists_notMem_finset {i}
  obtain ⟨l, ⟨hl, hl'⟩, hli⟩ := (hsign (-1) (Or.inr rfl)).exists_notMem_finset {i}
  have h1 := sibling_height hS hH hW hD hi hj (fun e => hji (by simp [e])) hX he
  have h2 := sibling_height hS hH hW hD hi hl (fun e => hli (by simp [e])) hX he
  rw [hj', hD.2.1] at h1
  rw [hl', hD.2.1] at h2
  have hg := heightGap_pos
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

end CriticalFK.P1088
