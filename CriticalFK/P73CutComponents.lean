import CriticalFK.P73RootCutFaces
import CriticalFK.P73ComponentBoundary
import CriticalFK.P73MissedCycles

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv SimpleGraph

variable {n : ℕ+} {p : ℕ} {T : Decorated n}

theorem two_components_dichotomy (σ : Rotation n) (A : Finset (Edge n))
    (hk : k σ A = 2) (a b : Dart n) (hab : ¬ (clusterGraph σ A).Reachable a b)
    (x : Dart n) : (clusterGraph σ A).Reachable a x ∨ (clusterGraph σ A).Reachable b x := by
  by_contra hn
  have ha : ¬ (clusterGraph σ A).Reachable a x := fun h => hn (Or.inl h)
  have hb : ¬ (clusterGraph σ A).Reachable b x := fun h => hn (Or.inr h)
  have hcard : 2 < Fintype.card (clusterGraph σ A).ConnectedComponent :=
    Fintype.two_lt_card_iff.mpr ⟨_, _, _,
      fun h => hab (ConnectedComponent.eq.mp h),
      fun h => ha (ConnectedComponent.eq.mp h),
      fun h => hb (ConnectedComponent.eq.mp h)⟩
  change 2 < k σ A at hcard
  omega

theorem boundary_cycle_reachable_inv (σ : Rotation n) (A : Finset (Edge n))
    {a b : Dart n} (h : ((boundaryPerm σ A)⁻¹).SameCycle a b) :
    (clusterGraph σ A).Reachable a b :=
  boundary_cycle_reachable σ A (Perm.sameCycle_inv.mp h)

theorem boundary_hits_retained (σ : Rotation n) (A : Finset (Edge n)) (a : Dart n) :
    hitsSubset (boundaryPerm σ A)⁻¹ (retainedDarts A) a ↔
      hitsSubset σ (retainedDarts A) a := by
  have hh : ∀ x, partialFlip A x ∈ retainedDarts A ↔ x ∈ retainedDarts A := by
    intro x
    by_cases hx : x.1 ∈ A <;> simp [retainedDarts, partialFlip_apply, hx, P70.edgeFlip_apply]
  have hf : ∀ x, x ∉ retainedDarts A → partialFlip A x = x := fun _ hx => if_neg hx
  simpa only [hitsSubset, Perm.sameCycle_inv, boundaryPerm] using
    hitsSubset_supported σ (partialFlip A) (retainedDarts A) hh hf a

theorem component_hits_retained (σ : Rotation n) (A : Finset (Edge n))
    (a : Dart n) (r : retainedDarts A) (hr : (clusterGraph σ A).Reachable a r.val) :
    hitsSubset σ (retainedDarts A) a := by
  have he := graph_invariant (clusterGraph σ A) (hitsSubset σ (retainedDarts A)) (by
    intro x y hxy
    have he : ∀ x y : Dart n, x.1 ∈ A → edgeFlip n x = y →
        hitsSubset σ (retainedDarts A) x = hitsSubset σ (retainedDarts A) y := by
      intro x y hx hxy
      subst y
      exact propext (iff_of_true (hitsSubset_mem σ _ ⟨x, hx⟩)
        (hitsSubset_mem σ _ ⟨edgeFlip n x, (flip_retained A x).mpr hx⟩))
    rcases hxy.2 with (hxy | ⟨hm, hxy⟩) | (hxy | ⟨hm, hxy⟩)
    · subst y; exact propext (hitsSubset_step σ _ x).symm
    · exact he x y hm hxy
    · subst x; exact propext (hitsSubset_step σ _ y)
    · exact (he y x hm hxy).symm) hr
  exact he.mpr (hitsSubset_mem σ _ r)

theorem nonempty_component_boundary (σ : Rotation n) (A : Finset (Edge n)) (a : Dart n)
    (he : (componentEdges σ A a).Nonempty) :
    ∃ b : retainedDarts A, ((boundaryPerm σ A)⁻¹).SameCycle a b.val := by
  obtain ⟨i, hi⟩ := he
  have hm := (mem_componentEdges σ A a (i, false)).mp hi
  exact (boundary_hits_retained σ A a).mpr (component_hits_retained σ A a ⟨(i, false), hm.1⟩ hm.2)

theorem blue_crossed_exists {c : Dart n → Bool} (hc : IsColoring T c) (L : TriangleLoop T) :
    ∃ a : CrossedDart T, (loopGraph T).connectedComponentMk a = L ∧ c a.val = true := by
  obtain ⟨a, ha⟩ := inTriangleLoop_exists T L
  cases he : c a
  · have hf := (inTriangleLoop_flip T L a).mpr ha
    refine ⟨⟨edgeFlip n a, hf.choose⟩, hf.choose_spec, ?_⟩
    have hne := (hc.2 a).mp ha.choose
    cases hf' : c (edgeFlip n a) <;> simp_all
  · exact ⟨⟨a, ha.choose⟩, ha.choose_spec, he⟩

theorem root_cut_crossed_separates (h : IsDisk p T) (L : TriangleLoop T) (a : Dart n)
    (ha : inTriangleLoop T L a) :
    ¬ (clusterGraph T.1.val (rootLoopRemoved T L)ᶜ).Reachable a (edgeFlip n a) := by
  intro hr
  apply loop_edge_separates h L a ha
  exact cluster_reachable_mono T.1.val (by
    intro i hi
    simp only [rootLoopRemoved, Finset.mem_compl, Finset.mem_insert, not_or] at hi
    exact Finset.mem_compl.mpr hi.2) hr

theorem root_cut_sides_distinct (h : IsDisk p T) {c : Dart n → Bool}
    (hc : IsColoring T c) (hb : c (root n) = true) (L : TriangleLoop T)
    (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L)
    (a b : Dart n) (ha : rootCutLabel T L c a = .inr true)
    (hb' : rootCutLabel T L c b = .inr false) :
    ¬ (clusterGraph T.1.val (rootLoopRemoved T L)ᶜ).Reachable a b := by
  obtain ⟨x, hx, hcx⟩ := blue_crossed_exists hc L
  have hxL : inTriangleLoop T L x.val := ⟨x.property, hx⟩
  have hf := (inTriangleLoop_flip T L x.val).mpr hxL
  have hxc : rootCutLabel T L c x.val = .inr true := by
    rw [rootCutLabel_ring T L c _ ((mem_loopFaceSet T L _).mpr ⟨_, rfl, hxL⟩), hcx]
  have hfc : rootCutLabel T L c (edgeFlip n x.val) = .inr false := by
    rw [rootCutLabel_ring T L c _ ((mem_loopFaceSet T L _).mpr ⟨_, rfl, hf⟩)]
    have he := crossedFlip_color hc x
    simpa only [crossedFlip_apply, hcx, Bool.not_true] using congrArg Sum.inr he
  have hxa := boundary_cycle_reachable_inv T.1.val (rootLoopRemoved T L)ᶜ
    ((rootLoopCutPerm_sameCycle h hc hb L hL x.val a).mpr (hxc.trans ha.symm))
  have hbf := boundary_cycle_reachable_inv T.1.val (rootLoopRemoved T L)ᶜ
    ((rootLoopCutPerm_sameCycle h hc hb L hL b (edgeFlip n x.val)).mpr (hb'.trans hfc.symm))
  exact fun hr => root_cut_crossed_separates h L x.val hxL (hxa.trans (hr.trans hbf))

#print axioms nonempty_component_boundary
#print axioms root_cut_sides_distinct
end CriticalFK.P73
