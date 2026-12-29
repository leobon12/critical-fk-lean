import CriticalFK.P73LoopAdvance

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv SimpleGraph

variable {n : ℕ+} {p : ℕ} {T : Decorated n}

theorem cluster_face_step (σ : Rotation n) (A : Finset (Edge n)) (a : Dart n) :
    (clusterGraph σ A).connectedComponentMk (faceRotation σ a) =
      (clusterGraph σ A).connectedComponentMk (edgeFlip n a) := by
  apply ConnectedComponent.eq.mpr
  exact (σ.apply_symm_apply (edgeFlip n a)) ▸ cluster_rotate σ A (faceRotation σ a)

theorem triangleMate_component (h : IsDisk p T) (A : Finset (Edge n))
    (hA : ∀ i, i ∉ T.2 → i ∈ A) (a : CrossedDart T) :
    (clusterGraph T.1.val A).connectedComponentMk (triangleMate h a).val =
      (clusterGraph T.1.val A).connectedComponentMk (edgeFlip n a.val) := by
  let φ := faceRotation T.1.val
  have hdeg := (h.2.2.2.1 _ (crossed_not_boundary h a.property)).1
  have hperiod : Function.minimalPeriod φ a.val = 3 := by
    rw [← faceDegree_eq_period, hdeg]
  have hne : φ a.val ≠ a.val := by
    intro he
    have hz := Function.iterate_injOn_Iio_minimalPeriod
      (by rw [hperiod]; omega : 1 < Function.minimalPeriod φ a.val)
      (by rw [hperiod]; omega : 0 < Function.minimalPeriod φ a.val) he
    omega
  have hne2 : φ (φ a.val) ≠ φ a.val := fun he => hne (φ.injective he)
  rcases triangle_orbit_cases T.1 a.val (triangleMate h a).val hdeg
    (triangleMate_face h a).symm with he | he | he
  · exact (triangleMate_ne h a (Subtype.ext he)).elim
  · rw [he, cluster_face_step]
  · have hnon : (φ a.val).1 ∉ T.2 := by
      intro hm
      have hf : faceOf T.1 (φ a.val) = faceOf T.1 a.val :=
        (face_eq_iff_sameCycle T.1 _ _).mpr (Perm.SameCycle.apply_left .rfl)
      have hmate := triangleMate_unique h a ⟨φ a.val, hm⟩
        (fun eq => hne (congrArg Subtype.val eq)) hf
      exact hne2 (he.symm.trans (congrArg Subtype.val hmate).symm)
    rw [he, cluster_face_step]
    exact (ConnectedComponent.eq.mpr (cluster_flip T.1.val A (φ a.val)
      (hA _ hnon))).symm.trans (cluster_face_step T.1.val A a.val)

theorem loop_endpoint_eq_invariant (h : IsDisk p T) (A : Finset (Edge n))
    (hA : ∀ i, i ∉ T.2 → i ∈ A) (a b : CrossedDart T)
    (hab : (loopGraph T).connectedComponentMk a = (loopGraph T).connectedComponentMk b) :
    ((clusterGraph T.1.val A).connectedComponentMk a.val =
      (clusterGraph T.1.val A).connectedComponentMk (edgeFlip n a.val)) ↔
    ((clusterGraph T.1.val A).connectedComponentMk b.val =
      (clusterGraph T.1.val A).connectedComponentMk (edgeFlip n b.val)) := by
  let v := (clusterGraph T.1.val A).connectedComponentMk
  have hm (x : CrossedDart T) : v (edgeFlip n (triangleMate h x).val) = v x.val := by
    exact (triangleMate_component h A hA (triangleMate h x)).symm.trans
      (congrArg (fun y : CrossedDart T => v y.val) (triangleMate_involutive h x))
  have he := graph_invariant (loopGraph T) (fun x => v x.val = v (edgeFlip n x.val))
    (by
      intro x y hxy
      apply propext
      have hf : ∀ x y : CrossedDart T, faceOf T.1 x.val = faceOf T.1 y.val →
          (v x.val = v (edgeFlip n x.val) ↔ v y.val = v (edgeFlip n y.val)) := by
        intro x y hface
        rcases (triangle_face_eq_iff h x y).mp hface with rfl | rfl
        · rfl
        · have hx : v (triangleMate h x).val = v (edgeFlip n x.val) :=
            triangleMate_component h A hA x
          rw [hm, hx]
          exact eq_comm
      rcases hxy.2 with (hface | hflip) | (hface | hflip)
      · exact hf x y hface
      · rw [← hflip, edgeFlip_involutive']
        exact eq_comm
      · exact (hf y x hface).symm
      · rw [← hflip, edgeFlip_involutive']
        exact eq_comm) (ConnectedComponent.eq.mp hab)
  exact Iff.of_eq he

theorem uncrossed_retained (L : TriangleLoop T) (i : Edge n) (hi : i ∉ T.2) :
    i ∈ (loopEdgeSet T L)ᶜ := by
  apply Finset.mem_compl.mpr
  intro hm
  exact hi (inTriangleLoop_crossed T L ((mem_loopEdgeSet T L (i, false)).mp hm))

theorem loop_edge_separates (h : IsDisk p T) (L : TriangleLoop T) (a : Dart n)
    (ha : inTriangleLoop T L a) :
    ¬ (clusterGraph T.1.val (loopEdgeSet T L)ᶜ).Reachable a (edgeFlip n a) := by
  intro hr
  let A := (loopEdgeSet T L)ᶜ
  have hall : ∀ b : Dart n, (clusterGraph T.1.val A).Reachable b (edgeFlip n b) := by
    intro b
    by_cases hb : b.1 ∈ A
    · exact cluster_flip _ _ b hb
    · have hb' : inTriangleLoop T L b := (mem_loopEdgeSet T L b).mp (by
        simpa [A] using hb)
      apply ConnectedComponent.eq.mp
      exact (loop_endpoint_eq_invariant h A (uncrossed_retained L)
        ⟨a, ha.choose⟩ ⟨b, hb'.choose⟩ (ha.choose_spec.trans hb'.choose_spec.symm)).mp
        (ConnectedComponent.eq.mpr hr)
  have hc : ∀ a b, (clusterGraph T.1.val A).Reachable a b := by
    intro a b
    apply graph_transfer (clusterGraph T.1.val Finset.univ) _ _ (T.1.property.1 a b)
    intro x y hxy
    rcases hxy.2 with (hxy | ⟨_, hxy⟩) | (hxy | ⟨_, hxy⟩)
    · subst y; exact cluster_rotate _ _ _
    · subst y; exact hall x
    · subst x; exact (cluster_rotate _ _ _).symm
    · subst x; exact (hall y).symm
  have he : k T.1.val A = 1 := by
    have ec : (clusterGraph T.1.val A).ConnectedComponent ≃ Unit :=
      componentLabelEquiv _ (fun _ => ()) (fun _ => ⟨a, rfl⟩)
        (fun x y => ⟨fun _ => rfl, fun _ => hc x y⟩)
    rw [k_eq_nat_card, Nat.card_congr ec, Nat.card_eq_fintype_card]
    rfl
  have hs := loop_separates_disk h L
  change k T.1.val A = 2 at hs
  omega

#print axioms loop_edge_separates
end CriticalFK.P73
