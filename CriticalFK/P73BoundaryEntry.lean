import CriticalFK.P73CutComponentDisk

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

section
variable {α : Type} [Finite α]

theorem entry_exists (f : Perm α) (S : Set α) (a : α) (h : hitsSubset f S a) :
    ∃ k : ℕ, f^[k] a ∈ S := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨k, hk⟩ := hb.exists_nat_pow_eq
  have he : f^[k] a = b.val := by simpa only [Perm.coe_pow] using hk
  exact ⟨k, he ▸ b.property⟩

def entryTime (f : Perm α) (S : Set α) (a : α) (h : hitsSubset f S a) : ℕ :=
  Nat.find (entry_exists f S a h)

def firstEntry (f : Perm α) (S : Set α) (a : α) (h : hitsSubset f S a) : S :=
  ⟨f^[entryTime f S a h] a, Nat.find_spec (entry_exists f S a h)⟩

theorem firstEntry_cycle (f : Perm α) (S : Set α) (a : α) (h : hitsSubset f S a) :
    f.SameCycle a (firstEntry f S a h).val := by
  exact (permGraph_reachable_iff _ _ _).mp (permGraph_iterate f a _)

theorem firstEntry_mem (f : Perm α) (S : Set α) (a : S) (h : hitsSubset f S a.val) :
    firstEntry f S a.val h = a := by
  have he : entryTime f S a.val h = 0 := Nat.eq_zero_of_le_zero
    (Nat.find_min' (entry_exists f S a.val h) a.property)
  apply Subtype.ext
  simp only [firstEntry, he, Function.iterate_zero, id_eq]

theorem entryTime_min (f : Perm α) (S : Set α) (a : α) (h : hitsSubset f S a)
    {k : ℕ} (hk : k < entryTime f S a h) : f^[k] a ∉ S :=
  Nat.find_min (entry_exists f S a h) hk
end

variable {n : ℕ+}

def boundaryEntry (σ : Rotation n) (A : Finset (Edge n)) (a : Dart n)
    (h : (componentEdges σ A a).Nonempty) : retainedDarts A :=
  firstEntry (boundaryPerm σ A)⁻¹ (retainedDarts A) a (nonempty_component_boundary σ A a h)

theorem boundaryEntry_cycle (σ : Rotation n) (A : Finset (Edge n)) (a : Dart n)
    (h : (componentEdges σ A a).Nonempty) :
    ((boundaryPerm σ A)⁻¹).SameCycle a (boundaryEntry σ A a h).val :=
  firstEntry_cycle _ _ _ _

theorem boundaryEntry_reachable (σ : Rotation n) (A : Finset (Edge n)) (a : Dart n)
    (h : (componentEdges σ A a).Nonempty) :
    (clusterGraph σ A).Reachable a (boundaryEntry σ A a h).val :=
  boundary_cycle_reachable_inv σ A (boundaryEntry_cycle σ A a h)

def boundaryRetained (σ : Rotation n) (A : Finset (Edge n)) (a : Dart n) : Finset (Dart n) :=
  Finset.univ.filter (fun b => b.1 ∈ A ∧ ((boundaryPerm σ A)⁻¹).SameCycle a b)

theorem boundaryRetained_nonempty (σ : Rotation n) (A : Finset (Edge n)) (a : Dart n) :
    (boundaryRetained σ A a).Nonempty ↔ (componentEdges σ A a).Nonempty := by
  constructor
  · rintro ⟨b, hb⟩
    have hm : b.1 ∈ A ∧ ((boundaryPerm σ A)⁻¹).SameCycle a b := by
      simpa only [boundaryRetained, Finset.mem_filter, Finset.mem_univ, true_and] using hb
    exact ⟨b.1, (mem_componentEdges σ A a b).mpr
      ⟨hm.1, boundary_cycle_reachable_inv σ A hm.2⟩⟩
  · intro h
    exact ⟨(boundaryEntry σ A a h).val, by
      simp only [boundaryRetained, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(boundaryEntry σ A a h).property, boundaryEntry_cycle σ A a h⟩⟩

def componentBoundaryEquiv (T : Decorated n) (A : Finset (Edge n)) (r : retainedDarts A) :
    {b : Dart (submapSize _ (componentRoot T.1.val A r)) //
      b ∈ faceDarts (componentDecoration T A r).1 (faceOf (componentDecoration T A r).1 (root _))} ≃
    {b : Dart n // b ∈ boundaryRetained T.1.val A r.val} :=
  Equiv.ofBijective (fun b => ⟨(componentDart T A r b.val).val, by
    have hb : faceOf (componentDecoration T A r).1 b.val =
        faceOf (componentDecoration T A r).1 (root _) := by
      simpa only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and] using b.property
    change faceOf (componentMap T.1 A r) b.val = faceOf (componentMap T.1 A r) (root _) at hb
    rw [component_face_iff, submapDartEquiv_root] at hb
    simp only [boundaryRetained, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨componentEdges_subset _ _ _ (componentDart T A r b.val).property, hb.symm⟩⟩)
    ⟨by
      intro b d he
      apply Subtype.ext
      apply (componentDart T A r).injective
      exact Subtype.ext (congrArg (fun z : {b : Dart n // b ∈ boundaryRetained T.1.val A r.val} => z.val) he),
    by
      intro b
      have hb : b.val.1 ∈ A ∧ ((boundaryPerm T.1.val A)⁻¹).SameCycle r.val b.val := by
        simpa only [boundaryRetained, Finset.mem_filter, Finset.mem_univ, true_and] using b.property
      let b' : retainedDarts (componentEdges T.1.val A r.val) := ⟨b.val,
        (mem_componentEdges _ _ _ _).mpr ⟨hb.1, boundary_cycle_reachable_inv _ _ hb.2⟩⟩
      let d := (componentDart T A r).symm b'
      have hd : (componentDart T A r d).val = b.val :=
        congrArg Subtype.val ((componentDart T A r).apply_symm_apply b')
      refine ⟨⟨d, ?_⟩, Subtype.ext hd⟩
      simp only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
      change faceOf (componentMap T.1 A r) d = faceOf (componentMap T.1 A r) (root _)
      rw [component_face_iff, submapDartEquiv_root]
      exact hd ▸ hb.2.symm⟩

theorem component_boundary_degree (T : Decorated n) (A : Finset (Edge n)) (r : retainedDarts A) :
    faceDegree (componentDecoration T A r).1 (faceOf (componentDecoration T A r).1 (root _)) =
      (boundaryRetained T.1.val A r.val).card := by
  have he := Fintype.card_congr (componentBoundaryEquiv T A r)
  simpa only [faceDegree, Fintype.card_coe] using he

#print axioms component_boundary_degree
end CriticalFK.P73
