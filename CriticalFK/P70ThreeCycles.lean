import CriticalFK.P70Naturality

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

def permGraph {α : Type} (p : Equiv.Perm α) : SimpleGraph α :=
  relationGraph (fun a b => p a = b)

theorem perm_component_mem {α : Type} [Fintype α] (p : Equiv.Perm α) (a : α)
    (s : Finset α) (ha : a ∈ s) (hs : ∀ b, p b ∈ s ↔ b ∈ s) :
    Finset.univ.filter (fun b => (permGraph p).connectedComponentMk b =
      (permGraph p).connectedComponentMk a) ⊆ s := by
  intro b hb
  have hab := SimpleGraph.ConnectedComponent.eq.mp (Finset.mem_filter.mp hb).2
  have he := reachable_invariant (permGraph p) (fun b => b ∈ s) (fun x y h => by
    rcases h.2 with h | h
    · rw [← h]; exact propext (hs x).symm
    · rw [← h]; exact propext (hs y)) hab
  exact he.mpr ha

theorem perm_three_cycle {α : Type} [Fintype α] (p : Equiv.Perm α) (a : α)
    (hcard : (Finset.univ.filter (fun b => (permGraph p).connectedComponentMk b =
      (permGraph p).connectedComponentMk a)).card = 3) :
    p (p (p a)) = a ∧ p a ≠ a ∧ p (p a) ≠ a := by
  let s := Finset.univ.filter (fun b => (permGraph p).connectedComponentMk b =
    (permGraph p).connectedComponentMk a)
  have hm : ∀ k : ℕ, (p ^ k) a ∈ s := by
    intro k
    induction k with
    | zero => simp [s]
    | succ k ih =>
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at ih ⊢
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (component_perm_step p _).trans ih
  have hn : p a ≠ a := by
    intro h
    have hsub := perm_component_mem p a {a} (by simp) (fun b => by
      simp only [Finset.mem_singleton]
      constructor
      · intro hb; exact p.injective (hb.trans h.symm)
      · intro hb; rw [hb, h])
    have hh := Finset.card_le_card hsub
    rw [hcard] at hh
    simp at hh
  have hn2 : p (p a) ≠ a := by
    intro h
    have hsub := perm_component_mem p a {a, p a} (by simp) (fun b => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (hb | hb)
        · exact Or.inr (p.injective (hb.trans h.symm))
        · exact Or.inl (p.injective hb)
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl h)
    have hh := Finset.card_le_card hsub
    rw [hcard] at hh
    have hle : ({a, p a} : Finset α).card ≤ 2 := by
      exact (Finset.card_insert_le a {p a}).trans (by simp)
    omega
  have h21 : p (p a) ≠ p a := fun h => hn (p.injective h)
  have hs3 : ({a, p a, p (p a)} : Finset α) ⊆ s := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · simpa using hm 0
    · simpa using hm 1
    · simpa only [pow_two, Equiv.Perm.mul_apply] using hm 2
  have hc3 : ({a, p a, p (p a)} : Finset α).card = 3 := by simp [hn.symm, hn2.symm, h21.symm]
  have he : ({a, p a, p (p a)} : Finset α) = s :=
    Finset.eq_of_subset_of_card_le hs3 (by simpa only [hc3] using hcard.le)
  have hp3 : p (p (p a)) ∈ s := by
    simpa only [pow_succ, pow_two, Equiv.Perm.mul_apply, pow_one, pow_zero,
      Equiv.Perm.one_apply] using hm 3
  rw [← he] at hp3
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp3
  refine ⟨?_, hn, hn2⟩
  rcases hp3 with h | h | h
  · exact h
  · exact (hn2 (p.injective h)).elim
  · exact (hn (p.injective (p.injective h))).elim

theorem sphere_face_cycle {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (a : Dart m) :
    faceRotation T.1.val (faceRotation T.1.val (faceRotation T.1.val a)) = a ∧
    faceRotation T.1.val a ≠ a ∧
    faceRotation T.1.val (faceRotation T.1.val a) ≠ a :=
  perm_three_cycle (faceRotation T.1.val) a (h.1 (faceOf T.1 a)).1

theorem sphere_face_darts {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (a : Dart m) :
    faceDarts T.1 (faceOf T.1 a) =
      {a, faceRotation T.1.val a, faceRotation T.1.val (faceRotation T.1.val a)} := by
  have hc := sphere_face_cycle T h a
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;>
      apply Finset.mem_filter.mpr <;> refine ⟨Finset.mem_univ _, ?_⟩
    · rfl
    · exact vertex_step _ _
    · exact (vertex_step _ _).trans (vertex_step _ _)
  · have hc := sphere_face_cycle T h a
    have hne : faceRotation T.1.val (faceRotation T.1.val a) ≠ faceRotation T.1.val a :=
      fun he => hc.2.1 ((faceRotation T.1.val).injective he)
    have ht := (h.1 (faceOf T.1 a)).1
    change (faceDarts T.1 (faceOf T.1 a)).card = 3 at ht
    simp [hc.2.1.symm, hc.2.2.symm, hne.symm, ht]

#print axioms sphere_face_cycle
#print axioms sphere_face_darts
end CriticalFK.P70
