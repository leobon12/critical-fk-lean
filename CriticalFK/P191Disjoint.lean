import CriticalFK.P84Area
import CriticalFK.P84Region

/-! Different interfaces of a finite decorated map have disjoint traces, and joining of matchings. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P191
open ST1 S03 P84

variable {n : ℕ+}

def OnSegment (M : Decorated n) (u : Flag n) (p : Triangle) : Prop :=
  if Occ M u then p.val.2 = 1/3 else p.val.1 + p.val.2 = 1/3

theorem onSegment_point (M : Decorated n) (u : Flag n) (s : unitInterval) :
    OnSegment M u (segmentPoint M.2 u s) := by
  unfold OnSegment segmentPoint
  by_cases h : Occ M u
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    change s.val/3 + (1 - s.val)/3 = 1/3; ring

theorem segment_step (M : Decorated n) (L : Interface M.1.val M.2) (u : Flag n) (p : Triangle)
    (i : Fin 3) (hp : barycentric p i = 0) (h : comp M u = L ∧ OnSegment M u p) :
    comp M (across M.1.val i u) = L ∧ OnSegment M (across M.1.val i u) p := by
  obtain ⟨h1, h2⟩ := h
  rcases side_cases M u i with rfl | ⟨he, ho⟩ | ⟨he, ho, hi⟩
  · rw [bary_one] at hp
    have hv : ∀ v : Flag n, OnSegment M v p ↔ p.val.2 = 1/3 := by
      intro v; unfold OnSegment; split_ifs <;> simp [hp]
    exact ⟨(comp_one M u).trans h1, (hv _).2 ((hv _).1 h2)⟩
  · refine ⟨?_, ?_⟩
    · rw [he]; exact (P70.seam_component M u).trans h1
    · unfold OnSegment at h2 ⊢; simp only [ho]; exact h2
  · exfalso
    unfold OnSegment at h2
    rcases hi with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
    · rw [bary_two] at hp
      rw [ite_eq_left h3, hp] at h2
      norm_num at h2
    · rw [bary_zero] at hp
      rw [ite_eq_right h3] at h2
      linarith

theorem interface_eq (M : Decorated n) {L L' : Interface M.1.val M.2} {x : FlagSphere M.1.val}
    (h : x ∈ interfaceTrace M.1.val M.2 L) (h' : x ∈ interfaceTrace M.1.val M.2 L') : L = L' := by
  obtain ⟨t, ht, s, rfl⟩ := h
  obtain ⟨u, hu, r, e⟩ := h'
  have h1 := glue_lift M (Q := fun q => comp M q.1 = L ∧ OnSegment M q.1 q.2)
    (fun u p i hp hq => segment_step M L u p i hp hq) (Quotient.exact e)
  have h2 := h1.mp ⟨ht, onSegment_point M t s⟩
  exact h2.1.symm.trans hu

/-- Two matchings of disjoint sets are one matching. -/
theorem union_matching {I J : Type*} {P : I → J → Prop} {A A' : Set I} {B B' : Set J}
    (hA : Disjoint A A') (hB : Disjoint B B') (h : ∃ e : A ≃ B, ∀ i, P i.val (e i).val)
    (h' : ∃ e : A' ≃ B', ∀ i, P i.val (e i).val) :
    ∃ e : (A ∪ A' : Set I) ≃ (B ∪ B' : Set J), ∀ i, P i.val (e i).val := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨((Equiv.Set.union hA).trans (Equiv.sumCongr e e')).trans (Equiv.Set.union hB).symm, ?_⟩
  rintro ⟨i, hi | hi⟩
  · have e1 : Equiv.Set.union hA ⟨i, Or.inl hi⟩ = Sum.inl ⟨i, hi⟩ :=
      Equiv.Set.union_apply_left (a := ⟨i, Or.inl hi⟩) hA hi
    simp only [Equiv.trans_apply, e1, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.Set.union_symm_apply_left]
    exact he ⟨i, hi⟩
  · have e1 : Equiv.Set.union hA ⟨i, Or.inr hi⟩ = Sum.inr ⟨i, hi⟩ :=
      Equiv.Set.union_apply_right (a := ⟨i, Or.inr hi⟩) hA hi
    simp only [Equiv.trans_apply, e1, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.Set.union_symm_apply_right]
    exact he' ⟨i, hi⟩

#print axioms interface_eq
#print axioms union_matching
end CriticalFK.P191
