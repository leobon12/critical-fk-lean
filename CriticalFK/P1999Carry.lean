import CriticalFK.P1999Sides
import CriticalFK.P1613Iso

/-! P1999: two caps of one disk are carried to each other by a relabelling of the darts. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1999
open ST1 S03 I01 P526 P84

variable {n : ℕ+} {M N : Decorated n} {f : TutteSide M ≃ TutteSide N}

theorem first_across (M : Decorated n) {i : Fin 3} (hi : i ≠ 1) (t : Flag n) :
    P70.firstFlag M (across M.1.val i t) ↔ ¬ P70.firstFlag M t := by
  have h1 : (across M.1.val i t).1.1 = t.1.1 := by
    fin_cases i
    · rfl
    · exact absurd rfl hi
    · rfl
  unfold P70.firstFlag
  rw [h1, P70.across_bit]
  cases t.2 <;> by_cases h : t.1.1 ∈ M.2 <;> simp [h]

/-- A map of flags which commutes with all crossings is a relabelling of the darts. -/
theorem carries_of {φ : Flag n → Flag n} (inj : Function.Injective φ) (bit : ∀ t, (φ t).2 = t.2)
    (occ : ∀ t, t.1.1 ∈ M.2 ↔ (φ t).1.1 ∈ N.2) (ac : ∀ i t, φ (across M.1.val i t) = across N.1.val i (φ t)) :
    ∃ π, Carries π M N ∧ ∀ t, moveFlag π t = φ t := by
  let g : Dart n → Dart n := fun d => (φ (d, false)).1
  have mv : ∀ d b, φ (d, b) = (g d, b) := fun d b => by
    cases b
    · exact Prod.ext rfl (bit _)
    · have := ac 2 (d, false)
      rw [P70.across_two] at this
      change φ (d, true) = _ at this
      rw [this, P70.across_two]
      exact Prod.ext rfl (by rw [bit]; rfl)
  have gi : Function.Injective g := fun a b hab => by
    have := inj (a₁ := (a, false)) (a₂ := (b, false)) (by rw [mv, mv, hab])
    exact congrArg Prod.fst this
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 gi), ⟨fun d => ?_, fun d => ?_, fun d => ?_⟩, fun t => (mv t.1 t.2).symm⟩
  · have := ac 0 (d, false)
    rw [P70.across_zero, mv, mv, P70.across_zero] at this
    exact congrArg Prod.fst this
  · have := ac 1 (d, false)
    rw [P70.across_one, mv, P70.across_one] at this
    simp only [Bool.false_eq_true, ite_false] at this
    rw [mv] at this
    exact congrArg Prod.fst this
  · exact occ (d, false)

/-- **An isomorphism of the sides of triangles which keeps the colours is a relabelling of the darts.** -/
theorem carry_of (h : P1613.TIso M N f) (hc : ∀ a, P70.sideColor N (f a) = P70.sideColor M a) :
    ∃ π, Carries π M N ∧ ∀ a, sideOf π M N a = f a := by
  have h0 : ∀ t : Flag n, ∃ u, f (.inl t) = .inl u := fun t => (h.cross (.inl t)).1 ⟨t, rfl⟩
  choose φ hφ using h0
  have bit : ∀ t, (φ t).2 = t.2 := fun t => by
    have h1 := hc (.inl t)
    rw [hφ] at h1
    change (!(φ t).2) = !t.2 at h1
    revert h1
    cases (φ t).2 <;> cases t.2 <;> simp
  have fir : ∀ t, P70.firstFlag N (φ t) ↔ P70.firstFlag M t := fun t => by
    have h1 := h.face (.inl t)
    rw [hφ] at h1
    by_cases a : P70.firstFlag M t <;> by_cases b : P70.firstFlag N (φ t)
    · simp [a, b]
    · rw [P70.tutteNext_first M t a, hφ, P70.tutteNext_second N _ b] at h1; cases h1
    · rw [P70.tutteNext_second M t a, P70.tutteNext_first N _ b] at h1
      obtain ⟨u, hu⟩ := (h.cross (.inr (triangleOf M t))).2 ⟨_, h1⟩
      cases hu
    · simp [a, b]
  have occ : ∀ t, t.1.1 ∈ M.2 ↔ (φ t).1.1 ∈ N.2 := fun t => by
    have h1 := fir t
    unfold P70.firstFlag at h1
    rw [bit] at h1
    by_cases a : t.1.1 ∈ M.2 <;> by_cases b : (φ t).1.1 ∈ N.2 <;> cases ht : t.2 <;> simp_all
  have tri : ∀ t, f (.inr (triangleOf M t)) = .inr (triangleOf N (φ t)) := by
    have key : ∀ t, ¬ P70.firstFlag M t → f (.inr (triangleOf M t)) = .inr (triangleOf N (φ t)) := fun t ht => by
      have h1 := h.face (.inl t)
      rwa [hφ, P70.tutteNext_second M t ht, P70.tutteNext_second N _ (by rwa [fir])] at h1
    intro t
    by_cases ht : P70.firstFlag M t
    · have h1 := key (seam M t) (by rw [P70.firstFlag_seam]; exact not_not.2 ht)
      have h2 := h.face (.inl t)
      rw [hφ, P70.tutteNext_first M t ht, hφ, P70.tutteNext_first N _ ((fir t).2 ht)] at h2
      rw [P70.triangleOf_seam, Sum.inl.inj h2, P70.triangleOf_seam] at h1
      exact h1
    · exact key t ht
  have two : ∀ (K : Decorated n) (a b : Flag n), triangleOf K a = triangleOf K b → a.2 = b.2 → a = b := fun K a b hab hb => by
    rcases (P70.triangleOf_eq_iff K _ _).1 hab with h2 | h2
    · first | exact h2 | exact h2.symm
    · exfalso
      have h3 := congrArg Prod.snd h2
      unfold seam at h3
      rw [P70.across_bit] at h3
      revert h3 hb
      cases a.2 <;> cases b.2 <;> simp
  have sm : ∀ t, φ (seam M t) = seam N (φ t) := fun t => by
    refine two N _ _ ?_ ?_
    · rw [P70.triangleOf_seam]
      exact Sum.inr.inj (by rw [← tri, ← tri, P70.triangleOf_seam])
    · rw [bit]; unfold seam; rw [P70.across_bit, P70.across_bit, bit]
  have ot1 : ∀ t, P70.firstFlag M t → φ (P70.otherSeam M t) = P70.otherSeam N (φ t) := fun t ht => by
    have h1 := h.flip (.inr (triangleOf M t))
    rw [tri] at h1
    change f (.inr (triangleOf M (P70.otherSeam M (triangleFlag M (triangleOf M t))))) =
      Sum.inr (triangleOf N (P70.otherSeam N (triangleFlag N (triangleOf N (φ t))))) at h1
    rw [P70.triangleFlag_of_first M t ht, P70.triangleFlag_of_first N _ ((fir t).2 ht), tri] at h1
    refine two N _ _ (Sum.inr.inj h1) ?_
    rw [bit]; unfold P70.otherSeam; rw [P70.across_bit, P70.across_bit, bit]
  have ac : ∀ i t, P70.firstFlag M t → φ (across M.1.val i t) = across N.1.val i (φ t) := fun i t ht => by
    have a0 := sm t
    have a2 := ot1 t ht
    unfold seam at a0
    unfold P70.otherSeam at a2
    simp only [← occ] at a0 a2
    have a1 : φ (across M.1.val 1 t) = across N.1.val 1 (φ t) := by
      have := h.flip (.inl t)
      rw [hφ] at this
      exact Sum.inl.inj ((hφ _).symm.trans this)
    fin_cases i
    · by_cases b : t.1.1 ∈ M.2
      · simpa [b] using a0
      · simpa [b] using a2
    · exact a1
    · by_cases b : t.1.1 ∈ M.2
      · simpa [b] using a2
      · simpa [b] using a0
  have ac' : ∀ i t, φ (across M.1.val i t) = across N.1.val i (φ t) := fun i t => by
    by_cases ht : P70.firstFlag M t
    · exact ac i t ht
    by_cases hi : i = 1
    · subst hi
      have := h.flip (.inl t)
      rw [hφ] at this
      exact Sum.inl.inj ((hφ _).symm.trans this)
    · have := ac i _ ((first_across M hi t).2 ht)
      rw [P70.across_involutive] at this
      rw [this, P70.across_involutive]
  have inj : Function.Injective φ := fun a b hab => Sum.inl.inj (f.injective (by rw [hφ, hφ, hab]))
  obtain ⟨π, hC, hπ⟩ := carries_of inj bit occ ac'
  refine ⟨π, hC, fun a => ?_⟩
  cases a with
  | inl t => rw [hφ]; exact congrArg Sum.inl (hπ t)
  | inr q =>
    change Sum.inr _ = _
    rw [hπ, ← tri, P70.triangleOf_triangleFlag]
end CriticalFK.P1999
