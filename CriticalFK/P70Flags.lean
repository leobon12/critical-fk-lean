import CriticalFK.S03DefsTutte

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

theorem edgeFlip_apply {n : ℕ+} (d : Dart n) : edgeFlip n d = (d.1, !d.2) := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

theorem across_zero {n : ℕ+} (σ : Rotation n) (t : Flag n) :
    across σ 0 t = (edgeFlip n t.1, !t.2) := rfl

theorem across_two {n : ℕ+} (σ : Rotation n) (t : Flag n) :
    across σ 2 t = (t.1, !t.2) := rfl

theorem across_one {n : ℕ+} (σ : Rotation n) (t : Flag n) :
    across σ 1 t = if t.2 then (σ.symm t.1, false) else (σ t.1, true) := rfl

theorem across_involutive {n : ℕ+} (σ : Rotation n) (i : Fin 3) :
    Function.Involutive (across σ i) := by
  intro t
  fin_cases i
  · simp [across_zero, edgeFlip_apply]
  · rcases t with ⟨d, b⟩
    cases b <;> simp [across_one]
  · simp [across_two]

theorem across_bit {n : ℕ+} (σ : Rotation n) (i : Fin 3) (t : Flag n) :
    (across σ i t).2 = !t.2 := by
  fin_cases i <;> cases hb : t.2 <;> simp [across, hb]

theorem across_ne {n : ℕ+} (σ : Rotation n) (i : Fin 3) (t : Flag n) :
    across σ i t ≠ t := by
  intro h
  have hh := congrArg Prod.snd h
  rw [across_bit] at hh
  cases hb : t.2 <;> simp [hb] at hh

theorem seam_edge {n : ℕ+} (M : Decorated n) (t : Flag n) :
    (seam M t).1.1 = t.1.1 := by
  unfold seam
  split <;> simp [across_zero, across_two, edgeFlip_apply]

theorem seam_bit {n : ℕ+} (M : Decorated n) (t : Flag n) :
    (seam M t).2 = !t.2 := across_bit _ _ _

theorem seam_involutive {n : ℕ+} (M : Decorated n) : Function.Involutive (seam M) := by
  intro t
  unfold seam at *
  by_cases ht : t.1.1 ∈ M.2 <;>
    simp [ht, across_zero, across_two, edgeFlip_apply]

theorem seam_ne {n : ℕ+} (M : Decorated n) (t : Flag n) : seam M t ≠ t :=
  across_ne _ _ _

/-- The equivalence closure of the seam relation has precisely two members. -/
theorem seam_eqv_iff {n : ℕ+} (M : Decorated n) (t u : Flag n) :
    Relation.EqvGen (fun a b => seam M a = b) t u ↔ u = t ∨ u = seam M t := by
  constructor
  · intro h
    induction h with
    | rel a b h => exact Or.inr h.symm
    | refl a => exact Or.inl rfl
    | symm a b h ih =>
      rcases ih with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, seam_involutive])
    | trans a b c hab hbc ihab ihbc =>
      rcases ihab with rfl | rfl <;> rcases ihbc with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (seam_involutive M a)
  · rintro (rfl | rfl)
    · exact .refl _
    · exact .rel _ _ rfl

theorem triangleOf_eq_iff {n : ℕ+} (M : Decorated n) (t u : Flag n) :
    triangleOf M t = triangleOf M u ↔ u = t ∨ u = seam M t := by
  exact Quotient.eq.trans (seam_eqv_iff M t u)

theorem triangleOf_seam {n : ℕ+} (M : Decorated n) (t : Flag n) :
    triangleOf M (seam M t) = triangleOf M t := by
  apply (triangleOf_eq_iff M _ _).2
  exact Or.inr (seam_involutive M t).symm

def firstFlag {n : ℕ+} (M : Decorated n) (t : Flag n) : Prop :=
  t.2 = decide (t.1.1 ∉ M.2)

theorem firstFlag_seam {n : ℕ+} (M : Decorated n) (t : Flag n) :
    firstFlag M (seam M t) ↔ ¬ firstFlag M t := by
  simp only [firstFlag, seam_bit, seam_edge]
  cases t.2 <;> by_cases ht : t.1.1 ∈ M.2 <;> simp [ht]

theorem triangleFlag_first {n : ℕ+} (M : Decorated n) (q : TutteTriangle M) :
    firstFlag M (triangleFlag M q) := by
  unfold triangleFlag
  split
  · assumption
  · exact (firstFlag_seam M _).2 ‹_›

theorem triangleOf_triangleFlag {n : ℕ+} (M : Decorated n) (q : TutteTriangle M) :
    triangleOf M (triangleFlag M q) = q := by
  unfold triangleFlag
  split
  · exact Quotient.out_eq _
  · rw [triangleOf_seam]
    exact Quotient.out_eq _

theorem firstFlag_unique {n : ℕ+} (M : Decorated n) (t u : Flag n)
    (ht : firstFlag M t) (hu : firstFlag M u)
    (h : triangleOf M t = triangleOf M u) : t = u := by
  rcases (triangleOf_eq_iff M t u).1 h with h | h
  · exact h.symm
  · subst u
    exact ((firstFlag_seam M t).1 hu ht).elim

theorem triangleFlag_of_first {n : ℕ+} (M : Decorated n) (t : Flag n)
    (ht : firstFlag M t) : triangleFlag M (triangleOf M t) = t :=
  firstFlag_unique M _ _ (triangleFlag_first _ _) ht (triangleOf_triangleFlag _ _)

theorem triangleFlag_of_second {n : ℕ+} (M : Decorated n) (t : Flag n)
    (ht : ¬ firstFlag M t) : triangleFlag M (triangleOf M t) = seam M t := by
  rw [← triangleOf_seam M t]
  exact triangleFlag_of_first M _ ((firstFlag_seam M t).2 ht)

/-- The two flags, and no others, account for each triangle occurrence. -/
theorem triangle_has_two_flags {n : ℕ+} (M : Decorated n) (q : TutteTriangle M) :
    (Finset.univ.filter (fun t : Flag n => triangleOf M t = q)).card = 2 := by
  have he : Finset.univ.filter (fun t : Flag n => triangleOf M t = q) =
      {triangleFlag M q, seam M (triangleFlag M q)} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    rw [← triangleOf_triangleFlag M q] at *
    rw [eq_comm, triangleOf_eq_iff]
    rw [triangleOf_triangleFlag]
  rw [he, Finset.card_pair (seam_ne M _).symm]

end CriticalFK.P70
