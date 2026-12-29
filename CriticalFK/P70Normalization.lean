import CriticalFK.P70InverseLabels

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

def normalizeSide {n : ℕ+} (M : Decorated n) : TutteSide M ≃ RawSide n :=
  Equiv.sumCongr (Equiv.refl _) (triangleEquivDart M)

theorem normalize_seam {n : ℕ+} (M : Decorated n) (t : ST1.Flag n) :
    seam M t = rawSeam M.2 t := by
  unfold seam rawSeam
  split <;> simp [across_zero, across_two]

theorem normalize_triangle {n : ℕ+} (M : Decorated n) (t : ST1.Flag n) :
    triangleEquivDart M (triangleOf M t) = rawTriangle M.2 t := by
  change (triangleFlag M (triangleOf M t)).1 = _
  by_cases ht : firstFlag M t
  · rw [triangleFlag_of_first M t ht]
    rcases t with ⟨d, b⟩
    cases b <;> by_cases hd : d.1 ∈ M.2 <;>
      simp_all [firstFlag, rawTriangle]
  · rw [triangleFlag_of_second M t ht, normalize_seam]
    rcases t with ⟨d, b⟩
    cases b <;> by_cases hd : d.1 ∈ M.2 <;>
      simp_all [firstFlag, rawTriangle, rawSeam]

theorem normalize_next {n : ℕ+} (M : Decorated n) (a : TutteSide M) :
    normalizeSide M (tutteNext M a) = rawNext M.2 (normalizeSide M a) := by
  cases a with
  | inl t =>
    by_cases ht : firstFlag M t
    · rw [tutteNext_first M t ht]
      change Sum.inl (seam M t) = if t.2 = decide (t.1.1 ∉ M.2) then _ else _
      change t.2 = decide (t.1.1 ∉ M.2) at ht
      rw [ite_eq_left ht, normalize_seam]
      rfl
    · rw [tutteNext_second M t ht]
      change Sum.inr (triangleEquivDart M (triangleOf M t)) =
        if t.2 = decide (t.1.1 ∉ M.2) then _ else _
      change ¬ t.2 = decide (t.1.1 ∉ M.2) at ht
      rw [ite_eq_right ht, normalize_triangle]
      rfl
  | inr q =>
    change Sum.inl (triangleFlag M q) = Sum.inl ((triangleFlag M q).1,
      decide ((triangleFlag M q).1.1 ∉ M.2))
    exact congrArg Sum.inl (Prod.ext rfl (triangleFlag_first M q))

theorem normalize_flip {n : ℕ+} (M : Decorated n) (a : TutteSide M) :
    normalizeSide M (tutteFlip M a) = rawFlip M.1.val (normalizeSide M a) := by
  cases a with
  | inl t => rfl
  | inr q =>
    change Sum.inr (triangleFlag M (triangleOf M (otherSeam M (triangleFlag M q)))).1 =
      Sum.inr (edgeFlip n (triangleFlag M q).1)
    rw [triangleFlag_otherSeam]

def RawEncoding.toOccurrence {n m : ℕ+} {σ : Rotation n} {A : Finset (Edge n)}
    {T : Decorated m} (enc : RawEncoding σ A T) (hp : Planar σ)
    (hcross : ∀ a, a.1 ∈ T.2 ↔ ∃ t, enc.darts a = .inl t)
    (hroot : enc.darts (root m) = .inl (root n, false)) :
    OccurrenceEncoding (⟨σ, hp⟩, A) T where
  darts := enc.darts.trans (normalizeSide (⟨σ, hp⟩, A)).symm
  flip a := by
    apply (normalizeSide (⟨σ, hp⟩, A)).injective
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, normalize_flip]
    exact enc.flip a
  face a := by
    apply (normalizeSide (⟨σ, hp⟩, A)).injective
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, normalize_next]
    exact enc.face a
  crossed a := by
    rw [hcross]
    constructor
    · rintro ⟨t, ht⟩; exact ⟨t, by change (normalizeSide _).symm (enc.darts a) = _; rw [ht]; rfl⟩
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have he := congrArg (normalizeSide (⟨σ, hp⟩, A)) ht
      change (normalizeSide (⟨σ, hp⟩, A)) ((normalizeSide (⟨σ, hp⟩, A)).symm (enc.darts a)) = Sum.inl t at he
      simpa only [Equiv.apply_symm_apply] using he
  root_eq := by
    change (normalizeSide _).symm (enc.darts (root m)) = _
    rw [hroot]; rfl

#print axioms RawEncoding.toOccurrence
end CriticalFK.P70
