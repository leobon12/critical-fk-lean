import CriticalFK.P70Flags

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

/-- A triangle is indexed by the dart of its distinguished flag. -/
def triangleEquivDart {n : ℕ+} (M : Decorated n) : TutteTriangle M ≃ Dart n where
  toFun q := (triangleFlag M q).1
  invFun d := triangleOf M (d, decide (d.1 ∉ M.2))
  left_inv q := by
    dsimp only
    have he : ((triangleFlag M q).1, decide ((triangleFlag M q).1.1 ∉ M.2)) =
        triangleFlag M q := by
      exact Prod.ext rfl (triangleFlag_first M q).symm
    rw [he, triangleOf_triangleFlag]
  right_inv d := by
    dsimp only
    rw [triangleFlag_of_first M (d, decide (d.1 ∉ M.2)) rfl]

instance tutteTriangleFintype {n : ℕ+} (M : Decorated n) : Fintype (TutteTriangle M) :=
  Fintype.ofEquiv (Dart n) (triangleEquivDart M).symm

theorem triangle_card {n : ℕ+} (M : Decorated n) :
    Fintype.card (TutteTriangle M) = 2 * (n : ℕ) := by
  rw [Fintype.card_congr (triangleEquivDart M)]
  simp [Dart, Nat.mul_comm]

theorem tutteSide_card {n : ℕ+} (M : Decorated n) :
    Fintype.card (TutteSide M) = 6 * (n : ℕ) := by
  simp [TutteSide, ST1.Flag, Dart, triangle_card]
  omega

theorem tutteNext_first {n : ℕ+} (M : Decorated n) (t : Flag n)
    (ht : firstFlag M t) : tutteNext M (.inl t) = .inl (seam M t) := by
  exact ite_eq_left ht

theorem tutteNext_second {n : ℕ+} (M : Decorated n) (t : Flag n)
    (ht : ¬ firstFlag M t) : tutteNext M (.inl t) = .inr (triangleOf M t) := by
  exact ite_eq_right ht

theorem tutteNext_cube {n : ℕ+} (M : Decorated n) (a : TutteSide M) :
    tutteNext M (tutteNext M (tutteNext M a)) = a := by
  cases a with
  | inl t =>
    by_cases ht : firstFlag M t
    · rw [tutteNext_first M t ht,
        tutteNext_second M _ (by simpa only [firstFlag_seam, not_not] using ht)]
      change Sum.inl (triangleFlag M (triangleOf M (seam M t))) = Sum.inl t
      rw [triangleOf_seam, triangleFlag_of_first M t ht]
    · rw [tutteNext_second M t ht]
      change tutteNext M (.inl (triangleFlag M (triangleOf M t))) = .inl t
      rw [tutteNext_first M _ (triangleFlag_first _ _), triangleFlag_of_second M t ht,
        seam_involutive]
  | inr q =>
    change tutteNext M (tutteNext M (.inl (triangleFlag M q))) = .inr q
    rw [tutteNext_first M _ (triangleFlag_first _ _),
      tutteNext_second M _ (by
        simpa only [firstFlag_seam, not_not] using triangleFlag_first M q),
      triangleOf_seam, triangleOf_triangleFlag]

theorem tutteNext_ne {n : ℕ+} (M : Decorated n) (a : TutteSide M) :
    tutteNext M a ≠ a := by
  cases a with
  | inl t =>
    by_cases ht : firstFlag M t
    · rw [tutteNext_first M t ht]
      exact fun h => seam_ne M t (Sum.inl.inj h)
    · rw [tutteNext_second M t ht]
      exact fun h => nomatch h
  | inr q => exact fun h => nomatch h

def tutteNextPerm {n : ℕ+} (M : Decorated n) : Equiv.Perm (TutteSide M) where
  toFun := tutteNext M
  invFun a := tutteNext M (tutteNext M a)
  left_inv := tutteNext_cube M
  right_inv := tutteNext_cube M

/-- The other diagonal side exchanges the two triangles of one quadrangle. -/
def otherSeam {n : ℕ+} (M : Decorated n) (t : Flag n) : Flag n :=
  across M.1.val (if t.1.1 ∈ M.2 then 2 else 0) t

theorem otherSeam_edge {n : ℕ+} (M : Decorated n) (t : Flag n) :
    (otherSeam M t).1.1 = t.1.1 := by
  unfold otherSeam
  split <;> simp [across_zero, across_two, edgeFlip_apply]

theorem otherSeam_bit {n : ℕ+} (M : Decorated n) (t : Flag n) :
    (otherSeam M t).2 = !t.2 := across_bit _ _ _

theorem otherSeam_involutive {n : ℕ+} (M : Decorated n) :
    Function.Involutive (otherSeam M) := by
  intro t
  unfold otherSeam
  by_cases ht : t.1.1 ∈ M.2 <;>
    simp [ht, across_zero, across_two, edgeFlip_apply]

theorem otherSeam_seam {n : ℕ+} (M : Decorated n) (t : Flag n) :
    otherSeam M (seam M t) = (edgeFlip n t.1, t.2) := by
  unfold otherSeam
  rw [seam_edge]
  unfold seam
  split <;> simp [across_zero, across_two, edgeFlip_apply]

theorem seam_otherSeam {n : ℕ+} (M : Decorated n) (t : Flag n) :
    seam M (otherSeam M t) = (edgeFlip n t.1, t.2) := by
  unfold seam
  rw [otherSeam_edge]
  unfold otherSeam
  split <;> simp [across_zero, across_two, edgeFlip_apply]

theorem firstFlag_otherSeam {n : ℕ+} (M : Decorated n) (t : Flag n) :
    firstFlag M (otherSeam M t) ↔ ¬ firstFlag M t := by
  simp only [firstFlag, otherSeam_bit, otherSeam_edge]
  cases hb : t.2 <;> by_cases ht : t.1.1 ∈ M.2 <;> simp [ht]

theorem triangleFlag_otherSeam {n : ℕ+} (M : Decorated n) (q : TutteTriangle M) :
    triangleFlag M (triangleOf M (otherSeam M (triangleFlag M q))) =
      (edgeFlip n (triangleFlag M q).1, (triangleFlag M q).2) := by
  rw [triangleFlag_of_second M _ (by
    simpa only [firstFlag_otherSeam, not_not] using triangleFlag_first M q),
    seam_otherSeam]

theorem tutteFlip_involutive {n : ℕ+} (M : Decorated n) :
    Function.Involutive (tutteFlip M) := by
  intro a
  cases a with
  | inl t =>
    change Sum.inl (across M.1.val 1 (across M.1.val 1 t)) = Sum.inl t
    rw [across_involutive]
  | inr q =>
    change Sum.inr (triangleOf M (otherSeam M
      (triangleFlag M (triangleOf M (otherSeam M (triangleFlag M q)))))) = .inr q
    rw [triangleFlag_otherSeam, ← otherSeam_seam M (triangleFlag M q),
      otherSeam_involutive, triangleOf_seam, triangleOf_triangleFlag]

theorem tutteFlip_ne {n : ℕ+} (M : Decorated n) (a : TutteSide M) :
    tutteFlip M a ≠ a := by
  cases a with
  | inl t => exact fun h => across_ne _ _ _ (Sum.inl.inj h)
  | inr q =>
    intro h
    have he := congrArg (fun q => (triangleFlag M q).1) (Sum.inr.inj h)
    change (triangleFlag M (triangleOf M (otherSeam M (triangleFlag M q)))).1 =
      (triangleFlag M q).1 at he
    rw [triangleFlag_otherSeam] at he
    have hb := congrArg Prod.snd he
    rw [edgeFlip_apply] at hb
    exact (Bool.not_eq_self _).mp hb

def tutteFlipPerm {n : ℕ+} (M : Decorated n) : Equiv.Perm (TutteSide M) :=
  (tutteFlip_involutive M).toPerm

#print axioms triangle_card
#print axioms tutteNext_cube
#print axioms tutteFlip_involutive
#print axioms tutteFlip_ne
end CriticalFK.P70
