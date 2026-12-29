import CriticalFK.P489Skin
import CriticalFK.S48DefsFinite

/-! P489: a function on the sides of the Tutte triangles which depends only on the initial vertex gives values at the
corners of the flags. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P489
open ST1 S03 P70

variable {n : ℕ+} (M : Decorated n)

theorem first_iff (t : Flag n) : firstFlag M t ↔ (t.2 = true ↔ ¬ occ M t) := by
  unfold firstFlag occ
  cases t.2 <;> by_cases h : t.1.1 ∈ M.2 <;> simp [h]

theorem first_base (t : Flag n) : firstFlag M (base M t) ↔ ¬ firstFlag M t := by
  rw [first_iff, first_iff, occ_base, base_bit]
  cases t.2 <;> by_cases h : occ M t <;> simp [h]

theorem flip_tri (t : Flag n) : tutteFlip M (.inr (triangleOf M t)) = .inr (triangleOf M (base M t)) := by
  rw [tutteFlip_triangleOf]
  congr 2
  unfold otherSeam base bi occ; split_ifs <;> rfl

theorem flip_flag (t : Flag n) : tutteFlip M (.inl t) = .inl (across M.1.val 1 t) := rfl

/-- The function depends on the initial vertex only. -/
def TVF (V : TutteSide M → ℂ) : Prop := ∀ s, V (tutteNext M s) = V (tutteFlip M s)

variable {M} {V : TutteSide M → ℂ} (h : TVF M V)
include h

theorem v_seam {t : Flag n} (ht : firstFlag M t) : V (.inl (seam M t)) = V (.inl (across M.1.val 1 t)) := by
  rw [← tutteNext_first M t ht, h]; rfl

theorem v_tri {t : Flag n} (ht : ¬ firstFlag M t) : V (.inr (triangleOf M t)) = V (.inl (across M.1.val 1 t)) := by
  rw [← tutteNext_second M t ht, h]; rfl

theorem v_base {t : Flag n} (ht : firstFlag M t) : V (.inl t) = V (.inl (across M.1.val 1 (base M t))) := by
  have h1 := h (.inr (triangleOf M t))
  rw [flip_tri] at h1
  have h2 : tutteNext M (.inr (triangleOf M t)) = .inl t := by
    change Sum.inl (triangleFlag M (triangleOf M t)) = _
    rw [triangleFlag_of_first M t ht]
  rw [h2] at h1
  rw [h1]; exact v_tri h (by rw [first_base]; exact not_not.2 ht)
omit h

variable (M V) in
def w0 (t : Flag n) : ℂ := if t.2 then V (.inl (across M.1.val 1 t)) else V (.inl t)
variable (M V) in
def w2 (t : Flag n) : ℂ := if t.2 then V (.inl t) else V (.inl (across M.1.val 1 t))

theorem w0_link (t : Flag n) : w0 M V (across M.1.val 1 t) = w0 M V t := by
  unfold w0; rw [link_bit, one_one]; cases t.2 <;> rfl
theorem w2_link (t : Flag n) : w2 M V (across M.1.val 1 t) = w2 M V t := by
  unfold w2; rw [link_bit, one_one]; cases t.2 <;> rfl

include h
theorem w0_two (t : Flag n) : w0 M V (across M.1.val 2 t) = w0 M V t := by
  by_cases ho : occ M t
  · have e : across M.1.val 2 t = base M t := by unfold base bi; rw [ite_eq_left ho]
    rw [e]; unfold w0; rw [base_bit]
    cases hb : t.2
    · have hf : firstFlag M t := by rw [first_iff, hb]; simp [ho]
      simpa using (v_base h hf).symm
    · have hf : firstFlag M (base M t) := by rw [first_base, first_iff, hb]; simp [ho]
      simpa [base_base] using v_base h hf
  · have e : across M.1.val 2 t = seam M t := by rw [seam_eq]; unfold si; rw [ite_eq_right ho]
    rw [e]; unfold w0; rw [seam_bit]
    cases hb : t.2
    · have hf : firstFlag M (seam M t) := by rw [firstFlag_seam, first_iff, hb]; simp [ho]
      simpa [seam_seam] using (v_seam h hf).symm
    · have hf : firstFlag M t := by rw [first_iff, hb]; simp [ho]
      simpa using v_seam h hf

theorem w2_zero (t : Flag n) : w2 M V (across M.1.val 0 t) = w2 M V t := by
  by_cases ho : occ M t
  · have e : across M.1.val 0 t = seam M t := by rw [seam_eq]; unfold si; rw [ite_eq_left ho]
    rw [e]; unfold w2; rw [seam_bit]
    cases hb : t.2
    · have hf : firstFlag M t := by rw [first_iff, hb]; simp [ho]
      simpa using v_seam h hf
    · have hf : firstFlag M (seam M t) := by rw [firstFlag_seam, first_iff, hb]; simp [ho]
      simpa [seam_seam] using (v_seam h hf).symm
  · have e : across M.1.val 0 t = base M t := by unfold base bi; rw [ite_eq_right ho]
    rw [e]; unfold w2; rw [base_bit]
    cases hb : t.2
    · have hf : firstFlag M (base M t) := by rw [first_base, first_iff, hb]; simp [ho]
      simpa [base_base] using v_base h hf
    · have hf : firstFlag M t := by rw [first_iff, hb]; simp [ho]
      simpa using (v_base h hf).symm

/-- The value at the initial vertex of a side. -/
theorem skin_origin (S : Skin M) (h0 : S.v0 = w0 M V) (h2 : S.v2 = w2 M V) (s : TutteSide M) :
    S.c (I01.sideOrigin M s) = V s := by
  rcases s with t | q
  · change S.c (flagInclusion M.1.val t (triangleCorner (if t.2 then 2 else 0))) = _
    cases hb : t.2
    · simp only [Bool.false_eq_true, ite_false]
      rw [S.c_corner0, h0, w0, hb]; rfl
    · simp only [ite_true]
      rw [S.c_corner2, h2, w2, hb]; rfl
  · have hf := triangleFlag_first M q
    have hq := triangleOf_triangleFlag M q
    change S.c (flagInclusion M.1.val (seam M (triangleFlag M q)) (triangleCorner (if (triangleFlag M q).2 then 2 else 0))) = _
    generalize triangleFlag M q = t at hf hq
    subst hq
    have hs : ¬ firstFlag M (seam M t) := by rw [firstFlag_seam]; exact not_not.2 hf
    rw [← triangleOf_seam, v_tri h hs]
    cases hb : t.2
    · simp only [Bool.false_eq_true, ite_false]
      rw [S.c_corner0, h0, w0, seam_bit, hb]; rfl
    · simp only [ite_true]
      rw [S.c_corner2, h2, w2, seam_bit, hb]; rfl
end CriticalFK.P489
