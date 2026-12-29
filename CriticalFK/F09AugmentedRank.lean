import CriticalFK.F09WeightedBasis

noncomputable section
open scoped BigOperators
namespace CriticalFK.F09

theorem submatrix_mul_of_support {I R J R' J' : Type*} [Fintype I]
    (C : Matrix R I ℚ) (K : Matrix I J ℚ) (P : I → Prop) [DecidablePred P]
    (r : R' → R) (c : J' → J)
    (hK : ∀ i, ¬P i → ∀ j, K i (c j) = 0) :
    (C * K).submatrix r c =
      (C.submatrix r (fun i : {i // P i} => i.val)) *
      (K.submatrix (fun i : {i // P i} => i.val) c) := by
  classical
  ext x y
  symm
  apply Fintype.sum_of_injective (fun i : {i // P i} => i.val) Subtype.val_injective
  · intro i hi
    have hp : ¬P i := fun hp => hi ⟨⟨i, hp⟩, rfl⟩
    simp [hK i hp y]
  · intro i
    rfl

/-- The matrix formed by adjoining all identity columns to the original matrix. -/
def augmentedMatrix {E L : Type*} [DecidableEq E] (M : Matrix E L ℤ) :
    Matrix E (E ⊕ L) ℚ :=
  fun e => Sum.elim (fun f => if e = f then 1 else 0) (fun l => (M e l : ℚ))

theorem augmentedMatrix_identity {E L : Type*} [DecidableEq E] (M : Matrix E L ℤ) :
    (augmentedMatrix M).submatrix id Sum.inl = 1 := by
  ext i j
  simp [augmentedMatrix, Matrix.one_apply]

/-- The key pointwise inequality for Lemma 11.9. A maximal-weight basis of
`[I | M]` pays for the threshold rank after subtracting the available identity
columns. Strictness on the identity-column side makes this valid even at ties. -/
theorem augmented_threshold_rank_bound {E L : Type*} [Fintype E] [Fintype L]
    [DecidableEq E] (M : Matrix E L ℤ) (w : E → ℝ) (a : L → ℝ)
    (b : E → E ⊕ L)
    (hb : ((augmentedMatrix M).submatrix id b).det ≠ 0)
    (hmax : ∀ c : E → E ⊕ L, ((augmentedMatrix M).submatrix id c).det ≠ 0 →
      ∑ i, Sum.elim (fun e => Real.log (w e)) (fun l => Real.log (a l)) (c i) ≤
      ∑ i, Sum.elim (fun e => Real.log (w e)) (fun l => Real.log (a l)) (b i))
    (t : ℝ) :
    thresholdRank M w a t + (Finset.univ.filter (fun e => t < Real.log (w e))).card ≤
      (Finset.univ.filter (fun i => t ≤
        Sum.elim (fun e => Real.log (w e)) (fun l => Real.log (a l)) (b i))).card := by
  classical
  let A := augmentedMatrix M
  let v : E ⊕ L → ℝ := Sum.elim (fun e => Real.log (w e)) (fun l => Real.log (a l))
  let C := A.submatrix id b
  let K := C⁻¹ * A
  let P (i : E) := t ≤ v (b i)
  let Low := {e // Real.log (w e) ≤ t}
  let High := {e // t < Real.log (w e)}
  let Good := {i // P i}
  let Col := {l // t ≤ Real.log (a l)}
  let X : Matrix Low Good ℚ := C.submatrix Subtype.val Subtype.val
  let Y : Matrix Good High ℚ := K.submatrix Subtype.val (fun e => Sum.inl e.val)
  let Z : Matrix Good Col ℚ := K.submatrix Subtype.val (fun l => Sum.inr l.val)
  let U : Matrix High Good ℚ := C.submatrix Subtype.val Subtype.val
  have hCK : C * K = A := C.mul_nonsing_inv_cancel_left A (isUnit_iff_ne_zero.mpr hb)
  have hzero (i : E) (hi : ¬P i) (j : E ⊕ L) (hj : t ≤ v j) : K i j = 0 := by
    by_contra hne
    exact hi (hj.trans (max_weight_basis_support A v b hb hmax i j hne))
  have hX : X * Z = (fun (e : Low) (l : Col) => (M e.val l.val : ℚ)) := by
    have hh := submatrix_mul_of_support C K P
      (fun e : Low => e.val) (fun l : Col => Sum.inr l.val)
      (fun i hi l => hzero i hi _ l.property)
    rw [hCK] at hh
    exact hh.symm
  have hY : X * Y = 0 := by
    have hh := submatrix_mul_of_support C K P
      (fun e : Low => e.val) (fun e : High => Sum.inl e.val)
      (fun i hi e => hzero i hi _ e.property.le)
    rw [hCK] at hh
    rw [← hh]
    ext e f
    have hne : e.val ≠ f.val := by
      intro he
      have := e.property
      rw [he] at this
      exact (not_lt_of_ge this) f.property
    simp [A, augmentedMatrix, hne]
  have hU : U * Y = 1 := by
    have hh := submatrix_mul_of_support C K P
      (fun e : High => e.val) (fun e : High => Sum.inl e.val)
      (fun i hi e => hzero i hi _ e.property.le)
    rw [hCK] at hh
    rw [← hh]
    ext e f
    simp [A, augmentedMatrix, Matrix.one_apply, Subtype.val_inj]
  have hy : Fintype.card High ≤ Y.rank := by
    rw [← Matrix.rank_one (R := ℚ), ← hU]
    exact Matrix.rank_mul_le_right U Y
  have hx : thresholdRank M w a t ≤ X.rank := by
    change Matrix.rank (fun (e : Low) (l : Col) => (M e.val l.val : ℚ)) ≤ X.rank
    rw [← hX]
    exact Matrix.rank_mul_le_left X Z
  have hxy := Matrix.rank_add_rank_le_card_of_mul_eq_zero hY
  have hcardH : Fintype.card High = (Finset.univ.filter (fun e => t < Real.log (w e))).card := by
    simp [High, Fintype.card_subtype]
  have hcardG : Fintype.card Good = (Finset.univ.filter P).card := by
    simp [Good, Fintype.card_subtype]
  simpa only [hcardH, hcardG] using (Nat.add_le_add hx hy).trans hxy

#print axioms augmented_threshold_rank_bound
end CriticalFK.F09
