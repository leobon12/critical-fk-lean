import CriticalFK.F09BasisMinor

noncomputable section
open scoped BigOperators
namespace CriticalFK.F09

variable {E L : Type*} [Fintype E] [Fintype L] [DecidableEq E]

theorem basis_weight_eq (b : E → E ⊕ L) (hb : Function.Injective b)
    (u : E → ℝ) (v : L → ℝ) :
    (∑ i, Sum.elim u v (b i)) - ∑ e, u e =
      (∑ l : BasisCols b, v l.val) - ∑ e : BasisRows b, u e.val := by
  classical
  have hs : (∑ i, Sum.elim u v (b i)) =
      ∑ z : E ⊕ L, if z ∈ Set.range b then Sum.elim u v z else 0 := by
    apply Fintype.sum_of_injective b hb
    · intro z hz
      simp [hz]
    · intro i
      simp
  rw [Fintype.sum_sum_type] at hs
  have hc : (∑ l : BasisCols b, v l.val) =
      ∑ l, if Sum.inr l ∈ Set.range b then v l else 0 := by
    apply Fintype.sum_of_injective (fun l : BasisCols b => l.val) Subtype.val_injective
    · intro l hl
      have h : Sum.inr l ∉ Set.range b := fun h => hl ⟨⟨l, h⟩, rfl⟩
      simp [h]
    · intro l
      simp [l.property]
  have hr : (∑ e : BasisRows b, u e.val) =
      ∑ e, if Sum.inl e ∉ Set.range b then u e else 0 := by
    apply Fintype.sum_of_injective (fun e : BasisRows b => e.val) Subtype.val_injective
    · intro e he
      have h : ¬Sum.inl e ∉ Set.range b := fun h => he ⟨⟨e, h⟩, rfl⟩
      exact if_neg h
    · intro e
      simp [e.property]
  have hu : (∑ e, if Sum.inl e ∈ Set.range b then u e else 0) +
      (∑ e : BasisRows b, u e.val) = ∑ e, u e := by
    rw [hr, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : Sum.inl e ∈ Set.range b <;> simp [h]
  simp only [Sum.elim_inl, Sum.elim_inr] at hs
  linarith

/-- An augmented basis produces a nonzero minor of the ORIGINAL integer
matrix, with exactly its weight above the identity basis. -/
theorem basis_minor_profit (M : Matrix E L ℤ) (b : E → E ⊕ L)
    (hb : ((augmentedMatrix M).submatrix id b).det ≠ 0) (w : E → ℝ) (a : L → ℝ) :
    ∃ D : Minor M, D.profit w a =
      (∑ i, Sum.elim (fun e => Real.log (w e)) (fun l => Real.log (a l)) (b i)) -
      ∑ e, Real.log (w e) := by
  classical
  let er : Fin (Fintype.card (BasisCols b)) ≃ BasisRows b :=
    (Fintype.equivFinOfCardEq (basis_rows_card_eq_cols M b hb)).symm
  let ec : Fin (Fintype.card (BasisCols b)) ≃ BasisCols b := (Fintype.equivFin _).symm
  let r : Fin (Fintype.card (BasisCols b)) ↪ E :=
    ⟨fun i => (er i).val, Subtype.val_injective.comp er.injective⟩
  let c : Fin (Fintype.card (BasisCols b)) ↪ L :=
    ⟨fun i => (ec i).val, Subtype.val_injective.comp ec.injective⟩
  let Q : Matrix (BasisRows b) (BasisCols b) ℚ := fun e l => (M e.val l.val : ℚ)
  let N := (((augmentedMatrix M).submatrix id b)⁻¹).submatrix
    (basisSource b) (fun e : BasisRows b => e.val)
  have hQN : Q * N = 1 := (basis_minor_inverse M b hb).1
  have hdet : (Q.submatrix er ec).det ≠ 0 := by
    apply Matrix.det_ne_zero_of_right_inverse (B := N.submatrix ec er)
    rw [Matrix.submatrix_mul_equiv, hQN, Matrix.submatrix_one_equiv]
  have hInt : (M.submatrix r c).det ≠ 0 := by
    have hRat : ((M.submatrix r c).det : ℚ) ≠ 0 := by
      rw [Int.cast_det]
      exact hdet
    exact_mod_cast hRat
  let D : Minor M := ⟨Fintype.card (BasisCols b), r, c, hInt⟩
  refine ⟨D, ?_⟩
  change (∑ i, Real.log (a (ec i).val)) - (∑ i, Real.log (w (er i).val)) = _
  rw [Equiv.sum_comp ec (fun l : BasisCols b => Real.log (a l.val)),
    Equiv.sum_comp er (fun e : BasisRows b => Real.log (w e.val))]
  exact (basis_weight_eq b (augmented_basis_injective M b hb)
    (fun e => Real.log (w e)) (fun l => Real.log (a l))).symm

#print axioms basis_minor_profit
end CriticalFK.F09
