import CriticalFK.F09AugmentedRank
import CriticalFK.F09Lattice

noncomputable section
open scoped BigOperators
namespace CriticalFK.F09

variable {E L : Type*} [Fintype E] [Fintype L] [DecidableEq E] [DecidableEq L]

abbrev BasisRows (b : E → E ⊕ L) := {e // Sum.inl e ∉ Set.range b}
abbrev BasisCols (b : E → E ⊕ L) := {l // Sum.inr l ∈ Set.range b}
instance (b : E → E ⊕ L) : Fintype (BasisRows b) := Fintype.ofFinite _
instance (b : E → E ⊕ L) : Fintype (BasisCols b) := Fintype.ofFinite _

def basisSource (b : E → E ⊕ L) (l : BasisCols b) : E := Classical.choose l.property

theorem basisSource_spec (b : E → E ⊕ L) (l : BasisCols b) :
    b (basisSource b l) = Sum.inr l.val := Classical.choose_spec l.property

theorem basisSource_injective (b : E → E ⊕ L) : Function.Injective (basisSource b) := by
  intro l k h
  apply Subtype.ext
  have hh := congrArg b h
  rw [basisSource_spec b l, basisSource_spec b k] at hh
  exact Sum.inr.inj hh

theorem augmented_basis_injective (M : Matrix E L ℤ) (b : E → E ⊕ L)
    (hb : ((augmentedMatrix M).submatrix id b).det ≠ 0) : Function.Injective b := by
  intro i j hij
  apply (Matrix.linearIndependent_cols_of_det_ne_zero hb).injective
  ext e
  simp [Matrix.col, hij]

/-- Deleting the selected identity columns and their rows leaves a rectangular
original submatrix with a two-sided inverse. -/
theorem basis_minor_inverse (M : Matrix E L ℤ) (b : E → E ⊕ L)
    (hb : ((augmentedMatrix M).submatrix id b).det ≠ 0) :
    let Q : Matrix (BasisRows b) (BasisCols b) ℚ := fun e l => (M e.val l.val : ℚ)
    let N := (((augmentedMatrix M).submatrix id b)⁻¹).submatrix
      (basisSource b) (fun e : BasisRows b => e.val)
    Q * N = 1 ∧ N * Q = 1 := by
  classical
  let C := (augmentedMatrix M).submatrix id b
  let Q : Matrix (BasisRows b) (BasisCols b) ℚ := fun e l => (M e.val l.val : ℚ)
  let N := C⁻¹.submatrix (basisSource b) (fun e : BasisRows b => e.val)
  have hbi := augmented_basis_injective M b hb
  have hCC : C * C⁻¹ = 1 := C.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hb)
  have hCC' : C⁻¹ * C = 1 := C.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hb)
  have hentry (e : E) (l : BasisCols b) : C e (basisSource b l) = (M e l.val : ℚ) := by
    simp [C, augmentedMatrix, basisSource_spec]
  have hrow (e : BasisRows b) (i : E) (hi : i ∉ Set.range (basisSource b)) : C e.val i = 0 := by
    cases h : b i with
    | inl f =>
      have hne : e.val ≠ f := by
        intro he
        exact e.property ⟨i, by simpa [he] using h⟩
      simp [C, augmentedMatrix, h, hne]
    | inr l =>
      exfalso
      apply hi
      refine ⟨⟨l, ⟨i, h⟩⟩, hbi ?_⟩
      rw [basisSource_spec b ⟨l, ⟨i, h⟩⟩, h]
  have hinv (l : BasisCols b) (e : E) (he : Sum.inl e ∈ Set.range b) :
      C⁻¹ (basisSource b l) e = 0 := by
    obtain ⟨i, hi⟩ := he
    have hne : basisSource b l ≠ i := by
      intro h
      have := basisSource_spec b l
      rw [h, hi] at this
      cases this
    have h := congrFun (congrFun hCC' (basisSource b l)) i
    simpa [Matrix.mul_apply, C, augmentedMatrix, hi, Matrix.one_apply, hne] using h
  constructor
  · ext e f
    have hsum : ∑ l : BasisCols b, (M e.val l.val : ℚ) * C⁻¹ (basisSource b l) f.val =
        ∑ i, C e.val i * C⁻¹ i f.val := by
      apply Fintype.sum_of_injective (basisSource b) (basisSource_injective b)
      · intro i hi
        simp [hrow e i hi]
      · intro l
        rw [hentry]
    change (∑ l : BasisCols b, (M e.val l.val : ℚ) * C⁻¹ (basisSource b l) f.val) = _
    rw [hsum]
    have h := congrFun (congrFun hCC e.val) f.val
    simpa [Matrix.mul_apply, Matrix.one_apply, Subtype.val_inj] using h
  · ext l k
    have hsum : ∑ e : BasisRows b, C⁻¹ (basisSource b l) e.val * (M e.val k.val : ℚ) =
        ∑ e, C⁻¹ (basisSource b l) e * C e (basisSource b k) := by
      apply Fintype.sum_of_injective (fun e : BasisRows b => e.val) Subtype.val_injective
      · intro e he
        have he' : Sum.inl e ∈ Set.range b := by
          by_contra h
          exact he ⟨⟨e, h⟩, rfl⟩
        simp [hinv l e he']
      · intro e
        rw [hentry]
    change (∑ e : BasisRows b, C⁻¹ (basisSource b l) e.val * (M e.val k.val : ℚ)) = _
    rw [hsum]
    have h := congrFun (congrFun hCC' (basisSource b l)) (basisSource b k)
    simpa [Matrix.mul_apply, Matrix.one_apply, (basisSource_injective b).eq_iff] using h

theorem basis_rows_card_eq_cols (M : Matrix E L ℤ) (b : E → E ⊕ L)
    (hb : ((augmentedMatrix M).submatrix id b).det ≠ 0) :
    Fintype.card (BasisRows b) = Fintype.card (BasisCols b) := by
  classical
  obtain ⟨hQ, hN⟩ := basis_minor_inverse M b hb
  apply Nat.le_antisymm
  · rw [← Matrix.rank_one (R := ℚ), ← hQ]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  · rw [← Matrix.rank_one (R := ℚ), ← hN]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

end CriticalFK.F09
