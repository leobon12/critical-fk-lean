import CriticalFK.F09Definitions
import Mathlib.Data.Finset.Max

noncomputable section
open scoped BigOperators
namespace CriticalFK.F09

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Finite optimization of full column bases. This is a convenient alternative
to the triangular elimination in the proof of Lemma 11.9. -/
theorem exists_max_weight_basis [DecidableEq I] (A : Matrix I J ℚ) (v : J → ℝ)
    (h : ∃ b : I → J, (A.submatrix id b).det ≠ 0) :
    ∃ b : I → J, (A.submatrix id b).det ≠ 0 ∧
      ∀ c : I → J, (A.submatrix id c).det ≠ 0 → ∑ i, v (c i) ≤ ∑ i, v (b i) := by
  classical
  let s := Finset.univ.filter (fun b : I → J => (A.submatrix id b).det ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨b, hb⟩ := h
    exact ⟨b, by simp [s, hb]⟩
  obtain ⟨b, hb, hmax⟩ := s.exists_max_image (fun b => ∑ i, v (b i)) hs
  exact ⟨b, (Finset.mem_filter.mp hb).2,
    fun c hc => hmax c (by simp [s, hc])⟩

/-- Maximality forces every nonzero basis coefficient to point from a column
to a selected column of at least the same weight. -/
theorem max_weight_basis_support [DecidableEq I] (A : Matrix I J ℚ) (v : J → ℝ)
    (b : I → J) (hb : (A.submatrix id b).det ≠ 0)
    (hmax : ∀ c : I → J, (A.submatrix id c).det ≠ 0 → ∑ i, v (c i) ≤ ∑ i, v (b i))
    (i : I) (j : J) (hij : ((A.submatrix id b)⁻¹ * A) i j ≠ 0) :
    v j ≤ v (b i) := by
  classical
  let C := A.submatrix id b
  let K := C⁻¹ * A
  have hCK : C * K = A := C.mul_nonsing_inv_cancel_left A (isUnit_iff_ne_zero.mpr hb)
  have hcol : (fun k => ∑ r, (K r j) • C k r) = fun k => A k j := by
    funext k
    simpa [Matrix.mul_apply, smul_eq_mul, mul_comm] using congrFun (congrFun hCK k) j
  have hd : (A.submatrix id (Function.update b i j)).det = K i j * C.det := by
    have heq : A.submatrix id (Function.update b i j) = C.updateCol i (fun k => A k j) := by
      ext k r
      by_cases hr : r = i <;> simp [C, Function.update, hr]
    rw [heq, ← hcol, Matrix.det_updateCol_sum, smul_eq_mul]
  have hne : (A.submatrix id (Function.update b i j)).det ≠ 0 := by
    rw [hd]
    exact mul_ne_zero hij hb
  have hm := hmax (Function.update b i j) hne
  have heq : (fun k => v (Function.update b i j k)) = Function.update (fun k => v (b k)) i (v j) := by
    funext k
    by_cases hk : k = i <;> simp [Function.update, hk]
  rw [heq, Finset.sum_update_of_mem (Finset.mem_univ i)] at hm
  rw [Finset.sdiff_singleton_eq_erase] at hm
  have hs := Finset.add_sum_erase Finset.univ (fun k => v (b k)) (Finset.mem_univ i)
  linarith

/-- Every threshold prefix of the whole column family has rank at most the
number of selected basis vectors above that threshold. -/
theorem max_weight_basis_threshold_rank [DecidableEq I] (A : Matrix I J ℚ) (v : J → ℝ)
    (b : I → J) (hb : (A.submatrix id b).det ≠ 0)
    (hmax : ∀ c : I → J, (A.submatrix id c).det ≠ 0 → ∑ i, v (c i) ≤ ∑ i, v (b i))
    (t : ℝ) :
    (A.submatrix id (fun j : {j // t ≤ v j} => j.val)).rank ≤
      (Finset.univ.filter (fun i => t ≤ v (b i))).card := by
  classical
  let C := A.submatrix id b
  let K := C⁻¹ * A
  let Kt := K.submatrix id (fun j : {j // t ≤ v j} => j.val)
  have hCK : C * K = A := C.mul_nonsing_inv_cancel_left A (isUnit_iff_ne_zero.mpr hb)
  have heq : A.submatrix id (fun j : {j // t ≤ v j} => j.val) = C * Kt := by
    ext i j
    exact (congrFun (congrFun hCK i) j.val).symm
  rw [heq]
  apply (Matrix.rank_mul_le_right C Kt).trans
  apply Matrix.rank_le_card_of_support_subset
  intro i hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  by_contra hn
  apply hi
  funext j
  change K i j.val = 0
  by_contra hne
  exact hn (j.property.trans (max_weight_basis_support A v b hb hmax i j.val hne))

#print axioms exists_max_weight_basis
#print axioms max_weight_basis_threshold_rank
end CriticalFK.F09
