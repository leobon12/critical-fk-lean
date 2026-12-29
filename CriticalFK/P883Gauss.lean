import CriticalFK.P310Main
import CriticalFK.P309Fiber
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.FreeModule.PID

/-! P883: the Gaussian sum on a coset of an integer lattice, seen from any of its points, is the
affine Gaussian sum of S13 with that point as offset. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P883

variable {d : ℕ}

/-- The real span map of an integral basis of the lattice. -/
def latticeMap (Λ : Submodule ℤ (Fin d → ℤ)) :
    (Fin (Module.finrank ℤ Λ) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  Fintype.linearCombination ℝ fun i l => (((Module.finBasis ℤ Λ i : Λ) : Fin d → ℤ) l : ℝ)

theorem latticeMap_injective (Λ : Submodule ℤ (Fin d → ℤ)) : Function.Injective (latticeMap Λ) := by
  refine linearIndependent_iff_injective_fintypeLinearCombination.1 ?_
  have h : LinearIndependent ℤ fun i => ((Module.finBasis ℤ Λ i : Λ) : Fin d → ℤ) :=
    (Module.finBasis ℤ Λ).linearIndependent.map' Λ.subtype Λ.ker_subtype
  exact (linearIndependent_algebraMap_comp_iff (R := ℤ) (S := ℝ)).2 h

theorem latticeMap_int (Λ : Submodule ℤ (Fin d → ℤ)) (k : Fin (Module.finrank ℤ Λ) → ℤ) (P : ℝ)
    (l : Fin d) : latticeMap Λ (fun i => (k i : ℝ) / P) l =
      ((((Module.finBasis ℤ Λ).equivFun.symm k : Λ) : Fin d → ℤ) l : ℝ) / P := by
  rw [latticeMap, Fintype.linearCombination_apply, Module.Basis.equivFun_symm_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_sum, Submodule.coe_smul]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The affine sum written with extended sums; measurable in the offset. -/
def affineSum (Λ : Submodule ℤ (Fin d → ℤ)) (P : ℝ) (a : Fin d → ℝ) : ℝ :=
  P⁻¹ ^ Module.finrank ℤ Λ * (∑' k : Fin (Module.finrank ℤ Λ) → ℤ,
    ENNReal.ofReal (S13.gaussian 0 1 (a + latticeMap Λ fun i => (k i : ℝ) / P))).toReal

theorem affineSum_eq (Λ : Submodule ℤ (Fin d → ℤ)) (P : ℝ) (a : Fin d → ℝ) :
    affineSum Λ P a = S13.affineGaussianSum (latticeMap Λ) P a 0 1 := by
  rw [affineSum, S13.affineGaussianSum, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal (P310.gaussian_pos _ _ _).le]

theorem affineSum_measurable (Λ : Submodule ℤ (Fin d → ℤ)) (P : ℝ) : Measurable (affineSum Λ P) := by
  refine ((Measurable.tsum fun k => ?_).ennreal_toReal).const_mul _
  refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
  unfold S13.gaussian; fun_prop

theorem weight_eq {P : ℝ} (o : Fin d → ℤ) :
    S13.gaussianWeight P 1 0 o = ENNReal.ofReal (S13.gaussian 0 1 fun i => (o i : ℝ) / P) := rfl

/-- **Total weight of a coset, read from one of its points.** -/
theorem coset_total (Λ : Submodule ℤ (Fin d → ℤ)) {P : ℝ} (hP : 0 < P) (F : Set (Fin d → ℤ))
    (o : Fin d → ℤ) (hF : ∀ o', o' ∈ F ↔ o' - o ∈ Λ) :
    (S13.atomicLaw (S13.fiberMass F P 1 0) univ).toReal =
      P ^ Module.finrank ℤ Λ * affineSum Λ P fun i => (o i : ℝ) / P := by
  have hP1 := hP.ne'
  rw [affineSum, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hP1, one_pow, one_mul, P309.atomicLaw_univ]
  congr 1
  let e : (Fin (Module.finrank ℤ Λ) → ℤ) → Fin d → ℤ := fun k =>
    o + (((Module.finBasis ℤ Λ).equivFun.symm k : Λ) : Fin d → ℤ)
  have he : Function.Injective e := fun k k' h =>
    (Module.finBasis ℤ Λ).equivFun.symm.injective (Subtype.ext (add_left_cancel h))
  have hs : Function.support (S13.fiberMass F P 1 0) ⊆ range e := by
    intro o' ho'
    have h1 : o' ∈ F := by
      by_contra h
      exact ho' (S13.fiberMass_outside F P 1 0 o' h)
    refine ⟨(Module.finBasis ℤ Λ).equivFun ⟨o' - o, (hF o').1 h1⟩, ?_⟩
    simp only [e, LinearEquiv.symm_apply_apply]
    abel
  rw [← he.tsum_eq hs]
  refine tsum_congr fun k => ?_
  have h1 : e k ∈ F := (hF _).2 (by simp only [e, add_sub_cancel_left]; exact Subtype.property _)
  rw [S13.fiberMass, ite_eq_left h1, weight_eq]
  congr 2
  funext l
  rw [Pi.add_apply, latticeMap_int]
  simp only [e, Pi.add_apply]
  push_cast
  ring

end CriticalFK.P883
