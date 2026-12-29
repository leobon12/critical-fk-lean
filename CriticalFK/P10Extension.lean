import CriticalFK.ST2Sobolev
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P10
open ST2

theorem extend_bounded {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] HOne) (B : V →ₗ[ℝ] ℝ) (C : ℝ)
    (hb : ∀ v, ‖B v‖ ≤ C * ‖A v‖) :
    ∃ H : HMinusOne, ∀ v, H (A v) = B v := by
  have hk : A.ker ≤ B.ker := by
    intro v hv
    change B v = 0
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [LinearMap.mem_ker.mp hv, norm_zero, mul_zero] using hb v
  let L : A.range →ₗ[ℝ] ℝ :=
    (A.ker.liftQ B hk).comp A.quotKerEquivRange.symm.toLinearMap
  have hL : ∀ v (hv : A v ∈ A.range), L ⟨A v, hv⟩ = B v := by
    intro v hv
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hbound : ∀ v : A.range, ‖L v‖ ≤ C * ‖v‖ := by
    intro w
    obtain ⟨v, hv⟩ := w.property
    have hw : w = A.rangeRestrict v := Subtype.ext hv.symm
    rw [hw]
    change ‖L ⟨A v, A.mem_range_self v⟩‖ ≤ C * ‖A v‖
    rw [hL]
    exact hb v
  obtain ⟨H, hH, -⟩ := exists_extension_norm_eq A.range (L.mkContinuous C hbound)
  refine ⟨H, fun v => ?_⟩
  exact (hH ⟨A v, A.mem_range_self v⟩).trans (hL v _)

end CriticalFK.P10
