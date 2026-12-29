import CriticalFK.P10PointRemoval
import IGBlueprint.Lib.N4_1Pull

noncomputable section
open MeasureTheory Set Topology Filter IGBlueprint
open scoped Classical
namespace CriticalFK.P10
open ST2 Lib.N2_3R

theorem scalar_pair_of_restrict_eq (q : ℝ) (H K : HMinusOne) (V : Window)
    (he : restrictField V (localField q H) = restrictField V (localField q K))
    (φ : PlaneTest) (hφ : tsupport φ ⊆ points V) : scalarPlane H φ = scalarPlane K φ := by
  let ψ : Test V := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have hψ : incl V ⊤ ψ = φ := by ext z; exact incl_apply le_top ψ z
  have hh := congrArg (fun T : Fld V => T ψ) he
  rw [restrictField_apply le_top, restrictField_apply le_top,
    asTest_eq le_top, hψ, localField_apply, localField_apply] at hh
  exact add_right_cancel hh

theorem scalar_eq_on_mobiusWindow (q : ℝ) (H K : HMinusOne) (a b c d : ℂ)
    (hdet : a * d - b * c ≠ 0)
    (he : restrictField (mobiusWindow c d) (localField q H) =
      restrictField (mobiusWindow c d) (localField q K)) : H = K := by
  by_cases hc : c = 0
  · have hd : d ≠ 0 := by intro hd; simp [hc, hd] at hdet
    apply scalarPlane_injective
    ext φ
    apply scalar_pair_of_restrict_eq q H K (mobiusWindow c d) he φ
    intro z _
    change c * z + d ≠ 0
    simpa only [hc, zero_mul, zero_add] using hd
  · apply scalar_eq_off_point H K (-(d / c))
    intro φ hφ
    apply scalar_pair_of_restrict_eq q H K (mobiusWindow c d) he φ
    intro z hz
    change c * z + d ≠ 0
    intro h0
    have hzp : z = -(d / c) := by
      apply (mul_left_cancel₀ hc)
      field_simp
      linear_combination h0
    exact hφ (hzp ▸ hz)

end CriticalFK.P10
