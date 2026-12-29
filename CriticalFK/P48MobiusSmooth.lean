import CriticalFK.P48MobiusCharts
import Mathlib.LinearAlgebra.Complex.Determinant

noncomputable section
open Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

theorem chartPoint_chartCoordinate (x : Sphere) :
    chartPoint (chartIndex x) (chartCoordinate (chartIndex x) x) = x := by
  induction x using OnePoint.rec with
  | infty => simp [chartIndex, chartPoint, chartCoordinate, inversion, fractional, pole, pt]
  | coe z => simp [chartIndex, chartPoint, chartCoordinate, pole, pt]

theorem ne_chartPole_chartIndex (x : Sphere) : x ≠ chartPole (chartIndex x) := by
  induction x using OnePoint.rec with
  | infty => simp [chartIndex, chartPole, pole, pt]
  | coe z => simp [chartIndex, chartPole, pole]

theorem det_complex_linear (c : ℂ) :
    (((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ) : ℂ →ₗ[ℝ] ℂ).det =
      ‖c‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Complex.mul_re, Complex.mul_im]

theorem mobiusLocal_det_pos (a b c d z : ℂ) (hd : a * d - b * c ≠ 0)
    (hz : c * z + d ≠ 0) :
    0 < (fderiv ℝ (mobiusLocal a b c d) z).toLinearMap.det := by
  rw [((mobiusLocal_deriv a b c d z hz).hasFDerivAt.restrictScalars ℝ).fderiv,
    det_complex_linear]
  exact sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero hd (pow_ne_zero _ hz)))

theorem isMobius_roundJacobian_pos (f : Sphere ≃ₜ Sphere) (hf : IsMobius f) (x : Sphere) :
    0 < roundJacobian f x := by
  obtain ⟨a, b, c, d, hd, he⟩ := hf
  have he' : (f : Sphere → Sphere) = fractional a b c d := funext he
  obtain ⟨A, B, C, D, hdet, hr, hD⟩ :=
    mobius_charts a b c d hd (chartIndex x) (chartIndex (f x))
  rw [← he'] at hr hD
  have hz : C * chartCoordinate (chartIndex x) x + D ≠ 0 := by
    change chartCoordinate (chartIndex x) x ∈ {z | C * z + D ≠ 0}
    rw [← hD]
    change f (chartPoint (chartIndex x)
      (chartCoordinate (chartIndex x) x)) ≠ chartPole (chartIndex (f x))
    rw [chartPoint_chartCoordinate]
    exact ne_chartPole_chartIndex (f x)
  unfold roundJacobian
  apply mul_pos (div_pos (ground_pos _) (ground_pos _))
  rw [hr]
  exact mobiusLocal_det_pos A B C D _ hdet hz

theorem isMobius_smoothPositiveDiffeomorphism (f : Sphere ≃ₜ Sphere) (hf : IsMobius f) :
    SmoothPositiveDiffeomorphism f :=
  ⟨isMobius_smoothSphereMap f hf, isMobius_smoothSphereMap f.symm (isMobius_symm f hf),
    isMobius_roundJacobian_pos f hf⟩

theorem normalizingMap_smoothPositiveDiffeomorphism (p : Fin 3 → Sphere)
    (hp : DistinctMarks p) : SmoothPositiveDiffeomorphism (normalizingMap p) :=
  isMobius_smoothPositiveDiffeomorphism _ (normalizingMap_spec hp).1

end CriticalFK.P48
