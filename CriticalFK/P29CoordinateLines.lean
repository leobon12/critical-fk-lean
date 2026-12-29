import CriticalFK.P29VerticalAC
import CriticalFK.P29Fubini
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

def coordinate (i : Fin 2) (z : ℂ) : ℝ := ![z.re, z.im] i
def transverse (i : Fin 2) (z : ℂ) : ℝ := ![z.im, z.re] i
def coordinateLine (i : Fin 2) (y x : ℝ) : ℂ := ![Complex.mk x y, Complex.mk y x] i
def coordinateVector (i : Fin 2) : ℂ := ![1, Complex.I] i

theorem coordinateLine_zero (y : ℝ) :
    coordinateLine 0 y = fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I := by
  funext x
  apply Complex.ext <;> simp [coordinateLine]

theorem coordinateLine_one (y : ℝ) :
    coordinateLine 1 y = fun x : ℝ => (y : ℂ) + (x : ℂ) * Complex.I := by
  funext x
  apply Complex.ext <;> simp [coordinateLine]

theorem coordinateLine_hasDerivAt (i : Fin 2) (y x : ℝ) :
    HasDerivAt (coordinateLine i y) (coordinateVector i) x := by
  fin_cases i
  · change HasDerivAt (coordinateLine 0 y) (1 : ℂ) x
    rw [coordinateLine_zero]
    simpa [coordinateVector] using
      (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
  · change HasDerivAt (coordinateLine 1 y) Complex.I x
    rw [coordinateLine_one]
    simpa [coordinateVector] using
      ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I).const_add (y : ℂ)

theorem coordinateLine_contDiff (i : Fin 2) (y : ℝ) :
    ContDiff ℝ (1 : ℕ∞) (coordinateLine i y) := by
  fin_cases i
  · change ContDiff ℝ (1 : ℕ∞) (coordinateLine 0 y)
    rw [coordinateLine_zero]
    exact Complex.ofRealCLM.contDiff.add contDiff_const
  · change ContDiff ℝ (1 : ℕ∞) (coordinateLine 1 y)
    rw [coordinateLine_one]
    exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)

theorem coordinate_dist_le (i : Fin 2) (z w : ℂ) :
    dist (coordinate i z) (coordinate i w) ≤ dist z w := by
  fin_cases i
  · exact realPart_dist_le z w
  · exact imagPart_dist_le z w

theorem transverse_dist_le (i : Fin 2) (z w : ℂ) :
    dist (transverse i z) (transverse i w) ≤ dist z w := by
  fin_cases i
  · exact imagPart_dist_le z w
  · exact realPart_dist_le z w

@[simp] theorem coordinate_coordinateLine (i : Fin 2) (y x : ℝ) :
    coordinate i (coordinateLine i y x) = x := by fin_cases i <;> rfl

@[simp] theorem transverse_coordinateLine (i : Fin 2) (y x : ℝ) :
    transverse i (coordinateLine i y x) = y := by fin_cases i <;> rfl

theorem coordinateLine_dist_le (i : Fin 2) (y x : ℝ) (z : ℂ) :
    dist (coordinateLine i y x) z ≤ dist x (coordinate i z) + dist y (transverse i z) := by
  have hh := Complex.norm_le_abs_re_add_abs_im (coordinateLine i y x - z)
  fin_cases i <;>
    simpa [coordinateLine, coordinate, transverse, dist_eq_norm, Real.norm_eq_abs,
      add_comm] using hh

theorem ae_absolutelyContinuous_coordinate
    (f : OpenPartialHomeomorph ℂ ℂ) {Q : Set ℂ}
    (hQ : IsCompact Q) (hsource : Q ⊆ f.source)
    {K : ℝ≥0} (hmetric : ∀ z ∈ f.source, S16.quarterEccentricity f z ≤ (K : ℝ≥0∞))
    {d : ℝ} (hd : 0 < d) (hbuffer : ∀ z ∈ Q, closedBall z d ⊆ f.source)
    (i : Fin 2) :
    ∀ᵐ y ∂(volume : Measure ℝ), ∀ a b : ℝ,
      (∀ t ∈ uIcc a b, closedBall (coordinateLine i y t) d ⊆ Q) →
      AbsolutelyContinuousOnInterval (fun t : ℝ => f (coordinateLine i y t)) a b := by
  fin_cases i
  · exact ae_absolutelyContinuous_horizontal f hQ hsource hmetric hd hbuffer
  · exact ae_absolutelyContinuous_vertical f hQ hsource hmetric hd hbuffer

theorem integral_complex_coordinate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (F : ℂ → E) (hF : Integrable F) :
    (∫ z, F z) = ∫ y : ℝ, ∫ x : ℝ, F (coordinateLine i y x) := by
  fin_cases i
  · exact integral_complex_horizontal F hF
  · let m := Complex.volume_preserving_equiv_real_prod.symm
    calc
      _ = ∫ p : ℝ × ℝ, F (Complex.mk p.1 p.2) := (m.integral_comp' F).symm
      _ = _ := integral_prod _ (m.integrable_comp_of_integrable hF)

theorem ae_complex_coordinate (i : Fin 2) {P : ℂ → Prop}
    (h : ∀ᵐ z ∂(volume : Measure ℂ), P z) :
    ∀ᵐ y ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure ℝ), P (coordinateLine i y x) := by
  fin_cases i
  · exact ae_complex_horizontal h
  · exact Measure.ae_ae_of_ae_prod
      (Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.ae h)

theorem ae_integrable_complex_coordinate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) {F : ℂ → E} (hF : Integrable F) :
    ∀ᵐ y ∂(volume : Measure ℝ), Integrable (fun x : ℝ => F (coordinateLine i y x)) := by
  fin_cases i
  · exact ae_integrable_complex_horizontal hF
  · exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable
      hF).prod_right_ae

theorem integrable_integral_complex_coordinate (i : Fin 2) {F : ℂ → ℝ} (hF : Integrable F) :
    Integrable (fun y : ℝ => ∫ x : ℝ, F (coordinateLine i y x)) := by
  fin_cases i
  · exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable
      hF).integral_prod_right
  · exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable
      hF).integral_prod_left

end CriticalFK.P29
