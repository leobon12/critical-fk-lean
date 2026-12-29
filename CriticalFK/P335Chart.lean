import CriticalFK.P30Chart

/-! P335: densities for flows transported through conformal charts. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P335
open CriticalFK.S15 CriticalFK.P30

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {A : Measure X} {B : Measure Y} {S : Set X} {T : Set Y}

/-- The transported constant traffic density. -/
def chartDensity (c : ConfChart A B S T) (k : ℝ≥0∞) : Y → ℝ≥0∞ :=
  T.indicator fun y => k * (c.lam (c.h y))⁻¹

theorem measurable_chartDensity (c : ConfChart A B S T) (k : ℝ≥0∞) :
    Measurable (chartDensity c k) :=
  (measurable_const.mul (c.hlam.comp c.hh).inv).indicator c.hT

theorem chartDensity_integral (c : ConfChart A B S T) (k : ℝ≥0∞)
    {F : Y → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F y * chartDensity c k y ∂B) =
      k * ∫⁻ x in S, F (c.g x) * c.lam x ∂A := by
  have he : (fun y => F y * chartDensity c k y) =
      T.indicator (fun y => F y * (k * (c.lam (c.h y))⁻¹)) := by
    funext y; by_cases hy : y ∈ T <;> simp [chartDensity, hy]
  rw [he, lintegral_indicator c.hT,
    c.area (fun y => F y * (k * (c.lam (c.h y))⁻¹))
      (hF.mul (measurable_const.mul (c.hlam.comp c.hh).inv)),
    ← lintegral_const_mul k (f := fun x => F (c.g x) * c.lam x)
      ((hF.comp c.hg).mul c.hlam)]
  apply setLIntegral_congr_fun c.hS
  intro x hx
  dsimp only
  rw [c.hgx x hx, pow_two]
  calc F (c.g x) * (k * (c.lam x)⁻¹) * (c.lam x * c.lam x) =
      k * F (c.g x) * ((c.lam x)⁻¹ * c.lam x) * c.lam x := by ring
    _ = k * (F (c.g x) * c.lam x) := by
      rw [ENNReal.inv_mul_cancel (c.pos x hx) (c.fin x hx)]; ring

theorem energy_chartDensity (c : ConfChart A B S T) (k : ℝ≥0∞) :
    energy B (chartDensity c k) = k ^ 2 * A S := by
  have he : (fun y => (chartDensity c k y) ^ 2) =
      T.indicator (fun y => (k * (c.lam (c.h y))⁻¹) ^ 2) := by
    funext y; by_cases hy : y ∈ T <;> simp [chartDensity, hy]
  rw [energy, he, lintegral_indicator c.hT,
    c.area (fun y => (k * (c.lam (c.h y))⁻¹) ^ 2)
      ((measurable_const.mul (c.hlam.comp c.hh).inv).pow_const 2)]
  calc (∫⁻ x in S, (k * (c.lam (c.h (c.g x)))⁻¹) ^ 2 * c.lam x ^ 2 ∂A) =
      ∫⁻ _x in S, k ^ 2 ∂A := by
        apply setLIntegral_congr_fun c.hS
        intro x hx
        dsimp only
        rw [c.hgx x hx, mul_pow, mul_assoc, ← mul_pow,
          ENNReal.inv_mul_cancel (c.pos x hx) (c.fin x hx), one_pow, mul_one]
    _ = k ^ 2 * A S := by simp

end CriticalFK.P335
