import SubcriticalLimit.A17Topology

/-! The modulus in the statement tends to zero at small positive scales. -/
set_option autoImplicit false
open Filter Topology
namespace CriticalFK.P01

theorem tendsto_log_modulus {θ : ℝ} (hθ : 0 < θ) (C : ℝ) :
    Tendsto (fun r : ℝ =>
      ENNReal.ofReal (C * (max 1 (Real.log (1 / r))) ^ (-θ)))
      (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun r : ℝ => Real.log (1 / r)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  refine (SubcriticalLimit.A17.tendsto_modulus hθ C).congr' ?_
  filter_upwards [hlog.eventually (eventually_ge_atTop 1)] with r hr
  rw [max_eq_right hr]

end CriticalFK.P01
#print axioms CriticalFK.P01.tendsto_log_modulus
