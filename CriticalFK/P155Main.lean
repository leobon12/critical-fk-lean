import CriticalFK.P155Clause1
import CriticalFK.P155Nodes

/-! P155, end: `S07.P5_7b`, from P5.3, P5.7 and L5.6a. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace CriticalFK.P155

/-- The weights multiply along a composition: they belong to the total map. -/
theorem clause3 (F G : ℂ → ℂ) (hF : DifferentiableOn ℂ F IGBlueprint.D) (hG : DifferentiableOn ℂ G IGBlueprint.D) (hGD : G '' IGBlueprint.D ⊆ IGBlueprint.D)
    (z : ℂ) (hz : z ∈ IGBlueprint.D) (a : ℝ) : Real.rpow ‖deriv (F ∘ G) z‖ a = Real.rpow ‖deriv F (G z)‖ a * Real.rpow ‖deriv G z‖ a := by
  have ho : IsOpen IGBlueprint.D := Metric.isOpen_ball
  rw [deriv_comp z (hF.differentiableAt (ho.mem_nhds (hGD (mem_image_of_mem G hz)))) (hG.differentiableAt (ho.mem_nhds hz)), norm_mul]
  exact Real.mul_rpow (norm_nonneg _) (norm_nonneg _)

/-- **P5.7b, p. 65.** -/
theorem P5_7b_of (h1 : CriticalFK.S07.P5_3) (h2 : CriticalFK.S07.P5_7_repaired) (h3 : CriticalFK.S44.CritMap_exists) : CriticalFK.S07.P5_7b :=
  ⟨fun _ hz => clause1 h1 h2 h3 hz, fun s c hs => clause2 h2 s c hs, fun F G hF hG hGD z hz => clause3 F G hF hG hGD z hz _⟩

end CriticalFK.P155

#print axioms CriticalFK.P155.P5_7b_of
