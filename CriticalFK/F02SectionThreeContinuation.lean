import CriticalFK.F02Gluing
import CriticalFK.F02SectorTransfer
import CriticalFK.F02SectionThreeSeries

/-! The continuation assumptions explicitly named in Section 3 give one
indented-disc continuation of its actual power series. -/
noncomputable section
open Complex Set Metric Filter
open scoped Topology
namespace CriticalFK.F02

theorem diskSeries_indented_continuation
    (hfin : S03.diskPartition 2 S03.X ≠ ⊤)
    (h36 : S03.E3_6) (hcore : S03.U3_core) :
    ∃ (R θ : ℝ) (F : ℂ → ℂ), 1 < R ∧ 0 < θ ∧ θ < Real.pi/2 ∧
      DifferentiableOn ℂ F (deltaDomain R θ) ∧ EqOn F S03.G (ball 0 1) ∧
      Tendsto (fun z => deriv (deriv F) z*(1-z)*Complex.log (1-z)^2)
        (atSingularity R θ) (𝓝 (4*(Real.pi : ℂ)^2)) := by
  obtain ⟨H, hcont, hasym⟩ := h36
  let θ := Real.pi/4
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ' : θ < Real.pi/2 := by dsimp [θ]; linarith [Real.pi_pos]
  have hθπ : θ < Real.pi := by linarith [Real.pi_pos]
  obtain ⟨r, hr, hH⟩ := hcont.1 θ hθ hθπ
  obtain ⟨r₀, hr₀, hmatch⟩ := hcont.2
  let δ := min r r₀
  have hδ : 0 < δ := lt_min hr hr₀
  have hg : DifferentiableOn ℂ (fun z => H (1-z))
      {z | z ∈ deltaDomain 2 θ ∧ ‖1-z‖ < δ} := by
    apply hH.comp ((differentiable_const (1 : ℂ)).sub differentiable_id).differentiableOn
    intro z hz
    refine ⟨⟨sub_ne_zero.mpr hz.1.2.1.symm, hz.1.2.2⟩, ?_⟩
    change dist (1-z) 0 < r
    rw [dist_zero_right]
    exact hz.2.trans_le (min_le_left r r₀)
  have he : ∀ z : ℂ, ‖z‖ < 1 → ‖1-z‖ < δ → H (1-z) = S03.G z := by
    intro z hz hd
    exact hmatch z hz (hd.trans_le (min_le_right r r₀))
  obtain ⟨R, hR, hR2, F, hF, heF, hFH⟩ := exists_delta_continuation hθ hθ' hδ
    (differentiableOn_diskSeries hfin) hcore.2.2.2.2.2 hg he
  exact ⟨R, θ, F, hR, hθ, hθ', hF, heF,
    continued_second_derivative_limit hθ hδ hFH (hasym θ hθ hθπ)⟩

theorem coefficient_congr_unitBall {F G : ℂ → ℂ}
    (h : EqOn F G (ball 0 1)) (n : ℕ) : coefficient F n = coefficient G n := by
  have he : F =ᶠ[𝓝 0] G := Filter.mem_of_superset
    (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)) (fun z hz => h hz)
  unfold coefficient
  rw [Filter.EventuallyEq.iteratedDeriv_eq n he]

end CriticalFK.F02
