import CriticalFK.F02PolarGeometry

/-! Quantified local bounds and admissible contour parameters extracted
from the original transfer hypotheses. -/

noncomputable section

open Complex Filter Asymptotics Metric Set
open scoped Topology

namespace CriticalFK.F02

theorem exists_local_model_bound {f : ℂ → ℂ} {R θ α β : ℝ}
    (h : f =O[atSingularity R θ] singularModel α β) :
    ∃ C > 0, ∃ δ > 0, ∀ z ∈ deltaDomain R θ, ‖1 - z‖ < δ →
      ‖f z‖ ≤ C * ‖singularModel α β z‖ := by
  obtain ⟨C, hC, hb⟩ := isBigO_iff'.mp h
  have hh : ∀ᶠ z in 𝓝 (1 : ℂ), z ∈ deltaDomain R θ →
      ‖f z‖ ≤ C * ‖singularModel α β z‖ :=
    eventually_nhdsWithin_iff.mp hb
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨C, hC, δ, hδ, fun z hz hdist => hd ?_ hz⟩
  simpa only [dist_eq_norm, norm_sub_rev] using hdist

theorem exists_hankel_parameters {R θ δ : ℝ}
    (hR : 1 < R) (hθ : 0 < θ) (hθ' : θ < Real.pi / 2) (hδ : 0 < δ) :
    ∃ ψ a : ℝ, θ < ψ ∧ ψ < Real.pi / 2 ∧ 0 < a ∧ a < δ ∧
      a < Real.exp (-1) ∧ ‖1 + polarPoint a ψ‖ < R := by
  obtain ⟨ψ, hψ, hψ'⟩ := exists_between hθ'
  have hm : 0 < min δ (min (R - 1) (Real.exp (-1))) :=
    lt_min hδ (lt_min (sub_pos.mpr hR) (Real.exp_pos _))
  obtain ⟨a, ha, ham⟩ := exists_between hm
  have haδ : a < δ := ham.trans_le (min_le_left _ _)
  have haR : a < R - 1 :=
    ham.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hae : a < Real.exp (-1) :=
    ham.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ψ, a, hψ, hψ', ha, haδ, hae, ?_⟩
  calc
    ‖1 + polarPoint a ψ‖ ≤ ‖(1 : ℂ)‖ + ‖polarPoint a ψ‖ := norm_add_le _ _
    _ = 1 + a := by rw [norm_one, norm_polarPoint ha.le]
    _ < R := by linarith

end CriticalFK.F02
