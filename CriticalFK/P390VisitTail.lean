import CriticalFK.P390Tilt
import CriticalFK.P390Visit

/-! P390: U10.6-visittail, without hypotheses. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P390
open S19

theorem U10_6_visittail_of : CriticalFK.S19.U10_6_visittail := by
  intro Q hQ
  obtain ⟨θ₀, c₀, h1, -, H⟩ := tilt_core hQ
  refine ⟨θ₀, 1, h1, one_pos, fun θ hθ => ?_⟩
  obtain ⟨p₀, c, C, lam, r, hc, hC, -, -, -, hB⟩ := H θ hθ
  refine ⟨min c 1, C, by positivity, hC, fun P hP k => ?_⟩
  have hθ0 : 0 < θ := hθ.1
  have hexp : Real.exp (-1 * θ * k) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have : 0 ≤ θ * k := by positivity
                              linarith)
  have hq1 : min c 1 * Real.exp (-1 * θ * k) ≤ 1 :=
    mul_le_one₀ (min_le_right _ _) (Real.exp_pos _).le hexp
  refine ⟨min c 1 * Real.exp (-1 * θ * k), by positivity, hq1, le_rfl, fun p _ _ m => ?_⟩
  have hceil : 0 < ⌈C * (k + 1 : ℝ)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hmain := visits_bound (T := upperTransition Q P) (I := InPerimeterBand P k)
    (upper_stochastic (fun p => (hQ.1 p).2) P) (upper_zero Q P) (band_zero P k)
    (a := ENNReal.ofReal (min c 1 * Real.exp (-1 * θ * k))) hceil
    (fun p hp => le_trans (ENNReal.ofReal_le_ofReal (by
      have := Real.exp_pos (-1 * θ * k)
      have := min_le_left c 1
      gcongr)) (hB P hP k p hp)) m p
  rw [max_eq_right (Nat.one_le_iff_ne_zero.2 hceil.ne'),
    ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  exact hmain

end CriticalFK.P390
