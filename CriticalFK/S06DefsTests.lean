import CriticalFK.S06DefsImages
import CriticalFK.S06DefsCertificates

/-! Small executable/elaborated specification checks. The stochastic claims
remain propositions; these tests check normalizations, domains, totalization,
and the finite-path/visit conventions without assuming those claims. -/
noncomputable section
open MeasureTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.S06
namespace Tests

example : gamma0 ∈ Ioo (0 : ℝ) 2 := ⟨gamma0_spec.1, gamma0_spec.2.1⟩
example : 0 < xi0 := gamma0_spec.2.2.1
example : xi0 * Q0 < 1 := gamma0_spec.2.2.2
example : deficit 1 = 0 := by simp [deficit]
example : chargeWeight 2 = xi0 * (Q0 - 2) := by norm_num [chargeWeight, LQGMetric.Q]
example : scale 0 = Real.exp (-4) := by norm_num [scale]
example (n : ℕ) : mesh n 0 = 0 := by simp [mesh]
example (n : ℕ) (x : ℝ) : (boxCenter n x).im = 4 * scale n := by simp [boxCenter]
example (n : ℕ) (x : ℝ) : boxCenter n x ∈ terminal n x := by
  simp only [terminal, Metric.mem_closedBall, dist_self]
  positivity [Real.exp_pos (-((n : ℝ) + 4))]
example : hub 0 = Complex.I := by simp [hub]
example : Complex.I ∈ coarseBox := by norm_num [coarseBox]
example (n : ℕ) (x : ℝ) : chargedMass 0 n x = 0 := by simp [chargedMass]
example (γ : ℝ) (D : ℂ → ℂ → ℝ≥0∞) (m : Measure ℝ) (n : ℕ) (x : ℝ) :
    nodeRatio γ 0 D m n x = nodeCost D n x := by simp [nodeRatio, alpha]
example (γ : ℝ) (h : PlaneField) (n : ℕ) (x : ℝ) :
    residual γ 1 h n x = modelRatio γ 1 h n x := by simp [residual, deficit]
example (a d R : ℝ) (w : TwoSided) (k : ℤ) :
    radialFactor a d 0 R w k = ENNReal.ofReal
      (Real.exp (-d * CriticalFK.S04.radialDeficit a w k)) := by simp [radialFactor]

lemma length_const (D : ℂ → ℂ → ℝ≥0∞) (z : ℂ) (h : D z z = 0) (a b : ℝ) :
    length D (fun _ => z) a b = 0 := by simp [length, h]
lemma weighted_const (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞)
    (z : ℂ) (h : D z z = 0) : weightedLength D w (fun _ => z) = 0 := by
  simp [weightedLength, length_const D z h]
example (U : Set ℂ) (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞)
    (z : ℂ) (hz : z ∈ U) (hD : D z z = 0) : weightedDistance U D w z z = 0 := by
  apply le_antisymm _ bot_le
  let p : InteriorPath U := ⟨ContinuousMap.const ℝ z, fun _ _ => hz⟩
  exact (iInf_le_of_le p (iInf_le_of_le rfl (iInf_le_of_le rfl le_rfl))).trans
    (le_of_eq (weighted_const D w z hD))
example (D : ℂ → ℂ → ℝ≥0∞) (z : ℂ) : windingCost D z 0 = ⊤ := by
  apply le_antisymm le_top
  apply le_iInf
  intro p
  have hp := p.2 0 (by simp)
  exact False.elim ((not_lt_of_ge (dist_nonneg : 0 ≤ dist (p.1 0) z)) (by simpa using hp.2))
example {Ω : Type} (G : ℕ → Ω → ℝ) (w : ℝ) (n : ℕ) (ω : Ω) :
    walkValue G w (n + 1) ω = walkValue G w n ω + G n ω := by
  simp [walkValue, Finset.sum_range_succ, add_assoc]
example (h : PlaneField) (x y J : ℝ)
    (hn : ∀ n : ℕ, X h (n + 1) x + y ∉ Icc 0 J) : visitCount h x y J = 0 := by
  simp [visitCount, hn]
example (D : ℂ → ℂ → ℝ≥0∞) (U : Set ℂ) (H : InteriorMetric U D)
    (x : ℂ) (hx : x ∈ U) : D x x = 0 := H.1 x hx
example (γ : ℝ) (h : CriticalFK.S04.StripField) (A : Set ℂ) (T : ℝ≥0∞)
    (H : ImageBound γ h A T) (F : ℂ → ℂ) (hF : Conf F dWin dWin)
    (hFc : ContinuousOn F (Metric.closedBall 0 1)) :
    NetworkBound (points dWin) (unitProxy γ h)
      (fun z => ENNReal.ofReal (‖deriv F z‖ ^ chargeWeight γ)) F (F '' A) T := H F hF hFc
end Tests
end CriticalFK.S06
