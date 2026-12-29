import CriticalFK.P201Loops
import CriticalFK.P202Loops

/-! P202's one-layer estimate specialized to P201's proved family.
The existing P202 entry point takes the old, stronger U6_1a package.
Only the two-valued map clause is needed here; no signs or CLE law are used. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal
namespace CriticalFK.P204
open S10 P202

theorem closed_tv_map {V : Window} (hV : IsDirichletDomain V) (c : ℝ) :
    TwoValuedMap V c (2 * heightGap) (2 * heightGap) (tv V c) := by
  have h := heightGap_pos'
  exact P201.U6_1a_new.1.1 V hV c _ _ (by linarith) (by linarith) (by linarith)

theorem closed_pair_coupling {V : Window} (hV : IsDirichletDomain V) (c : ℝ) :
    TwoValuedCoupling V c (2 * heightGap) (2 * heightGap) (pairLaw V c) :=
  (closed_tv_map hV c).2

theorem closed_measurable_pair {V : Window} (hV : IsDirichletDomain V) (c : ℝ) :
    Measurable fun h : Fld V => (h, tv V c h) :=
  measurable_id.prodMk (closed_tv_map hV c).1

theorem first_bound : ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ {V : Window}, IsDirichletDomain V → ∀ (c : ℝ) {z : ℂ}
    {ρ R : ℝ}, 0 < ρ → ρ ≤ R → closedBall z R ⊆ points V →
      (gffLaw V fun _ => c) {h | ((tv V c h).trace ∩ ball z ρ).Nonempty} ≤ ENNReal.ofReal (C * (ρ / R) ^ β) := by
  set m : ℝ := 2 * heightGap with hm
  have hm0 : 0 < m := by have := heightGap_pos'; positivity
  set β : ℝ := 1 / (128 * m ^ 2) with hβ
  have hβ0 : 0 < β := by positivity
  set K : ℝ := 2 * Real.exp (upC / (2 * m ^ 2)) with hK
  have hK1 : 1 ≤ K := by
    have : 1 ≤ Real.exp (upC / (2 * m ^ 2)) := Real.one_le_exp (div_nonneg upC_nonneg (by positivity))
    linarith
  refine ⟨K * 8 ^ β, β, by positivity, hβ0, fun {V} hV c z ρ R hρ hR hB => ?_⟩
  have hR0 : 0 < R := hρ.trans_le hR
  have hprob := prob_gff hV c
  have e : K * 8 ^ β * (ρ / R) ^ β = K * (8 * ρ / R) ^ β := by
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity), mul_div_assoc]
  rw [e]
  by_cases h8 : 8 * ρ < R
  · have hP := closed_pair_coupling hV c
    have hprob2 := hP.1
    have h2 := coupling_hit_le (admissible_of_dirichlet hV) hm0 (abs_of_pos hm0).le (abs_of_pos hm0).le hP
      (z := z) (r := 2 * ρ) (R := R) (by positivity) (by linarith) hB (ne_univ_of_dirichlet hV)
    have hmeas : MeasurableSet {x : Fld V × Layer | (x.2.trace ∩ ball z ρ).Nonempty} :=
      measurable_snd (measurable_layer_hit isOpen_ball)
    rw [show 2 * ρ / 2 = ρ by ring] at h2
    have h3 : (gffLaw V fun _ => c) {h | ((tv V c h).trace ∩ ball z ρ).Nonempty} =
        pairLaw V c {x : Fld V × Layer | (x.2.trace ∩ ball z ρ).Nonempty} := by
      rw [pairLaw, Measure.map_apply (closed_measurable_pair hV c) hmeas]; rfl
    rw [h3, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (h2.trans (le_of_eq ?_))
    rw [hK, Real.rpow_def_of_pos (by positivity), show 4 * (2 * ρ) = 8 * ρ by ring,
      show 8 * ρ / R = (R / (8 * ρ))⁻¹ by rw [inv_div], Real.log_inv, hβ]
    congr 2
    ring
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le hK1 (Real.one_le_rpow ?_ hβ0.le))
    rw [le_div_iff₀ hR0]; linarith

end CriticalFK.P204
