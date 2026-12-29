import CriticalFK.P130Moments
import CriticalFK.P130Join
import CriticalFK.P123Occupation
import CriticalFK.S06StatementsEstimates

/-! P130: the moments of the explicit access constant (`S06.U4_10_moments`) and P4.10 from both parts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P130
open CriticalFK.S04 CriticalFK.S06

theorem pow_one_add {x : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : x ^ a ≤ 1 + x ^ b := by
  rcases le_total x 1 with h | h
  · exact (ENNReal.rpow_le_one h ha).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le h hab).trans le_add_self

theorem tilt_bound {P : ℝ≥0∞} {e r : ℝ} (he : 0 ≤ e) (her : e ≤ r) : P ^ e * P ^ (-r) ≤ 1 + P ^ (-r) := by
  rcases le_total P 1 with h | h
  · exact (mul_le_of_le_one_left zero_le (ENNReal.rpow_le_one h he)).trans le_add_self
  · refine le_trans ?_ le_self_add
    rw [ENNReal.rpow_neg]
    exact (mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le h her) le_rfl).trans (ENNReal.mul_inv_le_one _)

theorem mul_le_sq (x y : ℝ≥0∞) : x * y ≤ x ^ (2 : ℝ) + y ^ (2 : ℝ) := by
  have h2 : ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x * x := fun x => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
  rw [h2, h2]
  rcases le_total x y with h | h
  · exact (mul_le_mul' h le_rfl).trans le_add_self
  · exact (mul_le_mul' le_rfl h).trans le_self_add

theorem split_bound {P S : ℝ≥0∞} {r q M p : ℝ} (hr : 0 ≤ r) (hq : 2 * r ≤ q) (hM : 0 < M) (hp : 2 * M ≤ p) :
    (1 + P ^ (-r)) * S ^ M ≤ 3 + P ^ (-q) + 2 * S ^ p := by
  have h1 : S ^ M ≤ 1 + S ^ p := pow_one_add hM.le (by linarith)
  have h2 : (P ^ (-r)) ^ (2 : ℝ) ≤ 1 + P ^ (-q) := by
    rw [← ENNReal.rpow_mul, show -r * 2 = -(2 * r) by ring, ENNReal.rpow_neg, ENNReal.rpow_neg, ← ENNReal.inv_rpow,
      ← ENNReal.inv_rpow]
    exact pow_one_add (by linarith) hq
  have h3 : (S ^ M) ^ (2 : ℝ) ≤ 1 + S ^ p := by
    rw [← ENNReal.rpow_mul]; exact pow_one_add (by linarith) (by linarith)
  calc (1 + P ^ (-r)) * S ^ M = S ^ M + P ^ (-r) * S ^ M := by ring
    _ ≤ (1 + S ^ p) + ((1 + P ^ (-q)) + (1 + S ^ p)) := add_le_add h1 ((mul_le_sq _ _).trans (add_le_add h2 h3))
    _ = _ := by ring

theorem exponent_nonneg {γ : ℝ} (h0 : 0 < γ) (h2 : γ ≤ 2) : 0 ≤ exponent γ :=
  div_nonneg (mul_nonneg two_pos.le (drift_nonneg h0 h2)) h0.le

/-- The law of the shape is the power tilt for every parameter, two included. -/
theorem shapeLaw_eq (γ : ℝ) : shapeLaw γ = stripNoiseLaw.withDensity
    (fun ω => shapePerimeter γ ω ^ exponent γ / CriticalFK.S06.moment stripNoiseLaw (shapePerimeter γ) (exponent γ)) := by
  by_cases h : γ = 2
  · subst h
    have e : exponent 2 = 0 := by norm_num [exponent, drift, Q, QuantumZipper.Qc]
    have e1 : (fun ω : StripNoise => shapePerimeter 2 ω ^ exponent 2 /
        CriticalFK.S06.moment stripNoiseLaw (shapePerimeter 2) (exponent 2)) = 1 := by
      funext ω; simp [e, CriticalFK.S06.moment]
    rw [e1, withDensity_one, shapeLaw, ite_eq_left rfl]
  · have e : shapePerimeter γ = initialPerimeter γ := by
      funext ω; rw [shapePerimeter, stripLengthInitial, ite_eq_right h]; rfl
    rw [e, shapeLaw, ite_eq_right h]; rfl

/-- The occupation sum of the access constant. -/
def occ (γ θ : ℝ) (ω : StripNoise) : ℝ≥0∞ :=
  ∑' k : ℤ, lateralCoefficient γ θ ω.2 k * radialFactor (drift γ) (deficit θ) 10 4 ω.1 k

theorem occ_aem {γ θ : ℝ} (h : ∀ k, AEMeasurable (fun h => lateralCoefficient γ θ h k) (gaussField hWin latH)) :
    AEMeasurable (occ γ θ) stripNoiseLaw := by
  refine AEMeasurable.tsum fun k => ?_
  exact ((h k).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
    ((aem_factor (drift γ) (deficit θ) 10 four_pos k).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)

/-- All parameters: the moment of the occupation sum. -/
theorem occ_moment {θ p Cq : ℝ} (hθ : 0 < deficit θ) (hp : 1 ≤ p) (hCq : 0 < Cq) : ∃ B : ℝ, ∀ γ, gamma0 < γ → γ ≤ 2 →
    (∀ k : ℤ, AEMeasurable (fun h => lateralCoefficient γ θ h k) (gaussField hWin latH) ∧
      CriticalFK.S06.moment (gaussField hWin latH) (fun h => lateralCoefficient γ θ h k) p ≤ ENNReal.ofReal Cq) →
    ∫⁻ ω, occ γ θ ω ^ p ∂stripNoiseLaw ≤ ENNReal.ofReal Cq * ENNReal.ofReal B := by
  have hg := gamma0_spec.1
  have hp0 : 0 < p := by linarith
  obtain ⟨B, -, hB⟩ := P123.U4_10_occupation_weighted_of (deficit θ) hθ 10 (by norm_num) 4 (by norm_num) (2 / gamma0)
    (by positivity) p hp
  refine ⟨B, fun γ h1 h2 hk => ?_⟩
  have h0 : 0 < γ := hg.trans h1
  set c : ℝ≥0∞ := ENNReal.ofReal Cq with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 hCq).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  set t : ℝ≥0∞ := c ^ (1 / p) with ht
  have ht0 : t ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc0) hct).ne'
  have htt : t ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hct
  have htp : t ^ p = c := by rw [ht, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have h3 := hB (gaussField hWin latH) (fun k h => t⁻¹ * lateralCoefficient γ θ h k) (fun k => (hk k).1.const_mul _)
    (fun k => by
      unfold CriticalFK.S06.moment
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.inv_ne_top.2 ht0)), ENNReal.inv_rpow, htp]
      exact (mul_le_mul' le_rfl (hk k).2).trans (ENNReal.inv_mul_le_one _))
    (drift γ) ⟨drift_nonneg h0 h2, by
      have e : drift γ = 2 / γ - γ / 2 := by simp only [drift, Q, QuantumZipper.Qc]; ring
      have : 2 / γ ≤ 2 / gamma0 := by gcongr
      rw [e]; linarith⟩
  have e1 : ∫⁻ ω, occ γ θ ω ^ p ∂stripNoiseLaw =
      ∫⁻ ω : HField × TwoSided, occ γ θ ω.swap ^ p ∂((gaussField hWin latH).prod twoSided) :=
    (lintegral_prod_swap (fun ω : StripNoise => occ γ θ ω ^ p)).symm
  have e2 : ∀ ω : HField × TwoSided, occ γ θ ω.swap ^ p = c * (∑' k : ℤ, (t⁻¹ * lateralCoefficient γ θ ω.1 k) *
      radialFactor (drift γ) (deficit θ) 10 4 ω.2 k) ^ p := by
    intro ω
    rw [← htp, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.tsum_mul_left]
    congr 1
    refine tsum_congr fun k => ?_
    show lateralCoefficient γ θ ω.1 k * radialFactor (drift γ) (deficit θ) 10 4 ω.2 k = _
    rw [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel ht0 htt, one_mul]
  rw [e1]
  simp only [e2]
  rw [lintegral_const_mul' _ _ hct]
  exact mul_le_mul' le_rfl h3

end CriticalFK.P130
