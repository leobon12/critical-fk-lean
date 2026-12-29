import CriticalFK.P75SpectralPositivity
import Mathlib.Topology.Order.LiminfLimsup

noncomputable section
open Real Filter Set
open scoped Topology
namespace CriticalFK.P75
open F10

def perimeterEnvelope (p : ℕ) : ℝ := log (p+2)/(p+1:ℝ)^2

lemma perimeterEnvelope_pos (p : ℕ) : 0 < perimeterEnvelope p := by
  unfold perimeterEnvelope
  exact div_pos (log_pos (by have := Nat.cast_nonneg (α := ℝ) p; linarith))
    (by positivity)

lemma log_shift_ratio :
    Tendsto (fun n : ℕ => log (n+2)/log n) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd := (tendsto_log_comp_add_sub_log 2).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := (hd.div_atTop hlog).add_const 1
  norm_num only [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hpos : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  dsimp only [Function.comp_def]
  field_simp [(log_pos hpos).ne']
  ring

theorem criticalMoment_envelope_ratio :
    Tendsto (fun p => criticalMoment p / perimeterEnvelope p)
      atTop (𝓝 (8/π^2)) := by
  have hshift : Tendsto (fun n : ℕ => ((n:ℝ)+1)/n) atTop (𝓝 1) := by
    simpa only [inv_one, inv_div] using
      (tendsto_natCast_div_add_atTop (1:ℝ)).inv₀ one_ne_zero
  have hlog : Tendsto (fun n : ℕ => log n/log (n+2)) atTop (𝓝 1) := by
    simpa only [inv_one, inv_div] using log_shift_ratio.inv₀ one_ne_zero
  have hh := (criticalMoment_asymptotic.mul (hshift.pow 2)).mul hlog
  norm_num only [one_pow, mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hpos : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  dsimp [perimeterEnvelope]
  field_simp [(log_pos hpos).ne', show (n:ℝ) ≠ 0 by linarith]
  <;> ring

/-- Positivity and convergence also control the finitely many small perimeters. -/
theorem criticalMoment_uniform_bounds :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ p : ℕ,
      C₁*log (p+2)/(p+1:ℝ)^2 ≤ criticalMoment p ∧
        criticalMoment p ≤ C₂*log (p+2)/(p+1:ℝ)^2 := by
  let q : ℕ → ℝ := fun p => criticalMoment p / perimeterEnvelope p
  have hq (p : ℕ) : 0 < q p := div_pos (criticalMoment_pos p) (perimeterEnvelope_pos p)
  obtain ⟨C, hC⟩ := criticalMoment_envelope_ratio.bddAbove_range
  obtain ⟨D, hD⟩ := (criticalMoment_envelope_ratio.inv₀ (by positivity)).bddAbove_range
  let C₂ := max 1 C
  let D' := max 1 D
  have hDpos : 0 < D' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨1/D', C₂, by positivity, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro p
  have hu : q p ≤ C₂ := (hC (mem_range_self p)).trans (le_max_right _ _)
  have hl : (q p)⁻¹ ≤ D' := (hD (mem_range_self p)).trans (le_max_right _ _)
  have hl' : 1/D' ≤ q p := (div_le_iff₀ hDpos).mpr (by
    have hv := (inv_le_iff_one_le_mul₀ (hq p)).mp hl
    nlinarith only [hv])
  constructor
  · have hh := (le_div_iff₀ (perimeterEnvelope_pos p)).mp hl'
    simpa only [perimeterEnvelope, mul_div_assoc] using hh
  · have hh := (div_le_iff₀ (perimeterEnvelope_pos p)).mp hu
    simpa only [perimeterEnvelope, mul_div_assoc] using hh

theorem criticalMoment_normalized_asymptotic :
    Tendsto (fun p : ℕ => π^2*(p:ℝ)^2*criticalMoment p/(8*log p))
      atTop (𝓝 1) := by
  have hh := criticalMoment_asymptotic.const_mul (π^2/8)
  have hc : (π^2/8)*(8/π^2) = (1:ℝ) := by field_simp
  rw [hc] at hh
  convert! hh using 1
  funext p
  ring

theorem criticalMoment_le_two (p : ℕ) : criticalMoment p ≤ 2 := by
  have h := ENNReal.le_tsum (f := fun n => ENNReal.ofReal (criticalMoment n)) p
  rw [criticalMoment_ennreal_sum] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp
    (by simpa using h)

end CriticalFK.P75
