import CriticalFK.P283Slab
import CriticalFK.P98Bounds

/-! P283: the total area of the disk of weight 2 has all moments of order below 1/2, uniformly near 2. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P283
open CriticalFK.S04 (drift stripNoiseLaw StripNoise StripField stripShape)
open CriticalFK.P98
open MoT.S04C1 (wt bd)

theorem area_moment {q : ℝ} (hq : 0 < q) (hq2 : q < 1 / 2) : ∃ γ₀ : ℝ, S04.Subcritical γ₀ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ γ ∈ Ioo γ₀ 2, ∫⁻ ω, S04.shapeArea γ ω ^ q ∂stripNoiseLaw ≤ C := by
  obtain ⟨γ₀, hγ₀, C, hC, h1⟩ := slab_moment_q hq hq2
  have h0 := (sub_mem hγ₀).1
  have hmem : ∀ γ ∈ Ioo γ₀ 2, γ ∈ Ioo (0 : ℝ) 2 := fun γ h => ⟨h0.trans h.1, h.2⟩
  have hfree : ∀ γ ∈ Ioo γ₀ 2, ∫⁻ Y, S01.normalizedChaos γ Y (bd ℂ (-4) ∩ flat 1) ^ q ∂freeLaw ≤ C := fun γ hγ =>
    (free_int_le (hmem γ hγ) (measurableSet_slab _ _) (quad_slab 1) (ENNReal.monotone_rpow_of_nonneg hq.le)
      (measurable_id.pow_const q)).trans (h1 γ hγ)
  obtain ⟨M, hM⟩ := exists_tame
  set E := ENNReal.ofReal (Real.exp (16 + 2 * M)) ^ q with hE
  have hEt : E < ⊤ := ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top
  have hMi : (S03F3.radLaw 2 (tame M))⁻¹ < ⊤ := ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hM)
  set C' := (S03F3.radLaw 2 (tame M))⁻¹ * (E * C) with hC'
  have hCt : C' < ⊤ := ENNReal.mul_lt_top hMi (ENNReal.mul_lt_top hEt hC)
  have hlat : ∀ γ ∈ Ioo γ₀ 2, ∀ x, ∫⁻ Y, latA γ Y (bd ℂ x) ^ q ∂latLaw ≤ C' := fun γ hγ x => by
    have h3 := div_tame hM (lat_area_free (hmem γ hγ) hq M x 1)
    rw [flat_one, inter_univ, inter_univ] at h3
    have h4 := hfree γ hγ
    rw [flat_one, inter_univ] at h4
    exact h3.trans (by rw [hC']; gcongr)
  obtain ⟨g, hg, hT⟩ := band_tail hq (by linarith : q ≤ 1) h0 (2 / γ₀)
  refine ⟨γ₀, hγ₀, 2 * C' * ∑' n, g (n + 0), ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hCt)
    (lt_top_iff_ne_top.2 hg), fun γ hγ => ?_⟩
  refine le_trans (le_of_eq (lintegral_congr_ae ((area_wt (hmem γ hγ)).mono fun ω hω => ?_)))
    (hT ℂ HField latLaw (latA γ) C' (ae_of_all _ (latA_zero γ)) (fun x => (measurable_latA γ (meas_bd ℂ x)).aemeasurable)
      (hlat γ hγ) (drift γ) (drift_range h0 hγ) γ hγ.1.le 0 univ (fun n hn => absurd hn (Nat.not_lt_zero n)))
  show _ ^ q = _ ^ q
  rw [← hω univ MeasurableSet.univ]
  rfl

end CriticalFK.P283
