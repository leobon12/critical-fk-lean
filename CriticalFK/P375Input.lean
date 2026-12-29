import CriticalFK.S18StatementsAccounting

/-! Retaining half of a fixed positive event and integrating the occupation bound. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace CriticalFK.P375

/-- No independence or measurability of the events is needed for this mass bound. -/
theorem eventually_half_mass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω) (H : ℕ → Set Ω)
    (hE : 0 < μ E) (hH : Tendsto (fun N => μ (H N)ᶜ) atTop (𝓝 0)) :
    ∀ᶠ N in atTop, μ E / 2 ≤ μ (E ∩ H N) := by
  filter_upwards [hH.eventually (gt_mem_nhds (ENNReal.half_pos hE.ne'))] with N hN
  calc
    μ E / 2 = μ E - μ E / 2 := (ENNReal.sub_half (measure_ne_top μ E)).symm
    _ ≤ μ E - μ (H N)ᶜ := tsub_le_tsub_left hN.le _
    _ ≤ μ (E ∩ H N) := by
      simpa only [sdiff_compl] using
        (le_measure_sdiff (μ := μ) (s₁ := E) (s₂ := (H N)ᶜ))

theorem E9_10_accounting_of : S18.E9_10_accounting := by
  intro Ω _ v H β K₀ hμ _hE _hmeas _hβ hK _hA hp hH hocc
  let := hμ
  have hmass := eventually_half_mass v.inputLaw v.event H hp hH
  filter_upwards [hmass, hocc] with N hmass hocc
  have hk0 : ENNReal.ofReal K₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hK).ne'
  have hpoint : ∀ᵐ ω ∂v.inputLaw.restrict (v.event ∩ H N),
      ENNReal.ofReal (β * N * v.A / (2 * K₀)) ≤ v.inputWeight N ω := by
    filter_upwards [hocc] with ω hω
    rw [show β * N * v.A / (2 * K₀) = (β * N * v.A / 2) / K₀ by ring,
      ENNReal.ofReal_div_of_pos hK]
    exact (ENNReal.div_le_iff' hk0 ENNReal.ofReal_ne_top).2 hω
  calc
    ENNReal.ofReal (β / (4 * K₀) * v.A * N) * v.inputLaw v.event =
        ENNReal.ofReal (β * N * v.A / (2 * K₀)) * (v.inputLaw v.event / 2) := by
      rw [show β / (4 * K₀) * v.A * N = (β * N * v.A / (2 * K₀)) / 2 by ring,
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num only [ENNReal.ofReal_ofNat]
      simp only [div_eq_mul_inv]
      ac_rfl
    _ ≤ ENNReal.ofReal (β * N * v.A / (2 * K₀)) *
        v.inputLaw (v.event ∩ H N) := mul_le_mul_right hmass _
    _ = ∫⁻ _ω in v.event ∩ H N,
        ENNReal.ofReal (β * N * v.A / (2 * K₀)) ∂v.inputLaw :=
      (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ ω in v.event ∩ H N, v.inputWeight N ω ∂v.inputLaw :=
      lintegral_mono_ae hpoint
    _ ≤ ∫⁻ ω, v.inputWeight N ω ∂v.inputLaw :=
      lintegral_mono' Measure.restrict_le_self le_rfl

end CriticalFK.P375
