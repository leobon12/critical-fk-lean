import CriticalFK.P563Plan

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P1303

/-- The discarded mass is the difference of the total masses. -/
theorem lintegral_discarded {E : Type} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (f : E → ℝ≥0∞) (hf : Measurable f) (hf1 : ∀ e, f e ≤ 1) :
    (∫⁻ e, 1 - f e ∂μ) = μ univ - (μ.withDensity f) univ := by
  have hle : (∫⁻ e, f e ∂μ) ≤ μ univ := by
    simpa using lintegral_mono (μ := μ) (g := fun _ => (1 : ℝ≥0∞)) hf1
  rw [lintegral_sub hf (ne_top_of_le_ne_top (measure_ne_top μ univ) hle) (ae_of_all _ hf1)]
  simp [withDensity_apply]

/-- Bounded tests see at most the difference of the masses of two ordered measures. -/
theorem abs_integral_sub_le {E : Type} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ κ : Measure E) [IsFiniteMeasure κ] (h : μ ≤ κ)
    (g : BoundedContinuousFunction E ℝ) :
    |(∫ x, g x ∂κ) - ∫ x, g x ∂μ| ≤ ‖g‖ * (κ.real univ - μ.real univ) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le κ h
  have hs : κ = (κ - μ) + μ := (Measure.sub_add_cancel_of_le h).symm
  have hi : (∫ x, g x ∂κ) = (∫ x, g x ∂(κ - μ)) + ∫ x, g x ∂μ := by
    conv_lhs => rw [hs]
    exact integral_add_measure (g.integrable _) (g.integrable _)
  have hm : κ.real univ = (κ - μ).real univ + μ.real univ := by
    conv_lhs => rw [hs]
    exact measureReal_add_apply
  rw [hi, hm, add_sub_cancel_right, add_sub_cancel_right, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ g.norm_coe_le_norm)

theorem mass_tendsto {E : Type} [TopologicalSpace E] [MeasurableSpace E]
    {μ : ℕ → Measure E} {ν : Measure E} (h : S03.WeakLimit μ ν) :
    Tendsto (fun j => (μ j).real univ) atTop (𝓝 (ν.real univ)) := by
  simpa using h.2.2 (BoundedContinuousFunction.const E 1)

theorem Gap7_of : P563.Gap7 := by
  intro E _ _ _ _ A A₀ R _ ρ f hρ hf hf1 hA hν ht
  have := hA.1
  have := hA.2.1
  have := fun m => (hν m).2.1
  have hcut (m j : ℕ) : (A j).withDensity (f m j) ≤ A j :=
    (withDensity_mono (ae_of_all _ (hf1 m j))).trans_eq withDensity_one
  -- every truncated limit has at most the mass of `A₀`
  have hmass (m : ℕ) : (R.withDensity (fun e => min (ρ e) ((m : ℝ≥0∞) + 1))) univ ≤ A₀ univ := by
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
    exact le_of_tendsto_of_tendsto' (mass_tendsto (hν m)) (mass_tendsto hA)
      fun j => ENNReal.toReal_mono (measure_ne_top _ _) (hcut m j univ)
  have hB : (R.withDensity ρ) univ ≤ A₀ univ := by
    rw [withDensity_apply _ MeasurableSet.univ]
    conv_lhs => enter [2, x]; rw [← P563.iSup_truncation (ρ x)]
    rw [lintegral_iSup (fun _ => hρ.min measurable_const)]
    · refine iSup_le fun m => ?_
      rw [← withDensity_apply _ MeasurableSet.univ]
      exact hmass m
    · intro m n hmn x
      exact min_le_min le_rfl (add_le_add (by exact_mod_cast hmn) le_rfl)
  have : IsFiniteMeasure (R.withDensity ρ) := ⟨hB.trans_lt (measure_lt_top _ _)⟩
  -- the uniform discarded mass passes to the limit in `j`
  have key (ε : ℝ) (hε : 0 < ε) : ∃ m : ℕ, ∀ g : BoundedContinuousFunction E ℝ,
      |(∫ x, g x ∂A₀) - ∫ x, g x ∂(R.withDensity (fun e => min (ρ e) ((m : ℝ≥0∞) + 1)))| ≤
        ‖g‖ * ε ∧
      A₀.real univ - (R.withDensity (fun e => min (ρ e) ((m : ℝ≥0∞) + 1))).real univ ≤ ε := by
    obtain ⟨m, hm⟩ := ht ε hε
    have hr : ∀ᶠ j in atTop, (A j).real univ - ((A j).withDensity (f m j)).real univ ≤ ε := by
      filter_upwards [hm] with j hj
      rw [lintegral_discarded (A j) _ (hf m j) (hf1 m j)] at hj
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hj
      rwa [ENNReal.toReal_sub_of_le (hcut m j univ) (measure_ne_top _ _),
        ENNReal.toReal_ofReal hε.le] at this
    refine ⟨m, fun g => ⟨?_, le_of_tendsto ((mass_tendsto hA).sub (mass_tendsto (hν m))) hr⟩⟩
    refine le_of_tendsto ((hA.2.2 g).sub ((hν m).2.2 g)).abs ?_
    filter_upwards [hr] with j hj
    exact (abs_integral_sub_le _ _ (hcut m j) g).trans
      (mul_le_mul_of_nonneg_left hj (norm_nonneg g))
  have heq : A₀ = R.withDensity ρ := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    have hb (ε : ℝ) (hε : 0 < ε) :
        |(∫ x, g x ∂A₀) - ∫ x, g x ∂(R.withDensity ρ)| ≤ (2 * ‖g‖) * ε := by
      obtain ⟨m, hm⟩ := key ε hε
      obtain ⟨h1, h2⟩ := hm g
      have h3 := abs_integral_sub_le (R.withDensity (fun e => min (ρ e) ((m : ℝ≥0∞) + 1)))
        (R.withDensity ρ) (withDensity_mono (ae_of_all _ fun x => min_le_left _ _)) g
      have h4 : (R.withDensity ρ).real univ ≤ A₀.real univ :=
        ENNReal.toReal_mono (measure_ne_top _ _) hB
      have h5 := h3.trans (mul_le_mul_of_nonneg_left
        ((sub_le_sub_right h4 _).trans h2) (norm_nonneg g))
      rw [abs_sub_comm] at h5
      linarith [abs_sub_le (∫ x, g x ∂A₀)
        (∫ x, g x ∂(R.withDensity (fun e => min (ρ e) ((m : ℝ≥0∞) + 1))))
        (∫ x, g x ∂(R.withDensity ρ))]
    have hz : |(∫ x, g x ∂A₀) - ∫ x, g x ∂(R.withDensity ρ)| ≤ 0 := by
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      have hp : 0 < 2 * ‖g‖ + 1 := by positivity
      refine (hb (δ / (2 * ‖g‖ + 1)) (by positivity)).trans ?_
      rw [zero_add, mul_div_assoc', div_le_iff₀ hp]
      nlinarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)
  refine ⟨heq, fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := key ε hε
  refine ⟨m, ?_⟩
  have h2 := (hm 0).2
  rw [lintegral_discarded A₀ (fun e => min 1 (((m : ℝ≥0∞) + 1) / ρ e))
    (measurable_const.min (measurable_const.div hρ)) (fun _ => min_le_left _ _)]
  have hc : A₀.withDensity (fun e => min 1 (((m : ℝ≥0∞) + 1) / ρ e)) =
      R.withDensity (fun e => min (ρ e) ((m : ℝ≥0∞) + 1)) := by
    rw [heq]
    exact P563.withDensity_cutoff R ρ hρ m
  rw [hc, ← ENNReal.ofReal_toReal (measure_ne_top A₀ univ),
    ← ENNReal.ofReal_toReal (measure_ne_top (R.withDensity _) univ),
    ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal h2

end CriticalFK.P1303
