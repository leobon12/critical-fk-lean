import CriticalFK.P1426Kernel

/-! The limit measure of one nuisance sweep: duration density times stretched bridge. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1426
open I01

theorem cut_left {m : ℕ} {t : ℝ} (h : t ≤ 1 / ((m : ℝ) + 1)) : P1298.timeCut m t = 0 := by
  have : t * ((m : ℝ) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 h
  rw [P1298.timeCut, max_eq_left ((min_le_right _ _).trans (by linarith)), zero_mul]

theorem cut_right {m : ℕ} {t : ℝ} (h : 2 * ((m : ℝ) + 1) ≤ t) : P1298.timeCut m t = 0 := by
  have : 2 ≤ t / ((m : ℝ) + 1) := (le_div_iff₀ (by positivity)).2 h
  rw [P1298.timeCut, max_eq_left (a := (0:ℝ)) (b := min 1 (2 - t / ((m : ℝ) + 1)))
    ((min_le_right _ _).trans (by linarith)), mul_zero]

theorem cut_pos {m : ℕ} {t : ℝ} (h1 : 1 / ((m : ℝ) + 1) < t) (h2 : t < 2 * ((m : ℝ) + 1)) :
    0 < P1298.timeCut m t := by
  have e1 : 1 < t * ((m : ℝ) + 1) := (div_lt_iff₀ (by positivity)).1 h1
  have e2 : t / ((m : ℝ) + 1) < 2 := (div_lt_iff₀ (by positivity)).2 h2
  exact mul_pos (lt_max_of_lt_right (lt_min one_pos (by linarith)))
    (lt_max_of_lt_right (lt_min one_pos (by linarith)))

/-- Bound of the endpoint density on the support of the cutoff. -/
def densBound (m : ℕ) : ℝ := (1 / (Real.pi * (1 / ((m : ℝ) + 1)) / 2)) ^ 2

theorem densBound_nonneg (m : ℕ) : 0 ≤ densBound m := sq_nonneg _

theorem dens_bound (m : ℕ) {t : ℝ} (h : 1 / ((m : ℝ) + 1) ≤ t) (z : ℝ × ℝ) :
    S12.cauchyPairDensity t z ≤ densBound m := by
  have h0 : 0 < 1 / ((m : ℝ) + 1) := by positivity
  have ht : 0 < t := h0.trans_le h
  have := Real.pi_pos
  refine (P442.dens_le ht z).trans ?_
  rw [densBound, sq]
  gcongr

theorem dens_tendsto {ι : Type*} {l : Filter ι} {t : ι → ℝ} {z : ι → ℝ × ℝ} {T : ℝ} {Z : ℝ × ℝ}
    (hT : 0 < T) (ht : Tendsto t l (𝓝 T)) (hz : Tendsto z l (𝓝 Z)) :
    Tendsto (fun i => S12.cauchyPairDensity (t i) (z i)) l (𝓝 (S12.cauchyPairDensity T Z)) := by
  have hs : Tendsto (fun i => Real.pi * t i / 2) l (𝓝 (Real.pi * T / 2)) :=
    (ht.const_mul _).div_const _
  have hp : 0 < Real.pi * T / 2 := by have := Real.pi_pos; positivity
  have h : ∀ (x : ι → ℝ) (X : ℝ), Tendsto x l (𝓝 X) →
      Tendsto (fun i => F05.cauchyDensity (Real.pi * t i / 2) (x i)) l
        (𝓝 (F05.cauchyDensity (Real.pi * T / 2) X)) := fun x X hx =>
    hs.div (((hs.pow 2).add (hx.pow 2)).const_mul _)
      (by have := Real.pi_pos; positivity)
  exact (h _ _ ((continuous_fst.tendsto Z).comp hz)).mul (h _ _ ((continuous_snd.tendsto Z).comp hz))

/-- Density of the duration. -/
def weight (m : ℕ) (ζ : ℝ × ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(t - 1) ^ 2 / 2) * P1298.timeCut m t * S12.cauchyPairDensity t ζ

theorem weight_measurable (m : ℕ) (ζ : ℝ × ℝ) : Measurable (weight m ζ) := by
  unfold weight S12.cauchyPairDensity F05.cauchyDensity
  have := (P1298.timeCut_continuous m).measurable
  fun_prop

theorem exp_le (t : ℝ) : Real.exp (-(t - 1) ^ 2 / 2) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (t - 1)])

theorem weight_nonneg (m : ℕ) (ζ : ℝ × ℝ) (t : ℝ) : 0 ≤ weight m ζ t := by
  by_cases h : t ≤ 1 / ((m : ℝ) + 1)
  · rw [weight, cut_left h]; simp
  · have h0 : 0 < t := lt_trans (by positivity) (not_le.1 h)
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (P1298.timeCut_mem m t).1)
      (P442.dens_pos h0 ζ).le

theorem weight_le (m : ℕ) (ζ : ℝ × ℝ) (t : ℝ) :
    weight m ζ t ≤ (Icc (0:ℝ) (2 * ((m : ℝ) + 1))).indicator (fun _ => densBound m) t := by
  by_cases h : t ≤ 1 / ((m : ℝ) + 1)
  · rw [weight, cut_left h, mul_zero, zero_mul]
    exact indicator_nonneg (fun _ _ => densBound_nonneg m) _
  by_cases h' : 2 * ((m : ℝ) + 1) ≤ t
  · rw [weight, cut_right h', mul_zero, zero_mul]
    exact indicator_nonneg (fun _ _ => densBound_nonneg m) _
  · rw [not_le] at h h'
    have h0 : 0 < t := lt_trans (by positivity) h
    rw [indicator_of_mem (show t ∈ Icc (0:ℝ) (2 * ((m : ℝ) + 1)) from ⟨h0.le, h'.le⟩)]
    have h1 : Real.exp (-(t - 1) ^ 2 / 2) * P1298.timeCut m t ≤ 1 :=
      mul_le_one₀ (exp_le t) (P1298.timeCut_mem m t).1 (P1298.timeCut_mem m t).2
    exact (mul_le_of_le_one_left (P442.dens_pos h0 ζ).le h1).trans (dens_bound m h.le ζ)

theorem box_integrable (A C : ℝ) : Integrable ((Icc (0:ℝ) A).indicator fun _ => C)
    (volume.restrict (Ici 0)) :=
  ((integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const (by simp [Real.volume_Icc]))).restrict

theorem weight_integrable (m : ℕ) (ζ : ℝ × ℝ) :
    Integrable (weight m ζ) (volume.restrict (Ici 0)) :=
  (box_integrable _ _).mono' (weight_measurable m ζ).aestronglyMeasurable
    (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (weight_nonneg m ζ t)]; exact weight_le m ζ t)

/-- Law of the duration, not normalized. -/
def durationLaw (m : ℕ) (ζ : ℝ × ℝ) : Measure ℝ :=
  (volume.restrict (Ici 0)).withDensity fun t => ENNReal.ofReal (weight m ζ t)

instance (m : ℕ) (ζ : ℝ × ℝ) : IsFiniteMeasure (durationLaw m ζ) :=
  isFiniteMeasure_withDensity_ofReal (weight_integrable m ζ).2

/-- The limit measure of one sweep. -/
def limitLayer (m : ℕ) (ζ : ℝ × ℝ) : Measure (ℝ × S12.SidePath) :=
  durationLaw m ζ ⊗ₘ bridgeKernel ζ

instance (m : ℕ) (ζ : ℝ × ℝ) : IsFiniteMeasure (limitLayer m ζ) := by
  unfold limitLayer; infer_instance

theorem limit_integral (m : ℕ) (ζ : ℝ × ℝ) (f : Test) :
    ∫ u, f u ∂limitLayer m ζ = ∫ t in Ici (0:ℝ), weight m ζ t * bridgeTest ζ t f := by
  rw [limitLayer, Measure.integral_compProd (f.integrable _), durationLaw,
    integral_withDensity_eq_integral_toReal_smul
      (weight_measurable m ζ).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change (ENNReal.ofReal (weight m ζ t)).toReal • bridgeTest ζ t f = _
  rw [ENNReal.toReal_ofReal (weight_nonneg m ζ t), smul_eq_mul]

theorem limit_ne_zero (m : ℕ) (ζ : ℝ × ℝ) : limitLayer m ζ univ ≠ 0 := by
  rw [limitLayer, Measure.compProd_apply_univ, durationLaw, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  intro h
  rw [lintegral_eq_zero_iff (weight_measurable m ζ).ennreal_ofReal] at h
  have hsub : Ioo (1 / ((m : ℝ) + 1)) (2 * ((m : ℝ) + 1)) ⊆ Ici 0 := fun t ht =>
    (lt_trans (by positivity) ht.1).le
  have h2 := ae_mono (Measure.restrict_mono hsub le_rfl) h
  have h2 := ae_iff.1 ((ae_restrict_iff' measurableSet_Ioo).1 h2)
  have h3 : volume (Ioo (1 / ((m : ℝ) + 1)) (2 * ((m : ℝ) + 1))) = 0 := by
    refine measure_mono_null (fun t ht => ?_) h2
    simp only [mem_ofPred_eq, not_forall]
    refine ⟨ht, ?_⟩
    have h0 : 0 < t := lt_trans (by positivity) ht.1
    exact (ENNReal.ofReal_pos.2 (mul_pos (mul_pos (Real.exp_pos _) (cut_pos ht.1 ht.2))
      (P442.dens_pos h0 ζ))).ne'
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
  have h4 : 1 / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [m.cast_nonneg (α := ℝ)])
  linarith [m.cast_nonneg (α := ℝ)]

theorem bridgeTest_le (ζ : ℝ × ℝ) (t : ℝ) (f : Test) : |bridgeTest ζ t f| ≤ ‖f‖ :=
  bound_test _ (by rw [measure_univ]) f t

theorem bridgeTest_measurable (ζ : ℝ × ℝ) (f : Test) :
    AEStronglyMeasurable (fun t => bridgeTest ζ t f) (volume.restrict (Ici 0)) := by
  rw [← restrict_Ioi_eq_restrict_Ici]
  exact (bridgeTest_continuousOn ζ f).aestronglyMeasurable measurableSet_Ioi

theorem ae_positive : ∀ᵐ t ∂(volume.restrict (Ici (0:ℝ))), 0 < t := by
  rw [← restrict_Ioi_eq_restrict_Ici]
  exact ae_restrict_mem measurableSet_Ioi

theorem limit_continuous (m : ℕ) (ζ : ℕ → ℝ × ℝ) (ζ₀ : ℝ × ℝ) (h : Tendsto ζ atTop (𝓝 ζ₀)) :
    S03.WeakLimit (fun j => limitLayer m (ζ j)) (limitLayer m ζ₀) := by
  refine ⟨fun j => inferInstance, inferInstance, fun f => ?_⟩
  simp only [limit_integral]
  refine tendsto_integral_of_dominated_convergence
    (fun t => (Icc (0:ℝ) (2 * ((m : ℝ) + 1))).indicator (fun _ => densBound m) t * ‖f‖)
    (fun j => (weight_measurable m _).aestronglyMeasurable.mul (bridgeTest_measurable _ f))
    ((box_integrable _ _).mul_const _) (fun j => ae_of_all _ fun t => ?_) ?_
  · rw [norm_mul, Real.norm_of_nonneg (weight_nonneg _ _ _)]
    exact mul_le_mul (weight_le _ _ _) (bridgeTest_le _ _ _) (norm_nonneg _)
      (indicator_nonneg (fun _ _ => densBound_nonneg m) _)
  · filter_upwards [ae_positive] with t ht
    exact ((dens_tendsto ht tendsto_const_nhds h).const_mul _).mul
      (bridgeTest_tendsto ht (fun _ => ht) tendsto_const_nhds h f)

end CriticalFK.P1426
