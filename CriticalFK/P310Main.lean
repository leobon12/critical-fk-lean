import CriticalFK.P310

/-! P310, assembly: `S13.U7_4_gaussian` and `S13.U7_4_gaussian_ratio`, no hypotheses. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace CriticalFK.P310
open CriticalFK.S13

variable {r d : ℕ}

theorem normalizeOr_prob {A : Type*} [MeasurableSpace A] (c : A) (μ : Measure A) :
    IsProbabilityMeasure (normalizeOr c μ) := by
  unfold normalizeOr
  split_ifs with h
  · infer_instance
  · push Not at h
    exact ⟨by simp [ENNReal.inv_mul_cancel h.1 h.2]⟩

/-- Integral against a normalized measure of positive finite mass. -/
theorem integral_normalizeOr {A : Type*} [MeasurableSpace A] (c : A) (μ : Measure A)
    {z : ℝ} (hz : 0 < z) (hμ : μ univ = ENNReal.ofReal z) (f : A → ℝ) :
    ∫ x, f x ∂normalizeOr c μ = (∫ x, f x ∂μ) / z := by
  have h : ¬ (μ univ = 0 ∨ μ univ = ∞) := by
    rw [hμ]; simp [hz]
  rw [normalizeOr, ite_eq_right h, integral_smul_measure, hμ, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hz.le, smul_eq_mul, div_eq_inv_mul]

theorem atomicLaw_singleton (w : (Fin r → ℤ) → ℝ≥0∞) (k : Fin r → ℤ) :
    atomicLaw w {k} = w k := by
  rw [atomicLaw, Measure.sum_apply _ (measurableSet_singleton k), tsum_eq_single k]
  · simp
  · intro b hb; simp [hb]

theorem atomicLaw_univ (w : (Fin r → ℤ) → ℝ≥0∞) : atomicLaw w univ = ∑' k, w k := by
  rw [atomicLaw, Measure.sum_apply _ MeasurableSet.univ]; simp

theorem integral_atomicLaw {g : (Fin r → ℤ) → ℝ} (hg : ∀ k, 0 ≤ g k) (hs : Summable g)
    {f : (Fin r → ℤ) → ℝ} {C : ℝ} (hf : ∀ k, |f k| ≤ C) :
    ∫ k, f k ∂atomicLaw (fun k => ENNReal.ofReal (g k)) = ∑' k, f k * g k := by
  have : IsFiniteMeasure (atomicLaw (fun k => ENNReal.ofReal (g k))) := by
    refine ⟨?_⟩
    rw [atomicLaw_univ, ← ENNReal.ofReal_tsum_of_nonneg hg hs]
    exact ENNReal.ofReal_lt_top
  have hi : Integrable f (atomicLaw (fun k => ENNReal.ofReal (g k))) :=
    Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable C (ae_of_all _ hf)
  rw [integral_countable hi]
  refine tsum_congr fun k => ?_
  rw [Measure.real, atomicLaw_singleton, ENNReal.toReal_ofReal (hg k), smul_eq_mul, mul_comm]

/-- Tests of the scaled lattice law are quotients of lattice sums. -/
theorem integral_scaled (L : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) {P : ℝ} (hP : 0 < P)
    (a m : Fin d → ℝ) (σ : ℝ)
    (hs : Summable fun k : Fin r → ℤ => gaussian m σ (a + L (fun i => (k i : ℝ) / P)))
    (f : BoundedContinuousFunction (Fin d → ℝ) ℝ) :
    ∫ x, f x ∂scaledAffineGaussian L P a m σ =
      (P⁻¹ ^ r * ∑' k : Fin r → ℤ, f (a + L (fun i => (k i : ℝ) / P)) *
        gaussian m σ (a + L (fun i => (k i : ℝ) / P))) / affineGaussianSum L P a m σ := by
  have hpos : 0 < ∑' k : Fin r → ℤ, gaussian m σ (a + L (fun i => (k i : ℝ) / P)) :=
    hs.tsum_pos (fun k => (gaussian_pos _ _ _).le) 0 (gaussian_pos _ _ _)
  have h0 : (P⁻¹ ^ r) ≠ 0 := (pow_pos (inv_pos.2 hP) r).ne'
  unfold scaledAffineGaussian affineGaussianSum
  rw [integral_map (Measurable.of_discrete).aemeasurable
      f.continuous.measurable.aestronglyMeasurable,
    integral_normalizeOr _ _ hpos (by
      rw [atomicLaw_univ, ENNReal.ofReal_tsum_of_nonneg (fun k => (gaussian_pos _ _ _).le) hs]),
    integral_atomicLaw (fun k => (gaussian_pos _ _ _).le) hs (C := ‖f‖)
      (fun k => f.norm_coe_le_norm _),
    mul_div_mul_left _ _ h0]

theorem integral_limit (L : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hL : Function.Injective L)
    (a m : Fin d → ℝ) {σ : ℝ} (hσ : 0 < σ) (f : BoundedContinuousFunction (Fin d → ℝ) ℝ) :
    ∫ x, f x ∂affineGaussianLimit L a m σ =
      (∫ t, f (a + L t) * gaussian m σ (a + L t)) / gaussianNormalizer L a m σ := by
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hgc : Continuous fun t => gaussian m σ (a + L t) := by unfold gaussian; fun_prop
  have hm : Measurable fun t => ENNReal.ofReal (gaussian m σ (a + L t)) :=
    hgc.measurable.ennreal_ofReal
  have hpt : Measurable fun t => a + L t := (continuous_const.add hLc).measurable
  unfold affineGaussianLimit
  rw [integral_map hpt.aemeasurable
      f.continuous.measurable.aestronglyMeasurable,
    integral_normalizeOr _ _ (normalizer_pos L hL a m hσ) (by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, gaussianNormalizer,
        ofReal_integral_eq_lintegral_ofReal (gaussian_integrable L hL a m hσ)
          (ae_of_all _ fun t => (gaussian_pos _ _ _).le)]),
    integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [ENNReal.toReal_ofReal (gaussian_pos m σ (a + L t)).le, smul_eq_mul, mul_comm]

theorem scaled_prob (L : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (P : ℝ) (a m : Fin d → ℝ) (σ : ℝ) :
    IsProbabilityMeasure (scaledAffineGaussian L P a m σ) := by
  have := normalizeOr_prob (0 : Fin r → ℤ) (atomicLaw (fun k : Fin r → ℤ =>
    ENNReal.ofReal (gaussian m σ (a + L (fun i => (k i : ℝ) / P)))))
  exact ⟨by rw [scaledAffineGaussian, Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

theorem limit_prob (L : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (a m : Fin d → ℝ) (σ : ℝ) :
    IsProbabilityMeasure (affineGaussianLimit L a m σ) := by
  have := normalizeOr_prob (0 : Fin r → ℝ) (volume.withDensity
    (fun t => ENNReal.ofReal (gaussian m σ (a + L t))))
  have hpt : Measurable fun t => a + L t :=
    (continuous_const.add L.continuous_of_finiteDimensional).measurable
  exact ⟨by rw [affineGaussianLimit, Measure.map_apply hpt MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

theorem weak (L : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hL : Function.Injective L)
    {P : ℕ → ℝ} (hP : Tendsto P atTop atTop)
    {a m : ℕ → Fin d → ℝ} {σ : ℕ → ℝ} {a₀ m₀ : Fin d → ℝ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (ha : Tendsto a atTop (𝓝 a₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (hσ : Tendsto σ atTop (𝓝 σ₀)) :
    S03.WeakLimit (fun j => scaledAffineGaussian L (P j) (a j) (m j) (σ j))
      (affineGaussianLimit L a₀ m₀ σ₀) := by
  refine ⟨fun j => ?_, ?_, fun f => ?_⟩
  · have := scaled_prob L (P j) (a j) (m j) (σ j); infer_instance
  · have := limit_prob L a₀ m₀ σ₀; infer_instance
  rw [integral_limit L hL a₀ m₀ hσ₀ f]
  have hs := (sum_tendsto L hL hP hσ₀ ha hm hσ (h := fun _ => 1) continuous_const
    (C := 1) (by simp)).1
  refine Tendsto.congr' ?_ ((sum_tendsto L hL hP hσ₀ ha hm hσ f.continuous
    (C := ‖f‖) (fun x => f.norm_coe_le_norm x)).2.div
    (affineSum_tendsto L hL hP hσ₀ ha hm hσ) (normalizer_pos L hL a₀ m₀ hσ₀).ne')
  filter_upwards [hs, hP.eventually_gt_atTop 0] with j h1 h2
  exact (integral_scaled L h2 _ _ _ (by simpa using h1) f).symm

theorem uniform (L : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hL : Function.Injective L)
    {K : Set ((Fin d → ℝ) × (Fin d → ℝ) × ℝ)} (hK : IsCompact K)
    (hpos : ∀ θ ∈ K, 0 < θ.2.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ P₀ : ℝ, ∀ P : ℝ, P₀ < P → ∀ θ ∈ K,
      |affineGaussianSum L P θ.1 θ.2.1 θ.2.2 - gaussianNormalizer L θ.1 θ.2.1 θ.2.2| < ε := by
  by_contra hcon
  push Not at hcon
  choose P hP θ hθ hbad using fun n : ℕ => hcon n
  obtain ⟨θ₀, h₀, φ, hφ, hlim⟩ := hK.tendsto_subseq hθ
  have hPt : Tendsto (fun n => P (φ n)) atTop atTop :=
    (tendsto_atTop_mono (fun n => (hP n).le) tendsto_natCast_atTop_atTop).comp
      hφ.tendsto_atTop
  have h1 : Tendsto (fun n => (θ (φ n)).1) atTop (𝓝 θ₀.1) := hlim.fst_nhds
  have h2 : Tendsto (fun n => (θ (φ n)).2.1) atTop (𝓝 θ₀.2.1) := hlim.snd_nhds.fst_nhds
  have h3 : Tendsto (fun n => (θ (φ n)).2.2) atTop (𝓝 θ₀.2.2) := hlim.snd_nhds.snd_nhds
  have h := ((affineSum_tendsto L hL hPt (hpos _ h₀) h1 h2 h3).sub
    (normalizer_tendsto L hL (hpos _ h₀) h1 h2 h3)).abs
  rw [sub_self, abs_zero] at h
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact absurd hn (not_lt.2 (hbad (φ n)))

theorem lower (L : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hL : Function.Injective L)
    {K : Set ((Fin d → ℝ) × (Fin d → ℝ) × ℝ)} (hK : IsCompact K)
    (hpos : ∀ θ ∈ K, 0 < θ.2.2) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ ∈ K, c ≤ gaussianNormalizer L θ.1 θ.2.1 θ.2.2 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  have hc : ContinuousOn (fun θ : (Fin d → ℝ) × (Fin d → ℝ) × ℝ =>
      gaussianNormalizer L θ.1 θ.2.1 θ.2.2) K := by
    intro θ₀ h₀
    refine tendsto_of_seq_tendsto fun u hu => ?_
    have hu' : Tendsto u atTop (𝓝 θ₀) := hu.mono_right nhdsWithin_le_nhds
    exact normalizer_tendsto L hL (hpos _ h₀) hu'.fst_nhds hu'.snd_nhds.fst_nhds
      hu'.snd_nhds.snd_nhds
  obtain ⟨θ₀, h₀, hmin⟩ := hK.exists_isMinOn hne hc
  exact ⟨_, normalizer_pos L hL θ₀.1 θ₀.2.1 (hpos _ h₀), fun θ hθ => hmin hθ⟩

/-- U7.4-gaussian, p.121, without hypotheses. -/
theorem U7_4_gaussian_of : CriticalFK.S13.U7_4_gaussian := by
  intro r d L hL
  exact ⟨fun K hK hpos => ⟨fun ε hε => uniform L hL hK hpos hε, lower L hL hK hpos⟩,
    fun P a m σ a₀ m₀ σ₀ hP _ _ hσ₀ ha hm hσ => weak L hL hP hσ₀ ha hm hσ⟩

/-- U7.4-gaussian-ratio, p.121, without hypotheses. -/
theorem U7_4_gaussian_ratio_of : CriticalFK.S13.U7_4_gaussian_ratio := by
  intro r d L hL P a a₀ m₁ m₂ σ₁ σ₂ x x₀ hP _ ha hx h1 h2
  have key : ∀ (m : Fin d → ℝ) (σ : ℝ), 0 < σ →
      Tendsto (fun j => gaussian m σ (x j) / affineGaussianSum L (P j) (a j) m σ) atTop
        (𝓝 (gaussian m σ x₀ / gaussianNormalizer L a₀ m σ)) := fun m σ hσ =>
    (gaussian_tendsto hσ tendsto_const_nhds tendsto_const_nhds hx).div
      (affineSum_tendsto L hL hP hσ ha tendsto_const_nhds tendsto_const_nhds)
      (normalizer_pos L hL a₀ m hσ).ne'
  exact (key m₁ σ₁ h1).div (key m₂ σ₂ h2)
    (div_pos (gaussian_pos _ _ _) (normalizer_pos L hL a₀ m₂ h2)).ne'

end CriticalFK.P310
