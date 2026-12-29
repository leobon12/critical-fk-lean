import CriticalFK.P1906Total

/-! P1906: one common length: the mean over the lengths for which the area u²A lies in [1,1+δ], divided by δ. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906

def dens (u : ℝ) : ℝ≥0∞ := if 0 < u then ENNReal.ofReal (Real.exp (-u - 1 / u)) else 0

/-- The lengths. -/
def lens (A δ : ℝ) : Set ℝ := {u | 1 ≤ u ^ 2 * A ∧ u ^ 2 * A ≤ 1 + δ}

theorem lens_eq {A δ : ℝ} (hA : 0 < A) (hδ : 0 ≤ δ) : lens A δ ∩ Ioi 0 = Icc (1 / √A) (1 / √A * √(1 + δ)) := by
  have hs : 0 < √A := Real.sqrt_pos.2 hA
  have hs2 : √A ^ 2 = A := Real.sq_sqrt hA.le
  have hd : √(1 + δ) ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
  ext u
  simp only [lens, mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Icc]
  have e : u ^ 2 * A = (u * √A) ^ 2 := by rw [mul_pow, hs2]
  rw [e, div_le_iff₀ hs, div_mul_eq_mul_div, one_mul, le_div_iff₀ hs]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : 0 < u * √A := mul_pos h3 hs
    exact ⟨by nlinarith, by rw [← hd] at h2; exact (pow_le_pow_iff_left₀ h4.le (Real.sqrt_nonneg _) two_ne_zero).1 h2⟩
  · rintro ⟨h1, h2⟩
    have h4 : 0 < u * √A := by linarith
    exact ⟨⟨by nlinarith, by rw [← hd]; exact pow_le_pow_left₀ h4.le h2 2⟩, by by_contra h; push Not at h; nlinarith⟩

theorem root_bounds {δ : ℝ} (hδ : 0 ≤ δ) : √(1 + δ) - 1 ≤ δ / 2 := by
  have := Real.sqrt_one_add_le (show -1 ≤ δ by linarith); linarith

theorem root_limit : Tendsto (fun δ : ℝ => (√(1 + δ) - 1) / δ) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h : Tendsto (fun δ : ℝ => 1 / (√(1 + δ) + 1)) (𝓝[>] 0) (𝓝 (1 / (√(1 + 0) + 1))) := by
    have : ContinuousAt (fun δ : ℝ => 1 / (√(1 + δ) + 1)) 0 := by
      refine continuousAt_const.div (by fun_prop) (by positivity)
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  rw [add_zero, Real.sqrt_one] at h
  refine (h.congr' ?_).trans_eq (by norm_num)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : (0:ℝ) < δ := hδ
  have hd : √(1 + δ) ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
  rw [div_eq_div_iff (by positivity) hδ0.ne']; nlinarith

theorem line_eq {A δ : ℝ} (hA : 0 < A) (hδ : 0 ≤ δ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ u, dens u * (lens A δ).indicator f u = ∫⁻ u in Icc (1 / √A) (1 / √A * √(1 + δ)), ENNReal.ofReal (Real.exp (-u - 1 / u)) * f u := by
  rw [← lens_eq hA hδ, ← lintegral_indicator (by rw [lens_eq hA hδ]; exact measurableSet_Icc)]
  refine lintegral_congr fun u => ?_
  by_cases h1 : u ∈ lens A δ <;> by_cases h2 : 0 < u <;> simp [dens, indicator, h1, h2]

theorem line_bound {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) {f : ℝ → ℝ≥0∞} (hf : ∀ u, f u ≤ 1) :
    (ENNReal.ofReal δ)⁻¹ * ∫⁻ u, dens u * (lens A δ).indicator f u ≤ 1 := by
  rw [line_eq hA hδ.le]
  set a := 1 / √A with ha
  have ha0 : 0 < a := by positivity
  have hd0 : 0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 hδ
  rw [ENNReal.inv_mul_le_iff hd0.ne' ENNReal.ofReal_ne_top, mul_one]
  calc _ ≤ ∫⁻ u in Icc a (a * √(1 + δ)), ENNReal.ofReal (Real.exp (-a)) := by
        refine setLIntegral_mono measurable_const fun u hu => ?_
        have hu0 : 0 < u := ha0.trans_le hu.1
        refine (mul_le_of_le_one_right zero_le (hf u)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
        have : 0 < 1 / u := by positivity
        linarith [hu.1]
    _ = ENNReal.ofReal (Real.exp (-a) * (a * (√(1 + δ) - 1))) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
    _ ≤ ENNReal.ofReal δ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : Real.exp (-a) * a ≤ 1 := by
          rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]; linarith [Real.add_one_le_exp a]
        have h2 : 0 ≤ √(1 + δ) - 1 := by
          have : 1 ≤ √(1 + δ) := Real.one_le_sqrt.2 (by linarith)
          linarith
        calc _ = (Real.exp (-a) * a) * (√(1 + δ) - 1) := by ring
          _ ≤ 1 * (δ / 2) := mul_le_mul h1 (root_bounds hδ.le) h2 zero_le_one
          _ ≤ δ := by linarith

/-- **The limit of one line.** -/
theorem line_limit {A : ℝ} (hA : 0 < A) {f : ℝ → ℝ≥0} (hf : ContinuousAt f (1 / √A)) :
    Tendsto (fun δ : ℝ => (ENNReal.ofReal δ)⁻¹ * ∫⁻ u, dens u * (lens A δ).indicator (fun u => (f u : ℝ≥0∞)) u) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (1 / √A * Real.exp (-(1 / √A) - 1 / (1 / √A))) * f (1 / √A)))) := by
  set a := 1 / √A with ha
  have ha0 : 0 < a := by positivity
  let g : ℝ → ℝ := fun u => Real.exp (-u - 1 / u) * f u
  have hg0 : ∀ u, 0 ≤ g u := fun u => by positivity
  have hg : ContinuousAt g a := by
    refine ContinuousAt.mul (Real.continuous_exp.continuousAt.comp (f := fun u : ℝ => -u - 1 / u) ?_) (NNReal.continuous_coe.continuousAt.comp hf)
    exact continuousAt_id.neg.sub (continuousAt_const.div continuousAt_id ha0.ne')
  have eg : ∀ u, ENNReal.ofReal (Real.exp (-u - 1 / u)) * (f u : ℝ≥0∞) = ENNReal.ofReal (g u) := fun u => by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_coe_nnreal]
  have hlen := root_limit.const_mul a
  have hsq : Tendsto (fun δ : ℝ => a * √(1 + δ)) (𝓝[>] 0) (𝓝 a) := by
    have : ContinuousAt (fun δ : ℝ => a * √(1 + δ)) 0 := by fun_prop
    have h := this.tendsto
    rw [add_zero, Real.sqrt_one, mul_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have goal : ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (a * Real.exp (-a - 1 / a)) * f a) = ENNReal.ofReal (a * (1 / 2) * g a) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp only [g]; ring
  rw [goal]
  -- between the two constants g a - e, g a + e
  have low : ∀ e > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), ENNReal.ofReal (a * ((√(1 + δ) - 1) / δ) * (g a - e)) ≤
      (ENNReal.ofReal δ)⁻¹ * ∫⁻ u, dens u * (lens A δ).indicator (fun u => (f u : ℝ≥0∞)) u ∧
      (ENNReal.ofReal δ)⁻¹ * ∫⁻ u, dens u * (lens A δ).indicator (fun u => (f u : ℝ≥0∞)) u ≤ ENNReal.ofReal (a * ((√(1 + δ) - 1) / δ) * (g a + e)) := by
    intro e he
    obtain ⟨r, hr, hr'⟩ := Metric.continuousAt_iff.1 hg e he
    filter_upwards [self_mem_nhdsWithin, hsq.eventually (gt_mem_nhds (show a < a + r by linarith))] with δ hδ h2
    have hδ0 : (0:ℝ) < δ := hδ
    have h1 : 1 ≤ √(1 + δ) := Real.one_le_sqrt.2 (by linarith)
    have hin : ∀ u ∈ Icc a (a * √(1 + δ)), |g u - g a| < e := fun u hu => hr' (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]; linarith [hu.2])
    have hpow : (ENNReal.ofReal δ)⁻¹ = ENNReal.ofReal δ⁻¹ := (ENNReal.ofReal_inv_of_pos hδ0).symm
    have hmass : ∀ c : ℝ, (ENNReal.ofReal δ)⁻¹ * ∫⁻ _ in Icc a (a * √(1 + δ)), ENNReal.ofReal c = ENNReal.ofReal (a * ((√(1 + δ) - 1) / δ) * c) := fun c => by
      have hq : 0 ≤ a * √(1 + δ) - a := by nlinarith
      rw [setLIntegral_const, Real.volume_Icc, hpow, ← ENNReal.ofReal_mul' hq, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    rw [line_eq hA hδ0.le]
    simp only [eg]
    rw [← hmass, ← hmass]
    exact ⟨mul_le_mul_right (setLIntegral_mono' measurableSet_Icc fun u hu => ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.1 (hin u hu)).1])) _,
      mul_le_mul_right (setLIntegral_mono' measurableSet_Icc fun u hu => ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.1 (hin u hu)).2])) _⟩
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have hc : Tendsto (fun e : ℝ => ENNReal.ofReal (a * (1 / 2) * (g a - e))) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (a * (1 / 2) * (g a - 0)))) := by
      have : Continuous fun e : ℝ => ENNReal.ofReal (a * (1 / 2) * (g a - e)) := ENNReal.continuous_ofReal.comp (by fun_prop)
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [sub_zero] at hc
    obtain ⟨e, he, he0⟩ := ((hc.eventually (lt_mem_nhds hb)).and self_mem_nhdsWithin).exists
    have h3 := (ENNReal.continuous_ofReal.tendsto _).comp (hlen.mul_const (g a - e))
    filter_upwards [low e he0, h3.eventually (lt_mem_nhds he)] with δ h4 h5 using h5.trans_le h4.1
  · have hc : Tendsto (fun e : ℝ => ENNReal.ofReal (a * (1 / 2) * (g a + e))) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (a * (1 / 2) * (g a + 0)))) := by
      have : Continuous fun e : ℝ => ENNReal.ofReal (a * (1 / 2) * (g a + e)) := ENNReal.continuous_ofReal.comp (by fun_prop)
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [add_zero] at hc
    obtain ⟨e, he, he0⟩ := ((hc.eventually (gt_mem_nhds hb)).and self_mem_nhdsWithin).exists
    have h3 := (ENNReal.continuous_ofReal.tendsto _).comp (hlen.mul_const (g a + e))
    filter_upwards [low e he0, h3.eventually (gt_mem_nhds he)] with δ h4 h5 using h4.2.trans_lt h5

end CriticalFK.P1906
#print axioms CriticalFK.P1906.line_limit
