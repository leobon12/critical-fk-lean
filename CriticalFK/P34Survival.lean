import CriticalFK.P34Limit
import CriticalFK.S22StatementsShell

/-! Page 207: the survival bound `P(inf_{[0,T]} X ≥ -u) ≤ C min(1, (u/T)^λ)`. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace CriticalFK.P34

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : ℝ≥0 → Ω → ℝ}

/-- A Lévy process run at speed `T`. -/
lemma levy_time {X : ℝ≥0 → Ω → ℝ} (hX : MoT.Lev.IsLevy X μ) (T : ℝ≥0) :
    MoT.Lev.IsLevy (fun t ω => X (T * t) ω) μ where
  meas t := hX.meas _
  zero := by simpa using hX.zero
  indep := by
    intro n t ht
    exact hX.indep n (fun i => T * t i) fun i j h => by dsimp only; gcongr; exact ht h
  stat s t h := by
    have := hX.stat (T * s) (T * t) (by gcongr)
    rwa [← mul_tsub] at this
  cadlag := by
    filter_upwards [hX.cadlag] with ω hω
    rcases eq_or_ne T 0 with rfl | hT
    · have : MoT.Lev.path (fun t ω => X (0 * t) ω) ω = fun _ => X 0 ω := by
        funext t; simp [MoT.Lev.path]
      rw [this]; exact IsCadlag.const
    have hT' : 0 < T := pos_iff_ne_zero.2 hT
    have hmono : StrictMono fun t : ℝ≥0 => T * t := fun a b h => by dsimp only; gcongr
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have h1 : ContinuousWithinAt (MoT.Lev.path X ω) (Ioi (T * t)) (T * t) :=
        hω.isRightContinuous _
      exact h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨((continuous_const_mul T).tendsto t).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs => hmono hs⟩)
    · obtain ⟨l, hl⟩ := hω.tendsto_nhdsLT (T * t)
      exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.2 ⟨((continuous_const_mul T).tendsto t).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs => hmono hs⟩)⟩

/-- The bound for the supremum at time one. -/
theorem sup_small {l : ℝ} {c : ℝ≥0} (hl : 0 < l) (hl2 : l < 1 / 2) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Y : ℝ≥0 → Ω → ℝ), (∀ t, Measurable (Y t)) → (∀ ω, IsCadlag fun t => Y t ω) →
      (∀ ω, Y 0 ω = 0) → MoT.Lev.IsLevy Y μ → (∀ t, μ.map (Y t) = cauchyMeasure 0 (c * t)) →
      ∀ u : ℝ, 0 < u → μ.real {ω | S22.pathSupremum (fun s => Y s ω) 1 ≤ u} ≤ C * u ^ l := by
  obtain ⟨B, hB⟩ := psi_lower hl hl2
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 hc
  have h1e : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    linarith
  refine ⟨Real.exp 1 * (Real.exp B * (c : ℝ) ^ (-l)) / (1 - Real.exp (-1)), by positivity, ?_⟩
  intro Ω _ μ _ Y hm hcad h0 hY hlaw u hu
  set a : ℝ := u⁻¹ with ha'
  have ha : 0 < a := by positivity
  have hSm := measurable_sup hm hcad 1
  -- Markov
  have m1 : μ.real {ω | S22.pathSupremum (fun s => Y s ω) 1 ≤ u} * Real.exp (-1) ≤ Flap Y μ a 1 := by
    have hset : MeasurableSet {ω | S22.pathSupremum (fun s => Y s ω) 1 ≤ u} :=
      measurableSet_le hSm measurable_const
    rw [← smul_eq_mul, ← setIntegral_const]
    refine (setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
      (integrable_expsup hm hcad h0 ha.le 1).integrableOn hset fun ω hω => ?_).trans
      (setIntegral_le_integral (integrable_expsup hm hcad h0 ha.le 1)
        (ae_of_all _ fun ω => (Real.exp_pos _).le))
    refine Real.exp_le_exp.2 ?_
    have hω' : S22.pathSupremum (fun s => Y s ω) 1 ≤ u := hω
    have : a * S22.pathSupremum (fun s => Y s ω) 1 ≤ 1 := by
      calc _ ≤ a * u := by gcongr
        _ = 1 := by rw [ha']; field_simp
    linarith
  -- deterministic against exponential horizon
  have m2 : (1 - Real.exp (-1)) * Flap Y μ a 1 ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Flap Y μ a t.toNNReal := by
    have hFm : Measurable fun t : ℝ => Flap Y μ a t.toNNReal :=
      (Flap_anti hm hcad h0 ha.le).measurable.comp measurable_real_toNNReal
    have hFb (t : ℝ) := integral_mem (μ := μ)
      (f := fun ω => Real.exp (-a * S22.pathSupremum (fun s => Y s ω) t.toNNReal))
      (fun ω => (Real.exp_pos _).le) fun ω => exp_le_one ha.le (sup_nonneg (hcad ω) (h0 ω) _)
    have hii := integrable_exp_mul hFm fun t => (hFb t).2
    have h2 : (1 - Real.exp (-1)) * Flap Y μ a 1 =
        ∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) * Flap Y μ a 1 := by
      rw [integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_neg, integral_exp]
      simp
    rw [h2]
    have hsub : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := Ioc_subset_Ioi_self
    refine (setIntegral_mono_on ?_ (hii.mono_set hsub) measurableSet_Ioc fun t ht => ?_).trans
      (setIntegral_mono_set hii (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le (hFb t).1)
        (HasSubset.Subset.eventuallyLE hsub))
    · have : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by
        simpa using integrableOn_exp_neg_Ioi 0
      exact (this.mono_set hsub).mul_const _
    · refine mul_le_mul_of_nonneg_left (Flap_anti hm hcad h0 ha.le ?_) (Real.exp_pos _).le
      exact Real.toNNReal_le_one.2 ht.2
  rw [sup_laplace hm hcad h0 hY hc hlaw ha] at m2
  have m3 : Real.exp (-∫ t in Ioi (0 : ℝ), psi (a * c) t) ≤
      Real.exp B * (c : ℝ) ^ (-l) * u ^ l := by
    have h1 := hB (a * c) (by positivity)
    rw [Real.rpow_def_of_pos hc', Real.rpow_def_of_pos hu, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [Real.log_mul ha.ne' hc'.ne', ha', Real.log_inv] at h1
    linarith
  have m4 := m2.trans m3
  have e1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have m5 : μ.real {ω | S22.pathSupremum (fun s => Y s ω) 1 ≤ u} ≤ Real.exp 1 * Flap Y μ a 1 := by
    calc _ = Real.exp 1 * (μ.real {ω | S22.pathSupremum (fun s => Y s ω) 1 ≤ u} * Real.exp (-1)) := by
          rw [mul_comm (μ.real _), ← mul_assoc, e1, one_mul]
      _ ≤ _ := by gcongr
  refine m5.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ h1e]
  calc _ = Real.exp 1 * ((1 - Real.exp (-1)) * Flap Y μ a 1) := by ring
    _ ≤ Real.exp 1 * (Real.exp B * (c : ℝ) ^ (-l) * u ^ l) := by gcongr
    _ = _ := by ring

/-- **The survival bound**, page 207. -/
theorem cauchy_survival : S22.U11_5b := by
  intro l c hl hl2 hc
  obtain ⟨C, hC, H⟩ := sup_small hl hl2 hc
  refine ⟨max C 1, by positivity, ?_⟩
  intro Ω _ μ _ X hX hlaw T u hT hu
  have hT' : (0 : ℝ) < T := NNReal.coe_pos.2 hT
  -- reflection and scaling to time one
  have hZ : MoT.Lev.IsLevy (fun t ω => -(T : ℝ)⁻¹ * X (T * t) ω) μ :=
    F04.Transfer.levy_scale (levy_time hX T) _
  obtain ⟨Y, hm, hcad, h0, hY, hXY⟩ := exists_regular hZ
  have hlawY (t : ℝ≥0) : μ.map (Y t) = cauchyMeasure 0 (c * t) := by
    have h1 : μ.map (Y t) = μ.map (fun ω => -(T : ℝ)⁻¹ * X (T * t) ω) :=
      Measure.map_congr (hXY.mono fun ω h => (h t).symm)
    have h2 : (fun ω => -(T : ℝ)⁻¹ * X (T * t) ω) =
        (fun x => -(T : ℝ)⁻¹ * x) ∘ X (T * t) := rfl
    have hp : IsProbabilityMeasure ((cauchyMeasure 0 (c * (T * t))).map fun x => -(T : ℝ)⁻¹ * x) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    rw [h1, h2, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX.meas _), hlaw]
    refine Measure.ext_of_charFun (funext fun s => ?_)
    rw [charFun_map_mul, F04.cauchy_characteristic, F04.cauchy_characteristic]
    congr 3
    rw [abs_mul, abs_neg, abs_inv, abs_of_pos hT']
    push_cast; field_simp
  have hsub : μ {ω | S22.pathSurvives (fun t => X t ω) T u} ≤
      μ {ω | S22.pathSupremum (fun s => Y s ω) 1 ≤ u / T} := by
    refine measure_mono_ae ?_
    filter_upwards [hXY] with ω hω hs
    have hs' : ∀ t ∈ Icc 0 T, -u ≤ X t ω := hs
    refine sup_le fun s hs1 => ?_
    have h3 := hs' (T * s) ⟨zero_le, by
      calc T * s ≤ T * 1 := by gcongr
        _ = T := mul_one T⟩
    rw [← hω s, neg_mul, ← mul_neg, inv_mul_eq_div]
    gcongr
    linarith
  refine hsub.trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd : 0 < u / (T : ℝ) := by positivity
  have h4 := H Ω μ Y hm hcad h0 hY hlawY (u / T) hd
  have h5 : μ.real {ω | S22.pathSupremum (fun s => Y s ω) 1 ≤ u / T} ≤ 1 := measureReal_le_one
  have h6 : 0 ≤ (u / (T : ℝ)) ^ l := by positivity
  rcases le_total 1 ((u / (T : ℝ)) ^ l) with h | h
  · rw [min_eq_left h, mul_one]; exact h5.trans (le_max_right _ _)
  · rw [min_eq_right h]
    exact h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h6)

end CriticalFK.P34
