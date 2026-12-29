import CriticalFK.P1640Draw
import CriticalFK.P1640Weight

/-! P1640: lengths are bounded below. For P in [n,n+1] the densities have one integrable bound under the law of size n, and the
length of the chart of a stage is positive almost surely. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P1640
open I01 P1599 P539 P557

section bound
variable {P n : ℝ}

/-- The reading of the perimeter is 0 or at least 1/n. -/
theorem reading_inv (hn : 0 < n) (k : ℕ) : 0 ≤ (k:ℝ)/n ∧ 0 ≤ ((k:ℝ)/n)⁻¹ ∧ ((k:ℝ)/n)⁻¹ ≤ n := by
  refine ⟨by positivity, by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hn.le]
  · rw [inv_div]; exact div_le_self hn.le (by exact_mod_cast hk)

theorem quot_upper {t u : ℝ} (h0 : 1/2 ≤ t) (h1 : t ≤ 1) (a : 0 ≤ u) (b : 0 ≤ u⁻¹) (c : u⁻¹ ≤ n) :
    quot t u ≤ 2 * Real.exp n * quot (1/2) u := by
  have e : 2 * Real.exp n * quot (1/2) u = Real.exp (n + (-(1/2 * u) - (1/2*u)⁻¹ + (u + u⁻¹))) := by
    rw [Real.exp_add]; unfold quot; ring
  have ht : (0:ℝ) < t := by linarith
  have h2 : u⁻¹ ≤ (t*u)⁻¹ := by
    rw [mul_inv]; exact le_mul_of_one_le_left b ((one_le_inv₀ ht).2 h1)
  have h3 : (1/2*u)⁻¹ = 2 * u⁻¹ := by rw [mul_inv]; norm_num
  rw [e]
  calc quot t u ≤ 1 * Real.exp (-(t * u) - (t * u)⁻¹ + (u + u⁻¹)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ _ := by
      rw [one_mul, Real.exp_le_exp, h3]
      nlinarith [mul_le_mul_of_nonneg_right h0 a]

theorem quot_lower {t u : ℝ} (h0 : 1/2 ≤ t) (h1 : t ≤ 1) (a : 0 ≤ u) (b : 0 ≤ u⁻¹) (c : u⁻¹ ≤ n) :
    1/2 * Real.exp (-n) ≤ quot t u := by
  have ht : (0:ℝ) < t := by linarith
  have h2 : (t*u)⁻¹ ≤ 2 * u⁻¹ := by
    rw [mul_inv]; refine mul_le_mul_of_nonneg_right ?_ b
    rw [inv_le_comm₀ ht two_pos]; linarith
  refine mul_le_mul h0 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le ht.le
  nlinarith [mul_le_mul_of_nonneg_right h1 a]

/-- One bound for all sizes in [n,2n]. -/
def cap (n : ℝ) (z : PalmSample) : ℝ≥0∞ := (ENNReal.ofReal (1/2 * Real.exp (-n)))⁻¹ * (ENNReal.ofReal (2 * Real.exp n) * factor (2*n) n z)

theorem density_cap (hn : 0 < n) (h1 : n ≤ P) (h2 : P ≤ 2*n) (z : PalmSample) : density P n z ≤ cap n z := by
  have hP : 0 < P := hn.trans_le h1
  have t0 : 1/2 ≤ n/P := by rw [le_div_iff₀ hP]; linarith
  have t1 : n/P ≤ 1 := (div_le_one hP).2 h1
  have e2 : n/(2*n) = 1/2 := by field_simp
  have a1 : factor P n z ≤ ENNReal.ofReal (2 * Real.exp n) * factor (2*n) n z := by
    obtain ⟨a, b, c⟩ := reading_inv hn (palmBlue z)
    rw [factor, factor, e2, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (quot_upper t0 t1 a b c)
  have a2 : ENNReal.ofReal (1/2 * Real.exp (-n)) ≤ mass P * (mass n)⁻¹ := by
    have := prob hn
    rw [← mean_factor hP hn]
    calc ENNReal.ofReal (1/2 * Real.exp (-n)) = ∫⁻ _, ENNReal.ofReal (1/2 * Real.exp (-n)) ∂pairLaw n := by simp
      _ ≤ _ := lintegral_mono fun z => by
        obtain ⟨a, b, c⟩ := reading_inv hn (palmBlue z)
        exact ENNReal.ofReal_le_ofReal (quot_lower t0 t1 a b c)
  have a3 : (mass P)⁻¹ * mass n ≤ (ENNReal.ofReal (1/2 * Real.exp (-n)))⁻¹ := by
    refine le_trans (le_of_eq ?_) (ENNReal.inv_le_inv.2 a2)
    rw [ENNReal.mul_inv (.inl (mass_ne hP).1) (.inl (mass_ne hP).2), inv_inv]
  exact mul_le_mul' a3 a1

theorem cap_measurable (n : ℝ) : Measurable (cap n) := ((factor_measurable _ _).const_mul _).const_mul _

theorem cap_mean (hn : 0 < n) : ∫⁻ z, cap n z ∂pairLaw n ≠ ⊤ := by
  unfold cap
  rw [lintegral_const_mul _ ((factor_measurable _ _).const_mul _), lintegral_const_mul _ (factor_measurable _ _),
    mean_factor (by positivity) hn]
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 ?_) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (mass_ne (by positivity)).2 (ENNReal.inv_ne_top.2 (mass_ne hn).1)))
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

end bound

/-- An almost surely positive variable is rarely small. -/
theorem rarely_small {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Z : Ω → ℝ≥0∞} (hZ : Measurable Z)
    (h : ∀ᵐ ω ∂ν, 0 < Z ω) {η : ℝ} (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧ ν {ω | Z ω ≤ ENNReal.ofReal c} ≤ ENNReal.ofReal η := by
  have hanti : Antitone fun k : ℕ => {ω | Z ω ≤ ENNReal.ofReal (1/((k:ℝ)+1))} := fun a b hab ω hω =>
    le_trans hω (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)))
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun k => (measurableSet_le hZ measurable_const).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have h0 : ν (⋂ k : ℕ, {ω | Z ω ≤ ENNReal.ofReal (1/((k:ℝ)+1))}) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) h
    have h1 : ∀ k : ℕ, Z ω ≤ ENNReal.ofReal (1/((k:ℝ)+1)) := fun k => mem_iInter.1 hω k
    have h2 : Tendsto (fun k : ℕ => ENNReal.ofReal (1/((k:ℝ)+1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    exact not_lt.2 (ge_of_tendsto' h2 h1)
  rw [h0] at ht
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const (ENNReal.ofReal_pos.2 hη)).exists
  exact ⟨_, by positivity, hk.le⟩

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω}

/-- Reading a chart law on sets which only matter for charts. -/
theorem chart_outer (hy : IsRawChartExtraction y) {ν : Measure Ω} (j : ℕ) (t : ℝ≥0∞) :
    ν.map (chartStage y j) {s | stageEL s ≤ t} ≤ ν {ω | (rawPrototype y).measurement j ω ≤ t} := by
  let _ : MeasurableSpace SphereContinuous := borel _
  have _ : BorelSpace SphereContinuous := ⟨rfl⟩
  let J : Set SphereContinuous := {f | (P515.ringOf f).Jordan}
  let m : SphereContinuous → ℝ≥0∞ := fun f => S15.extremalLength S15.roundArea (P515.ringOf f).through
  have hJ : MeasurableSet J := by
    let _ : MeasurableSpace C(S15.ClosedRing, ST1.Sphere) := borel _
    have _ : BorelSpace C(S15.ClosedRing, ST1.Sphere) := ⟨rfl⟩
    have h1 : Measurable fun f : SphereContinuous => f.comp prototypeAnnulus :=
      (ContinuousMap.continuous_precomp prototypeAnnulus).measurable
    exact h1 P515.measurableSet_injective_sphere
  have hm : Measurable fun f : J => m f.1 :=
    (P515.sphere_ring_flow (fun f : J => P515.ringOf f.1)
      (P515.measurable_ringOf.comp measurable_subtype_coe) fun f => f.2).1
  have hbad : MeasurableSet {f | f ∈ J → m f ≤ t} := by
    have : {f | f ∈ J → m f ≤ t} = (Subtype.val '' ((fun f : J => m f.1) ⁻¹' Ioi t))ᶜ := by
      ext f
      simp only [mem_ofPred_eq, mem_compl_iff, mem_image, mem_preimage, mem_Ioi, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun h ⟨hf, hlt⟩ => not_le.2 hlt (h hf), fun h hf => not_lt.1 fun hlt => h ⟨hf, hlt⟩⟩
    rw [this]; exact (hJ.subtype_image (hm measurableSet_Ioi)).compl
  have hp : @Measurable ChartStage SphereContinuous _ _ (fun s => s) := measurable_id
  have hb : MeasurableSet {s : ChartStage | (P515.ringOf s).Jordan → stageEL s ≤ t} := hp hbad
  calc ν.map (chartStage y j) {s | stageEL s ≤ t} ≤ ν.map (chartStage y j) {s | (P515.ringOf s).Jordan → stageEL s ≤ t} :=
        measure_mono fun s hs _ => hs
    _ = ν (chartStage y j ⁻¹' {s | (P515.ringOf s).Jordan → stageEL s ≤ t}) := Measure.map_apply (chartStage_measurable hy j) hb
    _ ≤ _ := by
      refine measure_mono fun ω h => ?_
      simp only [mem_ofPred_eq, P515.rawPrototype_measurement]
      exact h (P515.rawAnnulus_jordan y j ω)

/-- The chart law of a renewed stage. -/
theorem mix_chart (hy : IsRawChartExtraction y) (j : ℕ) {d : PalmSample → ℝ≥0∞} (hd : Measurable d)
    (h1 : ∫⁻ z, d z ∂pairLaw (y.primary.scale j) = 1) : (mixLaw d (y.primary.law.map (stageRead y j))).map chartOf =
    (y.primary.law.withDensity fun ω => d (y.primary.finite j ω)).map (chartStage y j) := by
  have ip := P1599.prob hy
  have hf : AEMeasurable (stageRead y j) y.primary.law := (P538.rawStage_measurable y hy j).aemeasurable.prodMk (input_aemeasurable hy)
  have hD : Measurable fun ω => d (y.primary.finite j ω) := hd.comp (finite_law hy j).2.1
  have hD1 : ∫⁻ ω, d (y.primary.finite j ω) ∂y.primary.law = 1 := by
    rw [← h1, ← (finite_law hy j).2.2, lintegral_map hd (finite_law hy j).2.1]
  have i2 := fresh_prob hD1
  have e1 : (fresh y.primary.law fun ω => d (y.primary.finite j ω)).map (stageRead y j) =
    fresh (y.primary.law.map (stageRead y j)) fun q => d q.1.1 := fresh_map hf (d := fun q : FullStage => d q.1.1) (hd.comp measurable_fst.fst)
  have hf2 : AEMeasurable (stageRead y j) (fresh y.primary.law fun ω => d (y.primary.finite j ω)) := hf.mono_ac fresh_ac
  have e2 := prod_map_ae (ρ := (volume : Measure I)) hf hf2
  have hpair : AEMeasurable (fun t : Ω × Ω × I => (stageRead y j t.1, stageRead y j t.2.1, t.2.2))
      (y.primary.law.prod ((fresh y.primary.law fun ω => d (y.primary.finite j ω)).prod volume)) :=
    (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      ((hf2.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)).prodMk
        measurable_snd.snd.aemeasurable)
  rw [mixLaw, Measure.map_map chartOf_measurable (mix_measurable hd), ← e1, ← e2,
    AEMeasurable.map_map_of_aemeasurable (chartOf_measurable.comp (mix_measurable hd)).aemeasurable hpair, ← pick_law hD hD1,
    Measure.map_map (chartStage_measurable hy j) (pick_measurable hD)]
  refine congrArg (fun F => Measure.map F _) (funext fun t => ?_)
  by_cases h : ENNReal.ofReal t.2.2 < d (y.primary.finite j t.1)
  · have h3 : ENNReal.ofReal t.2.2 < d (stageRead y j t.1).1.1 := h
    simp only [Function.comp_apply, mix, pick, h, h3, ite_true]; rfl
  · have h3 : ¬ ENNReal.ofReal t.2.2 < d (stageRead y j t.1).1.1 := h
    simp only [Function.comp_apply, mix, pick, h, h3, ite_false]; rfl

/-- **Lengths near one size.** -/
theorem length_near (hy : IsRawChartExtraction y) (j : ℕ) {η : ℝ} (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧ ∀ P, y.primary.scale j ≤ P → P ≤ 2 * y.primary.scale j →
    (mixLaw (density P (y.primary.scale j)) (y.primary.law.map (stageRead y j))).map chartOf {s | stageEL s ≤ ENNReal.ofReal c} ≤ ENNReal.ofReal η := by
  obtain ⟨hn, hf, hl⟩ := finite_law hy j
  let ν := y.primary.law.withDensity fun ω => cap (y.primary.scale j) (y.primary.finite j ω)
  have iν : IsFiniteMeasure ν := by
    refine isFiniteMeasure_withDensity ?_
    rw [← lintegral_map (cap_measurable _) hf, hl]; exact cap_mean hn
  obtain ⟨-, hm, -⟩ := P515.D8_3_prototype_realized_of Ω y hy
  have hpos : ∀ᵐ ω ∂y.primary.law, 0 < (rawPrototype y).measurement j ω := by
    have := (hm j).2
    rw [P515.rawPrototype_law hy] at this
    exact this.mono fun _ h => h.1
  obtain ⟨c, hc, h⟩ := rarely_small (ν := ν) (hm j).1 ((withDensity_absolutelyContinuous _ _).ae_le hpos) hη
  refine ⟨c, hc, fun P h1 h2 => ?_⟩
  have hP := hn.trans_le h1
  have hmean : ∫⁻ z, density P (y.primary.scale j) z ∂pairLaw (y.primary.scale j) = 1 := by
    have := prob hP
    have h : pairLaw P univ = 1 := measure_univ
    rwa [law_density hP hn, withDensity_apply _ .univ, Measure.restrict_univ] at h
  rw [mix_chart hy j (density_measurable _ _) hmean]
  refine (chart_outer hy j _).trans (le_trans ?_ h)
  exact withDensity_mono (.of_forall fun ω => density_cap hn h1 h2 _) _

end CriticalFK.P1640
