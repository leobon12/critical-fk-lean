import CriticalFK.P443Blend
import CriticalFK.P443LeftEnd

/-! P443: the blended continuum bridge has a bounded density with respect to the raw pair, and it
tends to the bridge. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
namespace CriticalFK.P443
open F04 CriticalFK.P442

lemma version_apply (x : X) (u : ℝ≥0) : S08.vectorVersion x u = P162.pairVector (x.val u) := by
  rw [P162.vector_eq_pair, P162.vectorVersion_eval]

/-- The bridge path as a function of the glued raw path. -/
def bridgeMap (T : ℝ≥0) (z : ℝ × ℝ) (p : X × X) : S08.VectorPath :=
  S08.vectorVersion (shape (T + T) z (conc T p))

lemma bridgeMap_apply (T : ℝ≥0) (z : ℝ × ℝ) (p : X × X) (u : ℝ≥0) :
    bridgeMap T z p u = P162.pairVector (if u < 1 then (conc T p).val ((T + T) * u) else z) :=
  version_apply _ u

lemma blend_bridgeMap {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) (z : ℝ × ℝ) (p : X × X) :
    blend (ramp δ) 1 (P162.pairVector z) (bridgeMap T z p) =
      blend (ramp δ) (T + T) (P162.pairVector z) (S08.vectorVersion (conc T p)) := by
  refine GMCTilings.CadlagPath.ext (funext fun u => ?_)
  rw [blend_apply, blend_apply]
  rcases le_or_gt (1 - δ / 2) (u : ℝ) with h | h
  · rw [ramp_zero hδ h, zero_smul, zero_smul]
  · have h1 : u < 1 := by rw [← NNReal.coe_lt_coe, NNReal.coe_one]; linarith
    rw [one_mul, bridgeMap_apply, ite_eq_left h1, version_apply]

/-- The time at which the blended path is finished. -/
def cutTime (δ : ℝ) (t : ℝ≥0) : ℝ≥0 := (1 - δ / 2).toNNReal * t

lemma coe_cutTime {δ : ℝ} (h1 : δ ≤ 1) (t : ℝ≥0) : (cutTime δ t : ℝ) = (1 - δ / 2) * t := by
  rw [cutTime, NNReal.coe_mul, Real.coe_toNNReal _ (by linarith)]

lemma measurable_blend_past {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) (t : ℝ≥0) (ζ : E2) :
    Measurable[MeasurableSpace.comap (past (cutTime δ t)) inferInstance]
      (fun x : X => blend (ramp δ) t ζ (S08.vectorVersion x)) := by
  refine @GMCTilings.CadlagPath.measurable_of_forall_eval 2 X
    (MeasurableSpace.comap (past (cutTime δ t)) inferInstance) _ fun u => ?_
  rcases le_or_gt (1 - δ / 2) (u : ℝ) with h | h
  · simp only [blend_apply, ramp_zero hδ h, zero_smul]
    exact @measurable_const _ _ _ (MeasurableSpace.comap (past (cutTime δ t)) inferInstance) _
  · have hle : t * u ∈ Iic (cutTime δ t) := by
      rw [mem_Iic, ← NNReal.coe_le_coe, coe_cutTime h1, NNReal.coe_mul, mul_comm]
      gcongr
    have hq : Measurable (fun q : Iic (cutTime δ t) → ℝ × ℝ => P162.pairVector (q ⟨t * u, hle⟩)) :=
      P162.continuous_pairVector.measurable.comp
        (measurable_pi_apply (⟨t * u, hle⟩ : Iic (cutTime δ t)))
    have hG : Measurable (fun q : Iic (cutTime δ t) → ℝ × ℝ =>
        ζ + ramp δ u • (P162.pairVector (q ⟨t * u, hle⟩) - ζ)) :=
      measurable_const.add ((hq.sub measurable_const).const_smul (ramp δ u))
    have e : (fun x : X => blend (ramp δ) t ζ (S08.vectorVersion x) u) =
        (fun q : Iic (cutTime δ t) → ℝ × ℝ => ζ + ramp δ u • (P162.pairVector (q ⟨t * u, hle⟩) - ζ)) ∘
          past (cutTime δ t) := by
      funext x
      rw [blend_apply, version_apply]; rfl
    rw [e]
    exact hG.comp (comap_measurable _)

/-- The density of the blended bridge. -/
def weight (t : ℝ) (z : ℝ × ℝ) (δ : ℝ) (y : ℝ × ℝ) : ℝ :=
  S12.cauchyPairDensity (δ / 2 * t) (z - y) / S12.cauchyPairDensity t z

lemma blend_map {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) {T : ℝ≥0} (hT : 0 < T) (z : ℝ × ℝ) :
    (bridgeLaw T z).map (blend (ramp δ) 1 (P162.pairVector z)) =
      (PL.withDensity fun w => ENNReal.ofReal
        (weight (T + T : ℝ≥0) z δ (w.val (cutTime δ (T + T))))).map
        (fun x => blend (ramp δ) (T + T) (P162.pairVector z) (S08.vectorVersion x)) := by
  set t : ℝ≥0 := T + T with htdef
  set s := cutTime δ t with hs
  set ζ := P162.pairVector z
  have ht : 0 < t := by positivity
  have ht' : (0 : ℝ) < t := ht
  have hst : s < t := by
    rw [← NNReal.coe_lt_coe, hs, coe_cutTime h1]; nlinarith
  have hbm := measurable_bridgeMap T z
  have hφ : Measurable (fun x : X => blend (ramp δ) t ζ (S08.vectorVersion x)) :=
    (measurable_blend _ _ _).comp P162.measurable_vectorVersion
  refine Measure.ext fun S hS => ?_
  obtain ⟨S', hS', he⟩ := measurable_blend_past hδ h1 t ζ hS
  have hI : Measurable (S'.indicator (1 : (Iic s → ℝ × ℝ) → ℝ≥0∞)) := measurable_one.indicator hS'
  have key := pairMeasure_prefix hT hst z hI
  have hA : MeasurableSet ((fun p : X × X => blend (ramp δ) t ζ (S08.vectorVersion (conc T p))) ⁻¹' S) :=
    (hφ.comp (measurable_conc T)) hS
  have hmem : ∀ x : X, S'.indicator (1 : (Iic s → ℝ × ℝ) → ℝ≥0∞) (past s x) =
      ((fun x : X => blend (ramp δ) t ζ (S08.vectorVersion x)) ⁻¹' S).indicator 1 x := by
    intro x
    have hx : past s x ∈ S' ↔ x ∈ (fun x : X => blend (ramp δ) t ζ (S08.vectorVersion x)) ⁻¹' S := by
      rw [← he]; rfl
    by_cases hh : past s x ∈ S'
    · rw [indicator_of_mem hh, indicator_of_mem (hx.1 hh)]; rfl
    · rw [indicator_of_notMem hh, indicator_of_notMem (fun h => hh (hx.2 h))]
  have hL : (bridgeLaw T z).map (blend (ramp δ) 1 ζ) S =
      ∫⁻ p, S'.indicator 1 (past s (conc T p)) ∂pairMeasure T z := by
    rw [bridgeLaw, Measure.map_map (measurable_blend _ _ _) hbm,
      Measure.map_apply ((measurable_blend _ _ _).comp hbm) hS]
    have e : (blend (ramp δ) 1 ζ ∘ fun p => S08.vectorVersion (shape (T + T) z (conc T p))) =
        fun p : X × X => blend (ramp δ) t ζ (S08.vectorVersion (conc T p)) :=
      funext fun p => blend_bridgeMap hδ T z p
    rw [e, ← lintegral_indicator_one hA]
    exact lintegral_congr fun p => (hmem (conc T p)).symm
  have hd : Measurable fun w : X => rho ((t : ℝ) - s) (z - w.val s) :=
    measurable_rho_comp (sub_pos.2 (NNReal.coe_lt_coe.2 hst)) (measurable_const.sub (measurable_val s))
  have hc : (t : ℝ) - s = δ / 2 * t := by rw [hs, coe_cutTime h1]; ring
  have hw : ∀ w : X, ENNReal.ofReal (weight t z δ (w.val s)) =
      (rho t z)⁻¹ * rho ((t : ℝ) - s) (z - w.val s) := by
    intro w
    rw [weight, ENNReal.ofReal_div_of_pos (dens_pos ht' z), ENNReal.div_eq_inv_mul, hc]; rfl
  have hdI : Measurable fun w : X => rho ((t : ℝ) - s) (z - w.val s) *
      S'.indicator (1 : (Iic s → ℝ × ℝ) → ℝ≥0∞) (past s w) := hd.mul (hI.comp (measurable_past s))
  rw [hL, key, Measure.map_apply hφ hS, withDensity_apply _ (hφ hS),
    ← lintegral_indicator (hφ hS)]
  refine (lintegral_const_mul _ hdI).symm.trans ?_
  refine lintegral_congr fun w => ?_
  rw [hmem w]
  by_cases hh : w ∈ (fun x : X => blend (ramp δ) t ζ (S08.vectorVersion x)) ⁻¹' S
  · rw [indicator_of_mem hh, indicator_of_mem hh, hw, Pi.one_apply, mul_one]
  · rw [indicator_of_notMem hh, indicator_of_notMem hh, mul_zero, mul_zero]

lemma weight_nonneg {t : ℝ} (ht : 0 < t) (z : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) (y : ℝ × ℝ) :
    0 ≤ weight t z δ y := div_nonneg (dens_pos (by positivity) _).le (dens_pos ht _).le

lemma continuous_weight {t : ℝ} (ht : 0 < t) (z : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (weight t z δ) :=
  ((dens_cont (by positivity)).comp (continuous_const.sub continuous_id)).div_const _

theorem blend_integral {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) {T : ℝ≥0} (hT : 0 < T) (z : ℝ × ℝ)
    {F : S08.VectorPath → ℝ} (hF : Measurable F) :
    ∫ p, F (blend (ramp δ) 1 (P162.pairVector z) p) ∂bridgeLaw T z =
      ∫ p, weight (T + T : ℝ≥0) z δ (S08.vectorEval p (cutTime δ (T + T))) *
        F (blend (ramp δ) (T + T) (P162.pairVector z) p) ∂S08.rawVectorLaw := by
  have ht : (0 : ℝ) < (T + T : ℝ≥0) := NNReal.coe_pos.2 (by positivity)
  have hφ : Measurable (fun x : X =>
      blend (ramp δ) (T + T) (P162.pairVector z) (S08.vectorVersion x)) :=
    (measurable_blend _ _ _).comp P162.measurable_vectorVersion
  have hw : Measurable fun w : X => weight (T + T : ℝ≥0) z δ (w.val (cutTime δ (T + T))) :=
    (continuous_weight ht z hδ).measurable.comp (measurable_val _)
  have hR : Measurable fun p : S08.VectorPath =>
      weight (T + T : ℝ≥0) z δ (S08.vectorEval p (cutTime δ (T + T))) *
        F (blend (ramp δ) (T + T) (P162.pairVector z) p) :=
    ((continuous_weight ht z hδ).measurable.comp (P162.measurable_vectorEval _)).mul
      (hF.comp (measurable_blend _ _ _))
  rw [← integral_map (measurable_blend _ _ _).aemeasurable hF.aestronglyMeasurable,
    blend_map hδ h1 hT z, integral_map hφ.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), S08.rawVectorLaw,
    integral_map P162.measurable_vectorVersion.aemeasurable hR.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [P162.vectorVersion_eval, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (weight_nonneg ht z hδ _)]

/-- The blends of the bridge tend to the bridge as the blended piece shrinks. -/
theorem blend_to_bridge {T : ℝ≥0} (hT : 0 < T) (z : ℝ × ℝ) {F : S08.VectorPath → ℝ}
    (hF : Continuous F) {M : ℝ} (hM : ∀ p, |F p| ≤ M) {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k)
    (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k => ∫ p, F (blend (ramp (δ k)) 1 (P162.pairVector z) p) ∂bridgeLaw T z) atTop
      (𝓝 (∫ p, F p ∂bridgeLaw T z)) := by
  have hbm := measurable_bridgeMap T z
  have := pairMeasure_probability hT z
  have hB : ∀ k, Measurable fun p => F (blend (ramp (δ k)) 1 (P162.pairVector z) p) := fun k =>
    hF.measurable.comp (measurable_blend _ _ _)
  have e : ∀ G : S08.VectorPath → ℝ, Measurable G →
      ∫ p, G p ∂bridgeLaw T z = ∫ p, G (bridgeMap T z p) ∂pairMeasure T z := fun G hG => by
    rw [bridgeLaw, integral_map hbm.aemeasurable hG.aestronglyMeasurable]; rfl
  rw [e F hF.measurable]
  simp_rw [e _ (hB _)]
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun k => ((hB k).comp hbm).aestronglyMeasurable) (integrable_const M)
    (fun k => ae_of_all _ fun p => hM _) ?_
  filter_upwards [left_end hT z] with p hp
  refine (hF.tendsto _).comp ?_
  refine GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.2 fun ε hε N => ?_
  have hT2 : 0 < T + T := by positivity
  have h1 : Tendsto (fun u : ℝ≥0 => P162.pairVector ((conc T p).val ((T + T) * u))) (𝓝[<] 1)
      (𝓝 (P162.pairVector z)) := by
    refine (P162.continuous_pairVector.tendsto z).comp (hp.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · have hc : Continuous fun u : ℝ≥0 => (T + T) * u := by fun_prop
      have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      rwa [mul_one] at this
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_lt_of_lt_one_right hT2 hu
  obtain ⟨a, ha, hau⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (zero_lt_one' ℝ≥0)).1
    ((Metric.tendsto_nhds.1 h1) ε hε)
  have ha' : (0 : ℝ) < 1 - a := by
    have : (a : ℝ) < 1 := by exact_mod_cast ha
    linarith
  filter_upwards [hδ0.eventually (gt_mem_nhds ha')] with k hk
  refine ⟨OrderIso.refl _, fun u => by simpa using hε.le, fun u _ => ?_⟩
  rw [dist_comm]
  refine dist_blend_le (hδ k) hε.le (fun v hv => ?_) u
  rw [bridgeMap_apply]
  by_cases h : v < 1
  · rw [ite_eq_left h]
    have hav : a < v := by rw [← NNReal.coe_lt_coe]; linarith
    exact (show dist _ _ < ε from hau ⟨hav, h⟩).le
  · rw [ite_eq_right h, dist_self]; exact hε.le

end CriticalFK.P443
