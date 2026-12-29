import CriticalFK.P1591Shift

/-! P1591, part 3: the Markov property of the corner path at a fixed time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1591
open S07 F04

theorem raw_law : IsRawCauchyLaw rawCauchyLaw := P149.L5_1_of.1
theorem corner_spec {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) : S07.IsCornerTransform rawCauchyLaw z (cornerLaw z) := (P149.L5_1_of.2 z hz).1
theorem corner_measurable : Measurable cornerLaw := P165.measurable_cornerLaw P149.L5_1_of
instance raw_prob : IsProbabilityMeasure rawCauchyLaw := raw_law.1

theorem corner_dead {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) : ∀ᵐ v ∂cornerLaw z, v ∈ Dead :=
  (corner_spec hz).2.2.1.mono fun _ hv => Dead.of hv.2.2.2.2

theorem live_meas (t : ℝ≥0) : MeasurableSet {v : CornerPath | (t : ℝ≥0∞) < v.1} := measurableSet_lt measurable_const measurable_fst

theorem translate_measurable {X : Type*} [MeasurableSpace X] {y : X → ℝ × ℝ} {b : X → RawPath} (hy : Measurable y) (hb : Measurable b) :
    Measurable fun x => P145.shiftPath (y x) (b x) :=
  Measurable.subtype_mk (f := fun x => translatedPath (y x) (b x))
    (Measurable.of_eval fun u => hy.add ((measurable_pi_apply u).comp (measurable_subtype_coe.comp hb)))

theorem surv_aemeas {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] {y : X → ℝ × ℝ} {b : X → RawPath} (hy : Measurable y)
    (hb : Measurable b) (r : ℝ≥0) : AEMeasurable (fun x => survivingDensity (y x) r (b x)) μ := by
  have h1 := exit_aemeas μ (translate_measurable hy hb)
  have hS : NullMeasurableSet {x | (r : ℝ≥0∞) < quadrantExit (P145.shiftPath (y x) (b x)).val} μ := h1.nullMeasurable measurableSet_Ioi
  have h2 : Measurable fun x => ENNReal.ofReal (((y x).1 + (y x).2) ^ 2 * cornerH (translatedPath (y x) (b x) r)) :=
    (((hy.fst.add hy.snd).pow_const 2).mul (measurable_cornerH.comp (hy.add ((measurable_pi_apply r).comp (measurable_subtype_coe.comp hb))))).ennreal_ofReal
  refine (h2.aemeasurable.indicator₀ hS).congr (.of_forall fun x => ?_)
  simp only [indicator, survivingDensity, mem_ofPred_eq]
  rfl

/-- Integrals over the beginning of the corner path. -/
theorem corner_int {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) (r : ℝ≥0) {F : RawPath → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v in {v | (r : ℝ≥0∞) < v.1}, F (P145.stopPath r v.2) ∂cornerLaw z =
      ∫⁻ w, survivingDensity z r w * F (P145.stopPath r (P145.shiftPath z w)) ∂rawCauchyLaw := by
  have h := congrArg (fun m : Measure RawPath => ∫⁻ x, F x ∂m) (P145.corner_prefix_cadlag (corner_spec hz) r)
  have m1 : Measurable fun w => P145.stopPath r (P145.shiftPath z w) := (P145.measurable_stopPath r).comp (P145.measurable_shiftPath z)
  beta_reduce at h
  have m2 : Measurable fun v : CornerPath => P145.stopPath r v.2 := (P145.measurable_stopPath r).comp measurable_snd
  rw [lintegral_map hF m2, lintegral_map hF m1] at h
  exact h.trans (lintegral_withDensity_eq_lintegral_mul₀ (aemeasurable_survivingDensity _ z r) (hF.comp m1).aemeasurable)

theorem corner_cyl {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) (r : ℝ≥0) {A : Set RawPath} (hA : MeasurableSet A) :
    cornerLaw z (cyl r A) = ∫⁻ w, survivingDensity z r w * A.indicator 1 (P145.stopPath r (P145.shiftPath z w)) ∂rawCauchyLaw := by
  rw [← corner_int hz r (measurable_one.indicator hA), ← lintegral_indicator (live_meas r), ← lintegral_indicator_one (cyl_meas r hA)]
  refine lintegral_congr fun v => ?_
  by_cases h1 : (r : ℝ≥0∞) < v.1 <;> by_cases h2 : P145.stopPath r v.2 ∈ A <;> simp [cyl, indicator, h1, h2]

/-- The density of the beginning is multiplicative. -/
theorem surv_mul (z : ℝ × ℝ) (t r : ℝ≥0) (w : RawPath) :
    survivingDensity z (t + r) w = survivingDensity z t w * survivingDensity (z + w.val t) r (P1844.after t w) := by
  have e : (fun u => translatedPath z w (t + u)) = translatedPath (z + w.val t) (P1844.after t w) := by
    funext u; change z + w.val (t + u) = z + w.val t + (w.val (t + u) - w.val t); abel
  have h := exit_add (x := translatedPath z w) (t := t) (r := r)
  rw [e] at h
  unfold survivingDensity
  by_cases h1 : (t : ℝ≥0∞) < quadrantExit (translatedPath z w)
  · by_cases h2 : (r : ℝ≥0∞) < quadrantExit (translatedPath (z + w.val t) (P1844.after t w))
    · rw [ite_eq_left (h.2 ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
      have hq : z + w.val t ∈ positiveQuadrant := exit_inside h1
      have hs : 0 < (z + w.val t).1 + (z + w.val t).2 := add_pos hq.1 hq.2
      have e3 : cornerH (translatedPath z w t) = 1 / ((z + w.val t).1 + (z + w.val t).2) ^ 2 := ite_eq_left hq
      have e4 : translatedPath (z + w.val t) (P1844.after t w) r = translatedPath z w (t + r) := (congrFun e r).symm
      rw [e4, ← ENNReal.ofReal_mul (by rw [e3]; positivity), e3]
      congr 1
      field_simp
    · rw [ite_eq_right fun h' => h2 (h.1 h').2, ite_eq_right h2, mul_zero]
  · rw [ite_eq_right fun h' => h1 (h.1 h').1, ite_eq_right h1, zero_mul]

theorem surv_stop (z : ℝ × ℝ) (t : ℝ≥0) (w : RawPath) : survivingDensity z t (P145.stopPath t w) = survivingDensity z t w := by
  have h : ∀ s ≤ t, (P145.shiftPath z (P145.stopPath t w)).val s = (P145.shiftPath z w).val s := fun s hs => by
    change z + w.val (min s t) = z + w.val s; rw [min_eq_left hs]
  have h1 : (t : ℝ≥0∞) < quadrantExit (translatedPath z (P145.stopPath t w)) ↔ (t : ℝ≥0∞) < quadrantExit (translatedPath z w) :=
    ⟨exit_stop h, exit_stop fun s hs => (h s hs).symm⟩
  have h2 : translatedPath z (P145.stopPath t w) t = translatedPath z w t := h t le_rfl
  unfold survivingDensity
  simp only [h1, h2]

theorem surv_zero {z : ℝ × ℝ} {t : ℝ≥0} {w : RawPath} (h : z + w.val t ∉ positiveQuadrant) : survivingDensity z t w = 0 :=
  ite_eq_right fun h' => h (exit_inside h')

/-- One cylinder. -/
theorem markov_cyl {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) (t r : ℝ≥0) {A : Set RawPath} (hA : MeasurableSet A) :
    cornerLaw z ({v | (t : ℝ≥0∞) < v.1} ∩ rest t ⁻¹' cyl r A) = ∫⁻ v in {v | (t : ℝ≥0∞) < v.1}, cornerLaw (v.2.val t) (cyl r A) ∂cornerLaw z := by
  have hP := raw_law
  let I : RawPath → ℝ≥0∞ := A.indicator 1
  have mI : Measurable I := measurable_one.indicator hA
  let K : RawPath × RawPath → ℝ≥0∞ := fun p => survivingDensity z t p.1 *
    (survivingDensity (z + p.1.val t) r p.2 * I (P145.stopPath r (P145.shiftPath (z + p.1.val t) p.2)))
  have my : Measurable fun p : RawPath × RawPath => z + p.1.val t := measurable_const.add ((measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_fst))
  have : IsProbabilityMeasure (rawCauchyLaw.map (P145.stopPath t)) := (Measure.isProbabilityMeasure_map_iff (P145.measurable_stopPath t).aemeasurable).2 inferInstance
  have mK : AEMeasurable K ((rawCauchyLaw.map (P145.stopPath t)).prod rawCauchyLaw) :=
    (surv_aemeas _ measurable_const measurable_fst t).mul ((surv_aemeas _ my measurable_snd r).mul
      (mI.comp ((P145.measurable_stopPath r).comp (translate_measurable my measurable_snd))).aemeasurable)
  have hL : cornerLaw z ({v | (t : ℝ≥0∞) < v.1} ∩ rest t ⁻¹' cyl r A) = ∫⁻ w, K (P145.stopPath t w, P1844.after t w) ∂rawCauchyLaw := by
    have e : {v : CornerPath | (t : ℝ≥0∞) < v.1} ∩ rest t ⁻¹' cyl r A = cyl (t + r) ((fun x => P145.stopPath r (tail t x)) ⁻¹' A) := by
      ext v
      have e1 : P145.stopPath r (tail t (P145.stopPath (t + r) v.2)) = P145.stopPath r (tail t v.2) := by
        apply Subtype.ext; funext s
        change v.2.val (min (t + min s r) (t + r)) = v.2.val (t + min s r)
        rw [min_eq_left (add_le_add le_rfl (min_le_right _ _))]
      change ((t : ℝ≥0∞) < v.1 ∧ (r : ℝ≥0∞) < v.1 - t ∧ P145.stopPath r (tail t v.2) ∈ A) ↔ ((t + r : ℝ≥0) : ℝ≥0∞) < v.1 ∧ P145.stopPath r (tail t (P145.stopPath (t + r) v.2)) ∈ A
      rw [e1, lt_tsub_iff_left, ENNReal.coe_add]
      exact ⟨fun h => h.2, fun h => ⟨le_self_add.trans_lt h.1, h⟩⟩
    have mA' : MeasurableSet ((fun x => P145.stopPath r (tail t x)) ⁻¹' A) := ((P145.measurable_stopPath r).comp (measurable_tail t)) hA
    rw [e, corner_cyl hz _ mA']
    refine lintegral_congr fun w => ?_
    have h1 : (P145.stopPath t w).val t = w.val t := by change w.val (min t t) = _; rw [min_self]
    simp only [K, h1]
    rw [surv_stop, surv_mul, mul_assoc]
    congr 2
    have e2 : P145.stopPath r (tail t (P145.stopPath (t + r) (P145.shiftPath z w))) = P145.stopPath r (P145.shiftPath (z + w.val t) (P1844.after t w)) := by
      apply Subtype.ext; funext s
      change z + w.val (min (t + min s r) (t + r)) = z + w.val t + (w.val (t + min s r) - w.val t)
      rw [min_eq_left (add_le_add le_rfl (min_le_right _ _))]; abel
    rw [← e2]; rfl
  have mC : Measurable fun y => cornerLaw y (cyl r A) := (Measure.measurable_coe (cyl_meas r hA)).comp corner_measurable
  have hR : ∫⁻ v in {v | (t : ℝ≥0∞) < v.1}, cornerLaw (v.2.val t) (cyl r A) ∂cornerLaw z =
      ∫⁻ w, ∫⁻ b, K (P145.stopPath t w, b) ∂rawCauchyLaw ∂rawCauchyLaw := by
    have h := corner_int hz t (F := fun x => cornerLaw (x.val t) (cyl r A)) (mC.comp ((measurable_pi_apply t).comp measurable_subtype_coe))
    have e1 : ∀ x : RawPath, (P145.stopPath t x).val t = x.val t := fun x => by change x.val (min t t) = _; rw [min_self]
    simp only [e1] at h
    rw [h]
    refine lintegral_congr fun w => ?_
    change survivingDensity z t w * cornerLaw (z + w.val t) (cyl r A) = _
    simp only [K, e1, surv_stop]
    by_cases hq : z + w.val t ∈ positiveQuadrant
    · rw [corner_cyl hq r hA, lintegral_const_mul'']
      exact (surv_aemeas _ measurable_const measurable_id r).mul
        (mI.comp ((P145.measurable_stopPath r).comp (P145.measurable_shiftPath _))).aemeasurable
    · simp only [surv_zero hq, zero_mul, lintegral_zero]
  have h3 := split_law hP t
  rw [hL, hR, ← lintegral_map' (f := K) (h3.map_eq ▸ mK) h3.measurable.aemeasurable, h3.map_eq, lintegral_prod _ mK]
  exact lintegral_map' mK.lintegral_prod_right' (P145.measurable_stopPath t).aemeasurable

/-- **The Markov property at a fixed time.** -/
theorem markov {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) (t : ℝ≥0) :
    ((cornerLaw z).restrict {v | (t : ℝ≥0∞) < v.1}).map (rest t) =
      ((cornerLaw z).restrict {v | (t : ℝ≥0∞) < v.1}).bind fun v => cornerLaw (v.2.val t) := by
  have := (corner_spec hz).1
  have mk : Measurable fun v : CornerPath => cornerLaw (v.2.val t) :=
    corner_measurable.comp ((measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_snd))
  have hin : ∀ᵐ v ∂(cornerLaw z).restrict {v | (t : ℝ≥0∞) < v.1}, v.2.val t ∈ positiveQuadrant := by
    rw [ae_restrict_iff' (live_meas t)]
    filter_upwards [(corner_spec hz).2.2.1] with v hv h using hv.2.2.2.1 t h
  have : IsFiniteMeasure (((cornerLaw z).restrict {v | (t : ℝ≥0∞) < v.1}).map (rest t)) := inferInstance
  refine cyl_ext ?_ ?_ ?_ fun r A hA => ?_
  · refine (ae_map_iff (measurable_rest t).aemeasurable Dead.meas).2 (ae_restrict_of_ae ?_)
    filter_upwards [corner_dead hz] with v hv using Dead.rest hv t
  · have h0 : (((cornerLaw z).restrict {v | (t : ℝ≥0∞) < v.1}).bind fun v => cornerLaw (v.2.val t)) Deadᶜ = 0 := by
      rw [Measure.bind_apply Dead.meas.compl mk.aemeasurable]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hin] with v hv using corner_dead hv
    exact h0
  · rw [Measure.map_apply (measurable_rest t) .univ, Measure.bind_apply .univ mk.aemeasurable, preimage_univ, ← lintegral_one]
    refine lintegral_congr_ae ?_
    filter_upwards [hin] with v hv
    have := (corner_spec hv).1
    exact measure_univ.symm
  · rw [Measure.map_apply (measurable_rest t) (cyl_meas r hA), Measure.restrict_apply (measurable_rest t (cyl_meas r hA)), inter_comm,
      markov_cyl hz t r hA, Measure.bind_apply (cyl_meas r hA) mk.aemeasurable]

end CriticalFK.P1591
