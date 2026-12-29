import CriticalFK.H19Repair
import CriticalFK.P1490Chart
import CriticalFK.P1490Window

/-! P1490: the law of the ordinary sample against a paired sphere, `H19.GapLaw`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1490
open I01 S03 P579 H19

/-- The targeted law is the uniform mixture of `H19.inner` over critical disks. -/
theorem targeted_apply (e : PassageCase) (δ : TargetedDesign) (r P : ℝ) (S : Set TargetedSample) :
    targetedLaw e δ r P S = ∫⁻ p, ∫⁻ D, inner e δ r ⟨p, D⟩ S ∂criticalDisk p
      ∂S20.uniformOn (Finset.Icc ⌈(δ.lower : ℝ)*P⌉₊ ⌊(δ.upper : ℝ)*P⌋₊) := by
  have h : targetedMain δ r P = (S20.uniformOn (Finset.Icc ⌈(δ.lower : ℝ)*P⌉₊ ⌊(δ.upper : ℝ)*P⌋₊)).bind
      fun p => (criticalDisk p).bind fun D => exploreMain δ r ⟨p, D⟩ := rfl
  rw [targetedLaw, Measure.bind_apply .of_discrete (Measurable.of_discrete).aemeasurable, h,
    Measure.lintegral_bind (Measurable.of_discrete).aemeasurable (Measurable.of_discrete).aemeasurable]
  refine lintegral_congr fun p => ?_
  rw [Measure.lintegral_bind (Measurable.of_discrete).aemeasurable (Measurable.of_discrete).aemeasurable]
  refine lintegral_congr fun D => ?_
  rw [H19.inner, Measure.bind_apply .of_discrete (Measurable.of_discrete).aemeasurable]

theorem uniform_integral (s : Finset ℕ) (f : ℕ → ℝ≥0∞) :
    ∫⁻ p, f p ∂S20.uniformOn s = (s.card : ℝ≥0∞)⁻¹ * ∑ p ∈ s, f p := by
  unfold S20.uniformOn
  rw [lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  simp only [lintegral_dirac]

/-- An integral against the ordinary law. -/
theorem ordinary_integral (Q : ℝ) {f : PalmSample → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂ordinaryLaw Q =
      (∫⁻ x, ordinaryWeight Q x ∂palmSource)⁻¹ * ∫⁻ x, ordinaryWeight Q x * f x ∂palmSource := by
  rw [ordinaryLaw, S15.weightedPrototype, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (P514.ordinaryWeight_measurable Q) hf]
  rfl

theorem paired_snd (red : Bool) (e : PassageCase) (δ : TargetedDesign) (r P : ℝ) (S : Set TargetedSample) :
    pairedLaw red e δ r P (Prod.snd ⁻¹' S) =
      ∫⁻ z, inner e δ r (zDisk red z) S ∂ordinaryLaw ((2:ℝ)^(S18.dyadicIndex P)) :=
  paired_apply red e δ r P (measurable_snd .of_discrete)

theorem card_ge {x y : ℝ} (hx : 0 ≤ x) (hxy : 2 ≤ y - x) :
    (y - x) / 2 ≤ ((Finset.Icc ⌈x⌉₊ ⌊y⌋₊).card : ℝ) := by
  have a1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have a2 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one _
  have a3 : ⌈x⌉₊ ≤ ⌊y⌋₊ + 1 := by
    have : (⌈x⌉₊ : ℝ) ≤ (⌊y⌋₊ + 1 : ℕ) := by push_cast; linarith
    exact_mod_cast this
  rw [Nat.card_Icc, Nat.cast_sub a3]
  push_cast; linarith

theorem dyadic_bounds {P : ℝ} (hP : 1 ≤ P) :
    (2:ℝ)^(S18.dyadicIndex P) ≤ P ∧ P < 2 * (2:ℝ)^(S18.dyadicIndex P) := by
  obtain ⟨h1, h2⟩ := P381.dyadicIndex_bounds hP
  have hP0 : 0 < P := by linarith
  constructor
  · rw [← Real.rpow_natCast]; exact (Real.le_logb_iff_rpow_le one_lt_two hP0).1 h1
  · rw [← pow_succ', ← Real.rpow_natCast]
    push_cast
    exact (Real.logb_lt_iff_lt_rpow one_lt_two hP0).1 h2

theorem tendsto_dyadic : Tendsto (fun r : ℝ => (2:ℝ)^(S18.dyadicIndex (unitPerimeter r))) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_dyadicIndex.comp tendsto_unitPerimeter)

/-- Unusual volumes are rare. -/
theorem mid_tail {η : ℝ≥0} (hη : 0 < η) : ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ᶠ p : ℕ in atTop,
    criticalDisk p {D | ¬ Mid a A D} ≤ η := by
  have h2 : (0:ℝ) < η / 2 := by positivity
  obtain ⟨a, ha, h1⟩ := P1782.small_tail h2
  obtain ⟨A, hA, h3⟩ := P1361.disk_tail (ENNReal.ofReal_pos.2 h2)
  refine ⟨a, A, ha, by linarith, h1.mono fun p h1 => ?_⟩
  calc _ ≤ criticalDisk p ({D | v p * diskVolume D < a} ∪ {D | A < v p * diskVolume D}) := by
        refine measure_mono fun D hD => ?_
        by_cases h : a ≤ v p * diskVolume D
        · exact .inr (not_le.1 fun h' => hD ⟨h, h'⟩)
        · exact .inl (not_le.1 h)
    _ ≤ ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) := (measure_union_le _ _).trans (add_le_add h1 (h3 p))
    _ = η := by rw [← ENNReal.ofReal_add h2.le h2.le, add_halves, ENNReal.ofReal_coe_nnreal]

/-- **Third clause.** -/
theorem law_clause (red : Bool) (e : PassageCase) (δ : TargetedDesign) (hδ : δ.Valid) {η : ℝ≥0} (hη : 0 < η) :
    ∃ C : ℝ≥0, ∀ᶠ r : ℝ in atTop, ∀ S : Set TargetedSample,
      targetedLaw e δ r (unitPerimeter r) S ≤
        C * pairedLaw red e δ r (unitPerimeter r) (Prod.snd ⁻¹' S) + η := by
  obtain ⟨a, A, ha, hA, htail⟩ := mid_tail hη
  have hl : (0:ℝ) < δ.lower := by exact_mod_cast hδ.1
  have hu : (δ.lower:ℝ) < δ.upper := by exact_mod_cast hδ.2.1
  obtain ⟨c, hc, hwin⟩ := window_ge (β := 2 * δ.upper) ha hA hl
  obtain ⟨N, hN⟩ := eventually_atTop.1 htail
  set κ : ℝ := δ.upper - δ.lower with hκdef
  have hκ : 0 < κ := by linarith
  refine ⟨(8 / (c * κ)).toNNReal, ?_⟩
  have hP := tendsto_unitPerimeter
  filter_upwards [tendsto_dyadic.eventually hwin, hP.eventually_ge_atTop 1,
    hP.eventually_ge_atTop (2 / κ), hP.eventually_ge_atTop (N / δ.lower)] with r h1 h2 h3 h4 S
  set P := unitPerimeter r
  set Q := (2:ℝ)^(S18.dyadicIndex P) with hQdef
  obtain ⟨q1, q2⟩ := dyadic_bounds h2
  have hQ1 : 1 ≤ Q := one_le_pow₀ one_le_two
  have hQ : 0 < Q := by linarith
  set s := Finset.Icc ⌈(δ.lower : ℝ)*P⌉₊ ⌊(δ.upper : ℝ)*P⌋₊ with hs
  have hmem : ∀ p ∈ s, δ.lower * P ≤ p ∧ p ≤ δ.upper * P := fun p hp => by
    obtain ⟨b1, b2⟩ := Finset.mem_Icc.1 hp
    exact ⟨Nat.ceil_le.1 b1, (Nat.le_floor_iff (mul_nonneg (by linarith) (by linarith))).1 b2⟩
  have hcard : κ * Q / 2 ≤ s.card := by
    have h5 : 2 ≤ δ.upper * P - δ.lower * P := by
      rw [← sub_mul]; rwa [div_le_iff₀ hκ, mul_comm] at h3
    refine le_trans ?_ (card_ge (mul_nonneg hl.le (by linarith)) h5)
    rw [← sub_mul]; gcongr
  have hcard0 : (0:ℝ) < s.card := lt_of_lt_of_le (by positivity) hcard
  have hc0 : (s.card : ℝ≥0∞) ≠ 0 := by
    have : 0 < s.card := by exact_mod_cast hcard0
    exact_mod_cast this.ne'
  let G : S08.Filling → ℝ≥0∞ := fun F => inner e δ r F S
  let I : ℕ → ℝ≥0∞ := fun p => ∫⁻ D, (if Mid a A D then G ⟨p, D⟩ else 0) ∂criticalDisk p
  have hI : ∀ p ∈ s, ∫⁻ D, G ⟨p, D⟩ ∂criticalDisk p ≤ I p + η := by
    intro p hp
    have hNp : N ≤ p := by
      have : (N:ℝ) ≤ p := by
        rw [div_le_iff₀ hl] at h4; linarith [(hmem p hp).1]
      exact_mod_cast this
    calc _ ≤ ∫⁻ D, ((if Mid a A D then G ⟨p, D⟩ else 0) + {D | ¬ Mid a A D}.indicator 1 D) ∂criticalDisk p := by
          refine lintegral_mono fun D => ?_
          by_cases h : Mid a A D
          · simp only [h, ite_true]; exact le_add_right le_rfl
          · have := inner_law e δ r ⟨p, D⟩
            rw [indicator_of_mem (show D ∈ {D | ¬ Mid a A D} from h)]
            exact le_add_left prob_le_one
      _ = I p + criticalDisk p {D | ¬ Mid a A D} := by
          rw [lintegral_add_left .of_discrete, lintegral_indicator_one .of_discrete]
      _ ≤ _ := add_le_add le_rfl (hN p hNp)
  set X := pairedLaw red e δ r P (Prod.snd ⁻¹' S) with hX
  have hpair : ∑ p ∈ s, ENNReal.ofReal (c / Q) * I p ≤ 4 * X := by
    have a1 := h1 red s (fun p hp => ⟨by nlinarith [(hmem p hp).1], by nlinarith [(hmem p hp).2]⟩) G
    refine a1.trans ?_
    have hG : Measurable fun z => G (zDisk red z) := (Measurable.of_discrete (f := G)).comp (zDisk_measurable red)
    have a2 : X = (∫⁻ x, ordinaryWeight Q x ∂palmSource)⁻¹ *
        ∫⁻ x, ordinaryWeight Q x * G (zDisk red x) ∂palmSource := by
      rw [hX, paired_snd, ordinary_integral _ hG]
    have a3 := weight_total hQ1
    rw [a2, ← mul_assoc]
    refine le_trans (le_of_eq (one_mul _).symm) (mul_le_mul_left ?_ _)
    calc (1:ℝ≥0∞) = 4 * 4⁻¹ := (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm
      _ ≤ _ := mul_le_mul_right (ENNReal.inv_le_inv.2 a3) _
  have hsum : ∑ p ∈ s, I p ≤ s.card * (((8 / (c * κ)).toNNReal : ℝ≥0∞) * X) := by
    calc ∑ p ∈ s, I p = ENNReal.ofReal (Q / c) * ∑ p ∈ s, ENNReal.ofReal (c / Q) * I p := by
          rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          rw [show Q / c * (c / Q) = 1 by field_simp, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Q / c) * (4 * X) := mul_le_mul_right hpair _
      _ = ENNReal.ofReal (κ * Q / 2 * (8 / (c * κ))) * X := by
          rw [← mul_assoc, show (4:ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp; norm_num
      _ ≤ _ := by
          rw [← mul_assoc]
          refine mul_le_mul_left ?_ _
          rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcard) _
  rw [targeted_apply, uniform_integral]
  calc (s.card : ℝ≥0∞)⁻¹ * ∑ p ∈ s, ∫⁻ D, inner e δ r ⟨p, D⟩ S ∂criticalDisk p
      ≤ (s.card : ℝ≥0∞)⁻¹ * ∑ p ∈ s, (I p + η) := mul_le_mul_right (Finset.sum_le_sum hI) _
    _ = (s.card : ℝ≥0∞)⁻¹ * ∑ p ∈ s, I p + η := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, ← mul_assoc,
          ENNReal.inv_mul_cancel hc0 (ENNReal.natCast_ne_top _), one_mul]
    _ ≤ _ := by
        refine add_le_add ?_ le_rfl
        refine (mul_le_mul_right hsum _).trans (le_of_eq ?_)
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 (ENNReal.natCast_ne_top _), one_mul]

/-- The ordinary weight has mass bounded below. -/
theorem weight_floor : ∃ c : ℝ, 0 < c ∧ ∀ᶠ Q : ℝ in atTop,
    ENNReal.ofReal c ≤ ∫⁻ x, ordinaryWeight Q x ∂palmSource := by
  obtain ⟨a, A, ha, hA, hmid⟩ := P1782.middle
  obtain ⟨c, hc, hwin⟩ := window_ge (β := 2) ha hA one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 hmid
  refine ⟨c / 4, by positivity, ?_⟩
  filter_upwards [hwin, eventually_ge_atTop 2, eventually_ge_atTop (N:ℝ)] with Q h1 h2 h3
  have hQ : 0 < Q := by linarith
  set s := Finset.Icc ⌈Q⌉₊ ⌊2 * Q⌋₊ with hs
  have hmem : ∀ p ∈ s, Q ≤ p ∧ p ≤ 2 * Q := fun p hp => by
    obtain ⟨b1, b2⟩ := Finset.mem_Icc.1 hp
    exact ⟨Nat.ceil_le.1 b1, (Nat.le_floor_iff (by linarith)).1 b2⟩
  have hcard : Q / 2 ≤ s.card := by
    refine le_trans (le_of_eq (by ring)) (card_ge (x := Q) (y := 2 * Q) hQ.le (by linarith))
  have h4 := h1 false s (fun p hp => by rw [one_mul]; exact hmem p hp) fun _ => 1
  simp only [mul_one] at h4
  refine le_trans ?_ h4
  calc ENNReal.ofReal (c / 4) ≤ ENNReal.ofReal (s.card * (c / Q * (1/2))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc c / 4 = Q / 2 * (c / Q * (1/2)) := by field_simp; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ p ∈ s, ENNReal.ofReal (c / Q * (1/2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_right ?_ _
        have : ∫⁻ D, (if Mid a A D then 1 else 0) ∂criticalDisk p = criticalDisk p {D | Mid a A D} := by
          rw [← lintegral_indicator_one .of_discrete]; rfl
        rw [this]
        exact hN p (by exact_mod_cast h3.trans (hmem p hp).1)

theorem blue_measurable (T : Set ℕ) : MeasurableSet {x : PalmSample | palmBlue x ∈ T} := by
  have h := free_measurable fun k M t => if palmBlue (sam k M t (ST1.cornerMarks _)) ∈ T then 1 else 0
  have e : {x : PalmSample | palmBlue x ∈ T} =
      free (fun k M t => if palmBlue (sam k M t (ST1.cornerMarks _)) ∈ T then 1 else 0) ⁻¹' {1} := by
    ext x
    change palmBlue x ∈ T ↔ (if palmBlue x ∈ T then (1:ℝ≥0∞) else 0) = 1
    split_ifs with h <;> simp [h]
  rw [e]; exact h (measurableSet_singleton _)

/-- The perimeters 0 and 1. -/
def few : Set ℕ := {k | k ≤ 1}

theorem mem_few {k : ℕ} : k ∈ few ↔ k ≤ 1 := Iff.rfl

/-- Small perimeters are rare in the ordinary law. -/
theorem small_blue : Tendsto (fun Q : ℝ => ordinaryLaw Q {x | palmBlue x ∈ few}) atTop (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := weight_floor
  have hlim : Tendsto (fun Q : ℝ => (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal (4 / Q)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun Q : ℝ => ENNReal.ofReal (4 / Q)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 4
      simpa [div_eq_mul_inv] using ENNReal.tendsto_ofReal this
    simpa using ENNReal.Tendsto.const_mul h1 (.inr (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne'))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (.of_forall fun _ => zero_le) ?_
  filter_upwards [h, eventually_gt_atTop 0] with Q h1 hQ
  have hf : Measurable fun x : PalmSample => if palmBlue x ∈ few then (1:ℝ≥0∞) else 0 :=
    Measurable.ite (blue_measurable _) measurable_const measurable_const
  have e : ordinaryLaw Q {x | palmBlue x ∈ few} =
      ∫⁻ x, (if palmBlue x ∈ few then 1 else 0) ∂ordinaryLaw Q := by
    rw [← lintegral_indicator_one (blue_measurable _)]; rfl
  rw [e, ordinary_integral Q hf]
  refine mul_le_mul' (ENNReal.inv_le_inv.2 h1) ((weight_le few).trans ?_)
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk => ite_eq_right (by simp [mem_few] at hk ⊢; omega)]
  have hd : ∀ k, ENNReal.ofReal (perimeterDensity Q k) ≤ ENNReal.ofReal (1 / Q) := fun k => by
    refine ENNReal.ofReal_le_ofReal ((P659.density_bound hQ k).trans ?_)
    refine div_le_div_of_nonneg_right (Real.exp_le_one_iff.2 ?_) hQ.le
    rw [neg_div]; have : 0 ≤ (k:ℝ) / Q := by positivity
    linarith
  calc _ ≤ ∑ _k ∈ Finset.range 2, ENNReal.ofReal (1 / Q) * 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs
        · exact mul_le_mul_left (hd k) _
        · exact bot_le
    _ = ENNReal.ofReal (4 / Q) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,
          show ((2:ℕ):ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

theorem ordinary_support (Q : ℝ) : ordinaryLaw Q {z | palmWeight Q z = 0} = 0 := by
  have : ∀ᵐ z ∂ordinaryLaw Q, palmWeight Q z ≠ 0 := by
    apply Measure.ae_smul_measure
    apply (ae_withDensity_iff (P514.ordinaryWeight_measurable Q)).mpr
    exact Eventually.of_forall fun z hz h => hz (le_antisymm ((P514.ordinaryWeight_le Q z).trans h.le) bot_le)
  simpa [ae_iff] using this

/-- Off the small perimeters the disk has a boundary of either colour, and the chart exists. -/
theorem chart_of (red : Bool) {Q : ℝ} {z : PalmSample} {y : TargetedSample} (hz : palmWeight Q z ≠ 0)
    (hb : palmBlue z ∉ few) (hy : y.main = zDisk red z) :
    ∃ J h, Coloured.joinedAt red y.main.2 = some J ∧ ChartFor red z y J h := by
  obtain ⟨h1, h2, h3⟩ := P659.weight_support hz
  obtain ⟨q, hq⟩ := P505.embeddedCut_exists P505.ring_law (markedLoop z) h1
  have e : zDisk red z = (cutSide red q).filling := by unfold zDisk; rw [hq]; rfl
  refine chart red z h1 hq y (hy.trans e) ?_
  have e1 := P659.readCode_perimeters P505.ring_law hz
  rw [hy, zDisk_code red hz]
  cases red
  · change 0 < (P659.readCode z).1.1
    rw [e1]; exact h2
  · change 0 < (P659.readCode z).1.2
    rw [e1]
    change 0 < palmRed z
    by_contra h0
    have h0 : palmRed z = 0 := by omega
    have hb : 2 ≤ palmBlue z := by simp [mem_few] at hb; omega
    have hb' : (1:ℝ) < palmBlue z := by exact_mod_cast (by omega : 1 < palmBlue z)
    unfold centralWindow at h3
    rw [h0, Nat.cast_zero, zero_sub, abs_neg, abs_of_pos (by linarith)] at h3
    have := Real.rpow_lt_rpow_of_exponent_lt hb' (show (3/4:ℝ) < 1 by norm_num)
    rw [Real.rpow_one] at this
    linarith

/-- **Second clause.** -/
theorem chart_clause (red : Bool) (e : PassageCase) (δ : TargetedDesign) {κ : ℝ≥0} (hκ : 0 < κ) :
    ∀ᶠ r : ℝ in atTop, pairedLaw red e δ r (unitPerimeter r)
      {w | ¬ ∃ J h, Coloured.joinedAt red w.2.main.2 = some J ∧ ChartFor red w.1 w.2 J h} ≤ κ := by
  have hκ' : (0:ℝ≥0∞) < κ := by exact_mod_cast hκ
  filter_upwards [(small_blue.comp tendsto_dyadic).eventually (ge_mem_nhds hκ')] with r hr
  set P := unitPerimeter r
  set Q := (2:ℝ)^(S18.dyadicIndex P) with hQ
  set E : Set (PalmSample × TargetedSample) := {w | w.2.main ≠ zDisk red w.1} with hE
  have hEm : MeasurableSet E := by
    have h1 : Measurable fun w : PalmSample × TargetedSample => (w.2.main, zDisk red w.1) :=
      ((Measurable.of_discrete (f := TargetedSample.main)).comp measurable_snd).prodMk
        ((zDisk_measurable red).comp measurable_fst)
    exact h1 (MeasurableSet.of_discrete (s := {p : S08.Filling × S08.Filling | p.1 ≠ p.2}))
  have hE0 : pairedLaw red e δ r P E = 0 := by
    rw [paired_apply red e δ r P hEm]
    refine (lintegral_congr fun z => ?_).trans lintegral_zero
    have := inner_law e δ r (zDisk red z)
    exact (prob_compl_eq_zero_iff .of_discrete).2 (inner_main e δ r (zDisk red z))
  have hsub : {w : PalmSample × TargetedSample |
      ¬ ∃ J h, Coloured.joinedAt red w.2.main.2 = some J ∧ ChartFor red w.1 w.2 J h} ⊆
      (Prod.fst ⁻¹' {z | palmWeight Q z = 0} ∪ Prod.fst ⁻¹' {z | palmBlue z ∈ few}) ∪ E := by
    intro w hw
    by_contra h
    simp only [mem_union, not_or] at h
    exact hw (chart_of red h.1.1 h.1.2 (not_not.1 h.2))
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ 0 + κ + 0 := by
        refine add_le_add (add_le_add ?_ ((paired_fst red e δ r P _).trans hr)) hE0.le
        exact (paired_fst red e δ r P _).trans (ordinary_support Q).le
    _ = κ := by simp

/-- **The law of the ordinary sample against a paired sphere.** -/
theorem GapLaw_of : CriticalFK.H19.GapLaw := fun red _ e δ _ hδ =>
  ⟨paired_fst red e δ, fun _ hκ => chart_clause red e δ hκ, fun _ hη => law_clause red e δ hδ hη⟩

end CriticalFK.P1490

#print axioms CriticalFK.P1490.GapLaw_of
#print axioms CriticalFK.H19.GapLaw
