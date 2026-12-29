import CriticalFK.S04Statements4

/-! P127: uniform absolute continuity of the tilted laws near the critical parameter, for ONE left end of the
parameter interval; the tail of the perimeter. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P127
open CriticalFK.S04

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A positive variable is rarely small. -/
theorem small_set [IsFiniteMeasure P] {Z : Ω → ℝ≥0∞} (mZ : Measurable Z) (h : ∀ᵐ ω ∂P, 0 < Z ω) {θ : ℝ} (hθ : 0 < θ) :
    ∃ x : ℝ, 0 < x ∧ P {ω | Z ω < ENNReal.ofReal x} ≤ ENNReal.ofReal θ := by
  let A : ℕ → Set Ω := fun n => {ω | Z ω < ENNReal.ofReal (1 / ((n : ℝ) + 1))}
  have hA : Antitone A := fun m n hmn ω hω =>
    lt_of_lt_of_le (show Z ω < _ from hω) (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by gcongr)))
  have h0 : P (⋂ n, A n) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) h
    intro hz
    have hz : 0 < Z ω := hz
    obtain ⟨b, hb, hbz⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < b from by exact_mod_cast hb)
    have h1 : Z ω < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := mem_iInter.1 hω n
    refine lt_irrefl _ (h1.trans_le ((ENNReal.ofReal_le_ofReal hn.le).trans ?_))
    rw [ENNReal.ofReal_coe_nnreal]; exact hbz.le
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun n => (measurableSet_lt mZ measurable_const).nullMeasurableSet) hA ⟨0, measure_ne_top _ _⟩
  rw [h0] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hθ))).exists
  exact ⟨_, by positivity, hn⟩

theorem pow_split {a q : ℝ} (ha : 0 ≤ a) (haq : 2 * a ≤ q) (x : ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    x ^ a ≤ (1 + ENNReal.ofReal t) + x ^ q * (ENNReal.ofReal t)⁻¹ := by
  have t0 := (ENNReal.ofReal_pos.2 ht).ne'
  have tt : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 : x ^ a ≤ 1 + x ^ (q / 2) := by
    rcases le_total x 1 with h | h
    · exact (ENNReal.rpow_le_one h ha).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le h (by linarith)).trans le_add_self
  have h2 : x ^ (q / 2) ≤ ENNReal.ofReal t + x ^ q * (ENNReal.ofReal t)⁻¹ := by
    rcases le_total (x ^ (q / 2)) (ENNReal.ofReal t) with h | h
    · exact h.trans le_self_add
    · refine le_trans ?_ le_add_self
      rw [show q = q / 2 + q / 2 by ring, ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith), show q / 2 + q / 2 = q by ring, mul_assoc]
      refine le_trans (le_of_eq (mul_one _).symm) (mul_le_mul_right ?_ _)
      rw [← ENNReal.mul_inv_cancel t0 tt]
      exact mul_le_mul_left h _
  rw [add_assoc]
  exact h1.trans (add_le_add le_rfl h2)

theorem set_pow_le {V : Ω → ℝ≥0∞} {a q : ℝ} (ha : 0 ≤ a) (haq : 2 * a ≤ q) {C : ℝ≥0∞} (hC : ∫⁻ ω, V ω ^ q ∂P ≤ C)
    (E : Set Ω) {t : ℝ} (ht : 0 < t) :
    ∫⁻ ω in E, V ω ^ a ∂P ≤ (1 + ENNReal.ofReal t) * P E + C * (ENNReal.ofReal t)⁻¹ := by
  refine (lintegral_mono fun ω => pow_split ha haq (V ω) ht).trans ?_
  rw [lintegral_add_left measurable_const, setLIntegral_const,
    lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 ht).ne')]
  exact add_le_add le_rfl (mul_le_mul_left ((setLIntegral_le_lintegral _ _).trans hC) _)

theorem moment_ge {V : Ω → ℝ≥0∞} (mV : Measurable V) {a v : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hv : 0 < v) (hv1 : v ≤ 1)
    (hP : 1 / 2 ≤ P {ω | ENNReal.ofReal v ≤ V ω}) : ENNReal.ofReal v * (1 / 2) ≤ ∫⁻ ω, V ω ^ a ∂P := by
  refine le_trans ?_ (mul_meas_ge_le_lintegral₀ (mV.pow_const a).aemeasurable (ENNReal.ofReal v))
  refine mul_le_mul_right (hP.trans (measure_mono fun ω hω => ?_)) _
  have h1 : ENNReal.ofReal v ≤ ENNReal.ofReal v ^ a := by
    conv_lhs => rw [← ENNReal.rpow_one (ENNReal.ofReal v)]
    exact ENNReal.rpow_le_rpow_of_exponent_ge (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hv1) ha1
  exact h1.trans (ENNReal.rpow_le_rpow hω ha)

theorem below_of_eventually {p : ℝ → Prop} (h : ∀ᶠ γ in 𝓝[<] (2 : ℝ), p γ) (a : ℝ) (ha : a < 2) :
    ∃ γ₁ ∈ Ioo a 2, ∀ γ ∈ Ioo γ₁ 2, p γ := by
  obtain ⟨l, hl, hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 h
  have h1 : max a l < 2 := max_lt ha hl
  obtain ⟨m, hm1, hm2⟩ := exists_between h1
  exact ⟨m, ⟨(le_max_left _ _).trans_lt hm1, hm2⟩, fun γ hγ => hs ⟨(le_max_right _ _).trans_lt (hm1.trans hγ.1), hγ.2⟩⟩

theorem exponent_lim : Tendsto exponent (𝓝[<] (2 : ℝ)) (𝓝 0) := by
  have h : ContinuousAt (fun γ : ℝ => 2 * ((2 / γ + γ / 2) - γ) / γ) 2 := by
    have : (2 : ℝ) ≠ 0 := two_ne_zero
    fun_prop (disch := assumption)
  have h2 := h.tendsto
  norm_num at h2
  exact h2.mono_left nhdsWithin_le_nhds

theorem shapeLaw_ac (γ : ℝ) : shapeLaw γ ≪ stripNoiseLaw := by
  unfold shapeLaw diskTilt
  split_ifs
  · exact Measure.AbsolutelyContinuous.rfl
  · exact withDensity_absolutelyContinuous _ _

theorem prob_half [IsProbabilityMeasure P] {V W : Ω → ℝ≥0∞} {v : ℝ} (h1 : P {ω | W ω < ENNReal.ofReal (2 * v)} ≤ ENNReal.ofReal (1 / 4))
    (hW : ∀ᵐ ω ∂P, W ω < ⊤) (h2 : P {ω | v < |(V ω).toReal - (W ω).toReal|} ≤ ENNReal.ofReal (1 / 4)) :
    1 / 2 ≤ P {ω | ENNReal.ofReal v ≤ V ω} := by
  have hs : ∀ᵐ ω ∂P, ω ∈ (univ : Set Ω) → ω ∈ {ω | ENNReal.ofReal v ≤ V ω} ∪ ({ω | W ω < ENNReal.ofReal (2 * v)} ∪ {ω | v < |(V ω).toReal - (W ω).toReal|}) := by
    filter_upwards [hW] with ω hω _
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc
    obtain ⟨c1, c2, c3⟩ := hc
    refine c1 (ENNReal.ofReal_le_of_le_toReal ?_)
    have := (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 c2
    linarith [neg_le_of_abs_le c3]
  have h3 := measure_mono_ae hs
  rw [measure_univ] at h3
  have h4 := h3.trans ((measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add h1 h2))))
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at h4
  have e : ENNReal.ofReal (1 / 4 + 1 / 4) = 1 / 2 := by
    rw [show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by norm_num, ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [e] at h4
  have h5 : (1 : ℝ≥0∞) - 1 / 2 ≤ P {ω | ENNReal.ofReal v ≤ V ω} := tsub_le_iff_right.2 h4
  rwa [one_div, ENNReal.one_sub_inv_two, ← one_div] at h5

/-- One left end `γ₁` for all errors. -/
theorem tilt_uniform (h : U4_2_untilted_limit) (a₀ : ℝ) (ha₀ : a₀ < 2) : ∃ γ₁ ∈ Ioo a₀ 2, Subcritical γ₁ ∧
    (∀ η > 0, ∃ θ > 0, ∀ γ ∈ Ioc γ₁ 2, ∀ E : Set StripNoise, stripNoiseLaw E ≤ ENNReal.ofReal θ → shapeLaw γ E ≤ ENNReal.ofReal η) ∧
    ∀ η > 0, ∃ K > 0, ∀ γ ∈ Ioc γ₁ 2, stripNoiseLaw {ω | ENNReal.ofReal K ≤ shapePerimeter γ ω} ≤ ENNReal.ofReal η := by
  have : IsProbabilityMeasure stripNoiseLaw := by unfold stripNoiseLaw; infer_instance
  obtain ⟨-, hm, -, -, -, hV, ⟨q, γq, hq, hγq, C, hCt, hC, -⟩, -⟩ := h
  have mV : ∀ γ, Subcritical γ ∨ γ = 2 → Measurable (shapePerimeter γ) := fun γ hγ => (Measure.measurable_coe MeasurableSet.univ).comp (hm γ hγ).2.1
  have hV2 := (hm 2 (Or.inr rfl)).2.2
  obtain ⟨x, hx, hx2⟩ := small_set (mV 2 (Or.inr rfl)) (hV2.mono fun ω h => h.2.2.1) (θ := 1 / 4) (by norm_num)
  set v : ℝ := min (x / 2) 1 with hv
  have hv0 : 0 < v := lt_min (by positivity) one_pos
  have hvx : 2 * v ≤ x := by have := min_le_left (x / 2) 1; linarith
  have e1 : ∀ᶠ γ in 𝓝[<] (2 : ℝ), stripNoiseLaw {ω | v < |(shapePerimeter γ ω).toReal - (shapePerimeter 2 ω).toReal|} ≤ ENNReal.ofReal (1 / 4) :=
    (hV v hv0).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 (by norm_num)))
  have e2 : ∀ᶠ γ in 𝓝[<] (2 : ℝ), exponent γ < min (q / 2) 1 := exponent_lim.eventually (gt_mem_nhds (lt_min (by positivity) one_pos))
  obtain ⟨γ₁, hγ₁, hnear⟩ := below_of_eventually (e1.and e2) (max a₀ γq) (max_lt ha₀ hγq.2)
  have hsub : Subcritical γ₁ := ⟨hγq.1.trans ((le_max_right _ _).trans_lt hγ₁.1), hγ₁.2⟩
  have hpos : ∀ γ ∈ Ioo γ₁ (2 : ℝ), 0 < γ := fun γ hγ => (Real.sqrt_nonneg _).trans_lt (hsub.1.trans hγ.1)
  have hCV : ∀ γ ∈ Ioc γ₁ (2 : ℝ), ∫⁻ ω, shapePerimeter γ ω ^ q ∂stripNoiseLaw ≤ C := fun γ hγ =>
    (lintegral_mono fun ω => le_add_self).trans (hC γ ⟨(le_max_right _ _).trans_lt (hγ₁.1.trans hγ.1), hγ.2⟩)
  have hS : ∀ γ ∈ Ioc γ₁ (2 : ℝ), Subcritical γ ∨ γ = 2 := fun γ hγ => (lt_or_eq_of_le hγ.2).imp (fun h => ⟨hsub.1.trans hγ.1, h⟩) id
  refine ⟨γ₁, ⟨(le_max_left _ _).trans_lt hγ₁.1, hγ₁.2⟩, hsub, fun η hη => ?_, fun η hη => ?_⟩
  · -- the tilt
    have hCr : C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hCt.ne).symm
    set c := C.toReal with hc
    have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
    set t : ℝ := 4 * (c + 1) / (v * η) with ht
    have ht0 : 0 < t := by positivity
    refine ⟨min η (v * η / (4 * (1 + t))), lt_min hη (by positivity), fun γ hγ E hE => ?_⟩
    rcases lt_or_eq_of_le hγ.2 with h2 | h2
    · obtain ⟨n1, n2⟩ := hnear γ ⟨hγ.1, h2⟩
      have hγ0 := hpos γ ⟨hγ.1, h2⟩
      have hexp : 0 ≤ exponent γ := by
        have e : drift γ = 2 / γ + γ / 2 - γ := rfl
        have : 1 ≤ 2 / γ := by rw [le_div_iff₀ hγ0]; linarith
        unfold exponent; rw [e]
        exact div_nonneg (by linarith) hγ0.le
      have hm1 := moment_ge (mV γ (hS γ hγ)) hexp (n2.le.trans (min_le_right _ _)) hv0 (min_le_right _ _)
        (prob_half ((measure_mono fun ω hω => lt_of_lt_of_le (show shapePerimeter 2 ω < _ from hω) (ENNReal.ofReal_le_ofReal hvx)).trans hx2) (hV2.mono fun ω h => h.2.2.2) n1)
      have hp : ∀ ω, perimeterPower γ ω = shapePerimeter γ ω ^ exponent γ := fun ω => by
        unfold perimeterPower initialPerimeter shapePerimeter stripLengthInitial; rw [ite_eq_right h2.ne]
      have hE' : shapeLaw γ E = (∫⁻ ω in E, shapePerimeter γ ω ^ exponent γ ∂stripNoiseLaw) * (∫⁻ ω, shapePerimeter γ ω ^ exponent γ ∂stripNoiseLaw)⁻¹ := by
        have m0 : (∫⁻ ω, shapePerimeter γ ω ^ exponent γ ∂stripNoiseLaw)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ne_of_gt (lt_of_lt_of_le
          (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hv0).ne' (by simp)) hm1))
        unfold shapeLaw diskTilt perimeterMoment
        rw [ite_eq_right h2.ne, withDensity_apply' _ E]
        simp only [hp, div_eq_mul_inv]
        rw [lintegral_mul_const' _ _ m0]
      rw [hE']
      have b1 := set_pow_le hexp (by linarith [n2.trans_le (min_le_left (q / 2) 1)] : 2 * exponent γ ≤ q) (hCV γ hγ) E ht0
      have b2 : (1 + ENNReal.ofReal t) * stripNoiseLaw E + C * (ENNReal.ofReal t)⁻¹ ≤ ENNReal.ofReal (v * η / 2) := by
        rw [hCr, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one ht0.le, ← ENNReal.ofReal_inv_of_pos ht0, ← ENNReal.ofReal_mul hc0]
        refine (add_le_add (mul_le_mul_right (hE.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) _) le_rfl).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have k1 : (1 + t) * (v * η / (4 * (1 + t))) = v * η / 4 := by field_simp
        have k2 : c * t⁻¹ ≤ v * η / 4 := by
          rw [ht, inv_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [mul_pos hv0 hη]
        rw [k1]; linarith
      have b3 : (∫⁻ ω, shapePerimeter γ ω ^ exponent γ ∂stripNoiseLaw)⁻¹ ≤ ENNReal.ofReal (2 / v) := by
        refine (ENNReal.inv_le_inv.2 hm1).trans (le_of_eq ?_)
        rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by rw [ENNReal.ofReal_div_of_pos two_pos]; simp, ← ENNReal.ofReal_mul hv0.le,
          ← ENNReal.ofReal_inv_of_pos (by positivity)]
        congr 1; field_simp
      refine (mul_le_mul' (b1.trans b2) b3).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      field_simp
    · subst h2
      rw [show shapeLaw 2 = stripNoiseLaw from ite_eq_left rfl]
      exact hE.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  · -- the tail
    set c := C.toReal with hc
    have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
    have hCr : C = ENNReal.ofReal c := (ENNReal.ofReal_toReal hCt.ne).symm
    refine ⟨((c + 1) / η) ^ (1 / q), by positivity, fun γ hγ => ?_⟩
    have hb : 0 < (c + 1) / η := by positivity
    have hK : ENNReal.ofReal (((c + 1) / η) ^ (1 / q)) ^ q = ENNReal.ofReal ((c + 1) / η) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, ← Real.rpow_mul hb.le, one_div_mul_cancel hq.ne', Real.rpow_one]
    have hs : {ω | ENNReal.ofReal (((c + 1) / η) ^ (1 / q)) ≤ shapePerimeter γ ω} ⊆ {ω | ENNReal.ofReal ((c + 1) / η) ≤ shapePerimeter γ ω ^ q} := fun ω hω => by
      show ENNReal.ofReal ((c + 1) / η) ≤ shapePerimeter γ ω ^ q
      rw [← hK]; exact ENNReal.rpow_le_rpow hω hq.le
    refine (measure_mono hs).trans ((meas_ge_le_lintegral_div ((mV γ (hS γ hγ)).pow_const q).aemeasurable (ENNReal.ofReal_pos.2 hb).ne'
      ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right (hCV γ hγ) _).trans ?_))
    rw [hCr, ← ENNReal.ofReal_div_of_pos hb]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

end CriticalFK.P127
