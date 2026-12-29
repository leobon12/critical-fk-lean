import CriticalFK.P283Median
import CriticalFK.P283Weight
import CriticalFK.P285State
import CriticalFK.P99Affine
import CriticalFK.P283Disc

/-! P283: the canonical state of a bead as a function of the sample; it converges when the two measures on the disk converge. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P283
open CriticalFK.S41
open CriticalFK.S04 (compactify stripBoundary finiteVersion cayley boundaryScale StripNoise StripField)

theorem disc_hl (γ c : ℝ) (ω : StripNoise) : disc γ (hl c γ ω) = ENNReal.ofReal (boundaryScale γ) • dB γ c ω := by
  unfold disc lenM S04.halfLength
  rw [Measure.map_smul _ meas_bdm.aemeasurable]
  rfl

/-- The strip length through the line. -/
theorem strip_len (γ : ℝ) (g : StripField) :
    (S04.stripLength γ g).map compactify = disc γ (chg γ hWin Complex.log g) := by
  have e : S04.stripLengthInitial γ g = (S04.boundaryInitial γ {0}ᶜ (chg γ hWin Complex.log g)).map stripBoundary := by
    by_cases h : γ = 2
    · subst h
      rw [S04.stripLengthInitial, ite_eq_left rfl, initial_two]; rfl
    · rw [S04.stripLengthInitial, ite_eq_right h, initial_lt h, S04.stripBoundaryBelow, S04.stripRawBoundary, S04.boundaryBelow,
        Measure.map_smul _ P90.measurable_stripBoundary.aemeasurable, S04C1.qLen_eq]
  rw [S04.stripLength, e, disc, lenM, S04.halfLength, Measure.map_smul _ meas_bdm.aemeasurable,
    Measure.map_smul _ P98.measurable_compactify.aemeasurable, Measure.map_map P98.measurable_compactify P90.measurable_stripBoundary]
  rfl

theorem disc_dil {γ : ℝ} {h : HField} (H : EGood γ h) {r : ℝ} (hr : 0 < r) :
    disc γ (chg γ hWin (mulChart (r : ℂ)) h) = (disc γ h).map (turn r⁻¹) := by
  have hri := inv_pos.2 hr
  have h1 : lenM γ (chg γ hWin (mulChart (r : ℂ)) h) = (lenM γ h).map fun x => r⁻¹ * x := by
    unfold lenM S04.halfLength
    rw [initial_dil H hr, Measure.map_smul _ (measurable_const_mul _).aemeasurable]
  have h0 : ∀ᵐ x ∂lenM γ h, x ≠ 0 := by rw [ae_iff]; simpa using P285.lenM_zero γ h
  rw [disc, h1, disc, Measure.map_map meas_bdm (measurable_const_mul _), Measure.map_map (turn_cont hri).measurable meas_bdm]
  refine Measure.map_congr (h0.mono fun x hx => ?_)
  show compactify (stripBoundary (r⁻¹ * x)) = turn r⁻¹ (compactify (stripBoundary x))
  rw [P98.compactify_boundary hx, P98.compactify_boundary (mul_ne_zero hri.ne' hx), turn_cayley hri (by simp)]
  push_cast; rfl

theorem area_dil {γ : ℝ} (hγ : γ ≤ 2) {g : StripField} (H : AGood γ g) {r : ℝ} (hr : 0 < r) :
    (S04.stripArea γ (chg γ quantumStrip (slide (Real.log r)) g)).map compactify =
      ((S04.stripArea γ g).map compactify).map (turn r⁻¹) := by
  have hri := inv_pos.2 hr
  have h0 : ∀ᵐ z ∂S04.stripArea γ g, z ∈ points quantumStrip := by rw [ae_iff]; exact P98.area_off γ g hγ
  have hm : Measurable fun z : ℂ => z - (Real.log r : ℝ) := measurable_id.sub_const _
  rw [area_slide H, Measure.map_map P98.measurable_compactify hm, Measure.map_map (turn_cont hri).measurable P98.measurable_compactify]
  refine Measure.map_congr (h0.mono fun z hz => ?_)
  show S04.cayley (Complex.exp (z - (Real.log r : ℝ))) = turn r⁻¹ (S04.cayley (Complex.exp z))
  rw [turn_cayley hri (P98.exp_im_pos hz).le, Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hr, div_eq_inv_mul]
  push_cast; rfl

theorem fv_smul {b : ℝ} (hb : 0 < b) (μ : Measure ℂ) : finiteVersion (ENNReal.ofReal b • μ) = b.toNNReal • finiteVersion μ :=
  P99.finiteVersion_smul hb μ

/-- What is known of one sample. -/
structure Fine (γ c : ℝ) (ω : StripNoise) : Prop where
  chart : chg γ quantumStrip Complex.exp (hl c γ ω) = st c ω
  back : chg γ hWin Complex.log (st c ω) = hl c γ ω
  area : AGood γ (st c ω)
  edge : EGood γ (hl c γ ω)
  len : P285.Good γ (hl c γ ω)
  finA : dA γ c ω univ < ⊤
  finB : dB γ c ω univ < ⊤

/-- **The canonical state.** -/
theorem state_eq {γ c : ℝ} (hγ : γ ≤ 2) {ω : StripNoise} (F : Fine γ c ω) :
    state γ (hl c γ ω) = (chg γ quantumStrip Complex.exp (chg γ hWin (mulChart (medianRadius γ (hl c γ ω) : ℂ)) (hl c γ ω)),
      finiteVersion ((dA γ c ω).map (turn (medianRadius γ (hl c γ ω))⁻¹)),
      finiteVersion ((disc γ (hl c γ ω)).map (turn (medianRadius γ (hl c γ ω))⁻¹))) := by
  have hr := P285.med_pos F.len
  have h1 : chg γ quantumStrip Complex.exp (chg γ hWin (mulChart (medianRadius γ (hl c γ ω) : ℂ)) (hl c γ ω)) =
      chg γ quantumStrip (slide (Real.log (medianRadius γ (hl c γ ω)))) (st c ω) := by rw [strip_dil γ hr, F.chart]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show finiteVersion ((S04.stripArea γ (chg γ quantumStrip Complex.exp (canon γ (hl c γ ω)))).map compactify) = _
    unfold canon
    rw [h1, area_dil hγ F.area hr]
    rfl
  · show finiteVersion ((S04.stripLength γ (chg γ quantumStrip Complex.exp (canon γ (hl c γ ω)))).map compactify) = _
    rw [strip_len, show chg γ hWin Complex.log (chg γ quantumStrip Complex.exp (canon γ (hl c γ ω))) = canon γ (hl c γ ω) from
      S06P9.ofStrip_toStrip γ _, canon, disc_dil F.edge hr]

/-! ## Convergence -/

theorem st_eval {ω : StripNoise} (hω : ∀ a, Continuous (hat 2 a ω.1)) (c : ℝ) (φ : Test quantumStrip) :
    st c ω φ = S03F1.comp quantumStrip Complex.exp ω.2 φ + ∫ z, hat 2 c ω.1 z.re * φ z := by
  show S03F1.comp quantumStrip Complex.exp ω.2 φ + regular quantumStrip _ φ = _
  rw [S06O2.regular_eval (m := fun z : ℂ => hat 2 c ω.1 z.re) ((hω _).comp Complex.continuous_re).continuousOn]

theorem st_conv {ω : StripNoise} (hω : ∀ a, Continuous (hat 2 a ω.1)) {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) :
    P99.Conv (fun n => st (c n) ω) (st c₀ ω) := by
  intro φ
  simp only [st_eval hω]
  refine tendsto_const_nhds.add ?_
  have hi : ∀ a, Integrable fun z : ℂ => hat 2 a ω.1 z.re * φ z := fun a =>
    S06O2.int_cont_mul ((hω a).comp Complex.continuous_re).continuousOn φ
  have hr : Integrable fun z : ℂ => |z.re| * |φ z| := by
    refine (S06O2.int_cont_mul (m := fun z : ℂ => z.re) Complex.continuous_re.continuousOn φ).abs.congr
      (ae_of_all _ fun z => ?_)
    show |z.re * φ z| = |z.re| * |φ z|
    rw [abs_mul]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun n => |c n - c₀| * ∫ z : ℂ, |z.re| * |φ z|) atTop (𝓝 0) := by
    simpa using ((hc.sub_const c₀).abs).mul_const (∫ z : ℂ, |z.re| * |φ z|)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hz
  rw [← integral_sub (hi _) (hi _), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hr.const_mul _) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hat_lip2 _ _ _ _) (abs_nonneg _)

variable {u c : ℕ → ℝ} {c₀ : ℝ} {ω : StripNoise}

/-- **The canonical state converges.** -/
theorem state_tendsto (hu : Tendsto u atTop (𝓝 2)) (hu2 : ∀ n, u n ≤ 2) (hc : Tendsto c atTop (𝓝 c₀))
    (hb : ∀ n, 0 < boundaryScale (u n)) (hb₀ : 0 < boundaryScale 2)
    (hbt : Tendsto (fun n => boundaryScale (u n)) atTop (𝓝 (boundaryScale 2)))
    (hω : ∀ a, Continuous (hat 2 a ω.1)) (F : ∀ n, Fine (u n) (c n) ω) (F₀ : Fine 2 c₀ ω)
    (hA : Tendsto (fun n => finiteVersion (dA (u n) (c n) ω)) atTop (𝓝 (finiteVersion (dA 2 c₀ ω))))
    (hB : Tendsto (fun n => finiteVersion (dB (u n) (c n) ω)) atTop (𝓝 (finiteVersion (dB 2 c₀ ω))))
    (h0 : ∀ x, lenM 2 (hl c₀ 2 ω) {x} = 0) (hs : ∀ a b : ℝ, 0 < a → a < b → 0 < lenM 2 (hl c₀ 2 ω) (Ioo a b)) :
    Tendsto (fun n => state (u n) (hl (c n) (u n) ω)) atTop (𝓝 (state 2 (hl c₀ 2 ω))) ∧
      ∀ s, Tendsto (fun n => len (u n) s (hl (c n) (u n) ω)) atTop (𝓝 (len 2 s (hl c₀ 2 ω))) := by
  have hL : Tendsto (fun n => finiteVersion (disc (u n) (hl (c n) (u n) ω))) atTop (𝓝 (finiteVersion (disc 2 (hl c₀ 2 ω)))) := by
    simp only [disc_hl, fv_smul hb₀, fun n => fv_smul (hb n)]
    exact ((continuous_real_toNNReal.tendsto _).comp hbt).smul hB
  have g := fun n => (F n).len
  refine ⟨?_, len_tendsto g F₀.len hL⟩
  have hr := med_tendsto g F₀.len hL h0 hs
  have p := fun n => P285.med_pos (g n)
  have p₀ := P285.med_pos F₀.len
  have hri := hr.inv₀ p₀.ne'
  have fL : ∀ {γ c : ℝ}, Fine γ c ω → disc γ (hl c γ ω) univ < ⊤ := fun F => by
    rw [disc_univ, P285.lenM_univ]; exact ENNReal.add_lt_top.2 ⟨(F.len _).2, (F.len _).2⟩
  have oL : ∀ γ c : ℝ, disc γ (hl c γ ω) {w | ‖w‖ ≤ 1}ᶜ = 0 := fun γ c => by
    have hm : MeasurableSet {w : ℂ | ‖w‖ ≤ 1} := measurableSet_le measurable_norm measurable_const
    rw [disc_set γ _ hm.compl (T := ∅) fun x _ => ?_, measure_empty]
    exact iff_of_false (fun h => h (cayley_norm (by simp))) (notMem_empty x)
  have oA : ∀ {γ : ℝ} (c : ℝ), γ ≤ 2 → dA γ c ω {w | ‖w‖ ≤ 1}ᶜ = 0 := fun {γ} c hγ => by
    have hm : MeasurableSet {w : ℂ | ‖w‖ ≤ 1} := measurableSet_le measurable_norm measurable_const
    rw [dA, Measure.map_apply P98.measurable_compactify hm.compl]
    refine measure_mono_null (fun z hz => ?_) (P98.area_off γ (st c ω) hγ)
    exact fun hzs => hz (cayley_norm (P98.exp_im_pos hzs).le)
  rw [state_eq le_rfl F₀]
  simp only [fun n => state_eq (hu2 n) (F n)]
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
  · refine (P99.tendsto_dist_iff quantumStrip).2 ?_
    have c1 : P99.Conv (fun n => hl (c n) (u n) ω) (hl c₀ 2 ω) := by
      have := P99.conv_chg S06P9.conf_log hu two_ne_zero (st_conv hω hc)
      simpa only [fun n => (F n).back, F₀.back] using this
    have c2 := P99.conv_aff (k := fun _ => 0) (k₀ := 0) hu two_ne_zero (hr.log p₀.ne') tendsto_const_nhds c1
    have e : ∀ {r : ℝ}, 0 < r → For.affChart (Real.exp (Real.log r)) 0 = mulChart (r : ℂ) := fun h => by
      funext z; simp [For.affChart, mulChart, Real.exp_log h]
    simp only [e p₀, fun n => e (p n)] at c2
    exact P99.conv_chg S06O2.conf_exp hu two_ne_zero c2
  · exact tendsto_turn (fun n => (F n).finA) F₀.finA (fun n => oA _ (hu2 n)) hA (fun n => inv_pos.2 (p n)) (inv_pos.2 p₀) hri
  · exact tendsto_turn (fun n => fL (F n)) (fL F₀) (fun n => oL _ _) hL (fun n => inv_pos.2 (p n)) (inv_pos.2 p₀) hri

end CriticalFK.P283
