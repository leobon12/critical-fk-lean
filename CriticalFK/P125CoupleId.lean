import CriticalFK.P125Even
import CriticalFK.P125Split

/-! P125. The deterministic part of the coupling: envelopes, cutoffs, and the identity of the even part
with a second field plus a continuous function. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT MoT.S03F1
open scoped ENNReal Classical

namespace CriticalFK.P125

/-- The exponential envelope of a function. -/
def env (k : ℝ) (f : C(ℂ, ℝ)) : ℝ≥0∞ := ⨆ z : ℂ, ENNReal.ofReal (Real.exp (k * |f z|))

lemma env_measurable (k : ℝ) : Measurable (env k) := by
  refine (lowerSemicontinuous_iSup fun z => Continuous.lowerSemicontinuous (ENNReal.continuous_ofReal.comp ?_)).measurable
  have : Continuous fun f : C(ℂ, ℝ) => f z := continuous_eval_const z
  fun_prop

/-- Gaussian tails give all exponential moments of the envelope. -/
lemma env_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → C(ℂ, ℝ)}
    {a b : ℝ} (hb : 0 < b) (h : ∀ A : ℝ, 0 ≤ A → P {ω | ∃ z, A < |f ω z|} ≤ ENNReal.ofReal (a * Real.exp (-b * A ^ 2)))
    {k : ℝ} (hk : 0 < k) : ∫⁻ ω, env k (f ω) ∂P ≠ ⊤ := by
  have ht := DFGPS.lintegral_rpow_le_of_tail P (fun ω => env k (f ω)) (p := 1) (a := 2) (t₀ := 1)
    (C := max a 0 * Real.exp (k ^ 2 / b)) one_pos (by norm_num) (by positivity) le_rfl fun t ht => ?_
  · simp only [ENNReal.rpow_one] at ht
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  have ht0 : 0 < t := by linarith
  have hl : 0 ≤ Real.log t := Real.log_nonneg ht
  refine (measure_mono fun ω hω => ?_).trans ((h (Real.log t / k) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [mem_ofPred_eq, env, lt_iSup_iff] at hω ⊢
    obtain ⟨z, hz⟩ := hω
    refine ⟨z, ?_⟩
    rw [div_lt_iff₀ hk, mul_comm, ← Real.exp_lt_exp, Real.exp_log ht0]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).1 hz
  · have e : t ^ (-2 : ℝ) = Real.exp (-2 * Real.log t) := by rw [Real.rpow_def_of_pos ht0, mul_comm]
    rw [e, mul_assoc, ← Real.exp_add]
    refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (le_max_right _ _)
    have hs := sq_nonneg (b * (Real.log t / k) - k)
    have h1 : (b * (Real.log t / k) - k) ^ 2 = b * (b * (Real.log t / k) ^ 2 - 2 * Real.log t + k ^ 2 / b) := by
      field_simp; ring
    rw [h1] at hs
    have := nonneg_of_mul_nonneg_right hs hb
    linarith

lemma cut_continuous {B K : Set ℂ} (hB : IsOpen B) (hK : IsClosed K) (hKB : K ⊆ B) {χ u : ℂ → ℝ}
    (hχ : Continuous χ) (h0 : ∀ z ∉ K, χ z = 0) (hu : ContinuousOn u B) : Continuous fun z => χ z * u z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ K
  · exact hχ.continuousAt.mul (hu.continuousAt (hB.mem_nhds (hKB hz)))
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hz] with w hw
    rw [h0 w hw, zero_mul]

lemma ofCont_eval (f : C(ℂ, ℝ)) (φ : PlaneTest) : ofCont f φ = ∫ z, f z * φ z := by
  rw [ofCont_apply]; exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)

lemma int_mul {V : Window} {W : Set ℂ} (hW : IsOpen W) (hVW : (V : Set ℂ) ⊆ W) {v : ℂ → ℝ} (hv : ContinuousOn v W)
    (φ : Test V) : Integrable fun z => v z * φ z := by
  have h := cut_continuous hW (isClosed_tsupport φ) (φ.tsupport_subset.trans hVW) φ.contDiff.continuous
    (fun z hz => image_eq_zero_of_notMem_tsupport hz) hv
  simp only [mul_comm (v _)]
  exact h.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right

/-- **The identity behind the coupling.** -/
theorem couple_id {B V : Window} (hVB : V ≤ B) {T₁ T₂ : PlaneField} {z₁ z₂ : Fld (B ⊔ mir B)} {a c : ℂ → ℝ}
    (ha : ContinuousOn a ((B ⊔ mir B : Window) : Set ℂ)) (hc : ContinuousOn c ((B ⊔ mir B : Window) : Set ℂ))
    (h1 : ∀ φ : Test (B ⊔ mir B), restrictField (B ⊔ mir B) T₁ φ = z₁ φ + ∫ z, a z * φ z)
    (h2 : ∀ φ : Test (B ⊔ mir B), restrictField (B ⊔ mir B) T₂ φ = z₂ φ + ∫ z, c z * φ z)
    (h3 : evenFld B z₁ = restrictField B z₂) {f : C(ℂ, ℝ)}
    (hf : ∀ z ∈ (V : Set ℂ), f z = (√2)⁻¹ * (a z + a (star z)) - c z) :
    evenFld V T₁ = restrictField V (T₂ + ofCont f) := by
  let W : Window := B ⊔ mir B
  have hBW : B ≤ W := le_sup_left
  have hsW := star_both B
  refine DFunLike.ext _ _ fun φ => ?_
  have hT : MapsTo star (points (⊤ : Window)) (points (⊤ : Window)) := fun z _ => mem_univ (star z)
  let φB : Test B := asTest B φ
  have vB : ∀ z, φB z = φ z := asTest_apply hVB φ
  let ψ : Test W := asTest W φB
  have vψ : ∀ z, ψ z = φ z := fun z => (asTest_apply hBW φB z).trans (vB z)
  have ve : ∀ z, evenTest W φB z = (√2)⁻¹ * (φ z + φ (star z)) := fun z => by
    show (√2)⁻¹ * (asTest W φB z + asTest W (fun z => φB (star z)) z) = _
    rw [asTest_apply hBW φB, exists_flip hsW hBW φB, vB, vB]
  have ve' : ∀ z, evenTest (⊤ : Window) φ z = (√2)⁻¹ * (φ z + φ (star z)) := fun z => by
    show (√2)⁻¹ * (asTest ⊤ φ z + asTest ⊤ (fun z => φ (star z)) z) = _
    rw [asTest_apply le_top φ, exists_flip hT le_top φ]
  have a1 := h1 (evenTest W φB)
  have a2 := h2 ψ
  have a3 : evenFld V T₁ φ = restrictField W T₁ (evenTest W φB) := by
    rw [evenFld_eval hT le_top, S03F1.restrict_eval le_top]
    congr 1
    exact DFunLike.ext _ _ fun z => by rw [ve', asTest_apply le_top, ve]
  have a4 : z₁ (evenTest W φB) = z₂ ψ := by
    have := congrArg (fun T : Fld B => T φB) h3
    rwa [evenFld_eval hsW hBW, S03F1.restrict_eval hBW] at this
  have a5 : restrictField W T₂ ψ = T₂ (asTest ⊤ φ) := by
    rw [S03F1.restrict_eval le_top]
    congr 1
    exact DFunLike.ext _ _ fun z => by rw [asTest_apply le_top, asTest_apply le_top, vψ]
  have hWo := W.isOpen
  have hVW : (V : Set ℂ) ⊆ W := hVB.trans hBW
  have cs : ContinuousOn (fun z => a (star z)) W := ha.comp continuous_star.continuousOn hsW
  have i1 := int_mul hWo hVW ha φ
  have i2 := int_mul hWo hVW cs φ
  have i3 := int_mul hWo hVW hc φ
  have mp : MeasurePreserving (star : ℂ → ℂ) volume volume := Complex.conjLIE.measurePreserving
  have me : MeasurableEmbedding (star : ℂ → ℂ) := Complex.conjLIE.toHomeomorph.measurableEmbedding
  have i4 : Integrable fun z => a z * φ (star z) := by
    have := (mp.integrable_comp_emb me).2 i2
    simpa only [Function.comp_def, star_star] using this
  have a6 : ∫ z, a z * φ (star z) = ∫ z, a (star z) * φ z := by
    rw [← mp.integral_comp me fun z => a (star z) * φ z]
    simp only [star_star]
  have a7 : ∫ z, a z * evenTest W φB z =
      (√2)⁻¹ * ((∫ z, a z * φ z) + ∫ z, a (star z) * φ z) := by
    rw [← a6, ← integral_add i1 i4, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [ve]; ring
  have a8 : ∫ z, f z * φ z = (√2)⁻¹ * ((∫ z, a z * φ z) + ∫ z, a (star z) * φ z) -
      ∫ z, c z * φ z := by
    rw [← integral_add i1 i2, ← integral_const_mul]
    refine Eq.trans ?_ (integral_sub (f := fun z => (√2)⁻¹ * (a z * φ z + a (star z) * φ z)) ((i1.add i2).const_mul _) i3)
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ (V : Set ℂ)
    · simp only [hf z hz]; ring
    · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
      simp only [this, mul_zero, add_zero, sub_zero]
  have a9 : restrictField V (T₂ + ofCont (f)) φ = T₂ (asTest ⊤ φ) + ∫ z, f z * φ z := by
    rw [S03F1.restrict_eval le_top]
    show T₂ (asTest ⊤ φ) + ofCont (f) (asTest ⊤ φ) = _
    rw [ofCont_eval]
    simp only [asTest_apply (le_top : V ≤ ⊤) φ]
  have a10 : ∫ z, c z * ψ z = ∫ z, c z * φ z := by simp only [vψ]
  rw [a9, a8, a3, a1, a4, a7, ← a5, a2, a10]; ring

end CriticalFK.P125
