import CriticalFK.P454Limit
import CriticalFK.P454Density
import CriticalFK.P454Uniq

/-! P454, step 18: the density of the limit measure, and its harmonicity. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology MoT
open scoped ENNReal NNReal MeasureTheory
namespace CriticalFK.P454
open S42

/-- The density. -/
theorem exists_n : ∃ (M : Measure (ℝ × ℝ)) (n : ℝ × ℝ → ℝ≥0∞), IsProbabilityMeasure M ∧ OnQ M ∧ M ≪ volume ∧
    (∀ a b, 0 ≤ a → 0 ≤ b → lap2 M a b = (F a (1 + b))⁻¹) ∧ Measurable n ∧
    (∀ f : ℝ × ℝ → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂M = ∫⁻ p, ew 0 1 p * n p * f p ∂qu) ∧
    ∀ a b, 0 ≤ a → 1 ≤ b → ∫⁻ p, ew a b p * n p ∂qu = ENNReal.ofReal (F a b)⁻¹ := by
  obtain ⟨M, hM, hQ, hL⟩ := exists_M
  have hac := M_ac hQ hL
  let r := M.rnDeriv volume
  have hr : Measurable r := Measure.measurable_rnDeriv _ _
  let n : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp p.2) * r p
  have hn : Measurable n := Measurable.mul (by fun_prop) hr
  have hnr (p : ℝ × ℝ) : ew 0 1 p * n p = r p := by
    simp only [n, ew]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  have pos : ∀ᵐ p ∂M, p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    have hz : ∀ᵐ y : ℝ, y ≠ 0 := by rw [ae_iff]; simp
    have h1 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae hz
    have h2 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae hz
    filter_upwards [hac.ae_le h1, hac.ae_le h2, hQ] with p a b c
    exact ⟨lt_of_le_of_ne c.1 (Ne.symm a), lt_of_le_of_ne c.2 (Ne.symm b)⟩
  have key : ∀ f : ℝ × ℝ → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂M = ∫⁻ p, ew 0 1 p * n p * f p ∂qu := by
    intro f hf
    simp only [hnr]
    rw [qu_eq, ← Measure.restrict_eq_self_of_ae_mem pos]
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq M volume hac]
    rw [restrict_withDensity (measurableSet_Ioi.prod measurableSet_Ioi), lintegral_withDensity_eq_lintegral_mul _ hr hf]
    rfl
  refine ⟨M, n, hM, hQ, hac, hL, hn, key, fun a b ha hb => ?_⟩
  have h1 := key (ew a (b - 1)) (ew_meas _ _)
  have h2 := hL a (b - 1) ha (by linarith)
  rw [add_sub_cancel] at h2
  rw [← h2, lap2, ofReal_integral_eq_lintegral_ofReal (lap2_int hQ ha (by linarith)) (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  refine Eq.trans ?_ h1.symm
  refine lintegral_congr fun p => ?_
  have := ew_add 0 1 a (b - 1) p
  rw [zero_add, add_sub_cancel] at this
  rw [← this]; ring

lemma shift_time {t : ℝ} (ht : 0 ≤ t) {H : ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) (h0 : ∀ a b, b ≤ t → H (a, b) = 0) :
    ∫⁻ p, H p ∂qu = ∫⁻ p, H (p.1, p.2 + t) ∂qu := by
  rw [lintegral_prod _ hH.aemeasurable, lintegral_prod (fun p : ℝ × ℝ => H (p.1, p.2 + t))
    (hH.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, p.2 + t))).aemeasurable]
  refine lintegral_congr fun a => ?_
  have e : ∀ b, H (a, b) = (Ioi t).indicator (fun b => H (a, b)) b := by
    intro b
    by_cases hb : t < b
    · rw [indicator_of_mem (show b ∈ Ioi t from hb)]
    · rw [indicator_of_notMem (show b ∉ Ioi t from hb), h0 a b (not_lt.1 hb)]
  calc ∫⁻ b in Ioi 0, H (a, b) = ∫⁻ b in Ioi 0, (Ioi t).indicator (fun b => H (a, b)) b := lintegral_congr e
    _ = ∫⁻ b in Ioi t, H (a, b) := by
      rw [setLIntegral_indicator measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi ht)]
    _ = _ := by rw [ltrans t]; simp only [add_comm]

lemma shift_start (c : ℝ) {G : ℝ → ℝ≥0∞} (h0 : ∀ a, a < 0 ∨ a + c < 0 → G a = 0) :
    ∫⁻ y, G (y - c) ∂nu = ∫⁻ a, G a ∂nu := by
  have hz : ∀ᵐ y : ℝ, y ≠ 0 := by rw [ae_iff]; simp
  have e1 : ∫⁻ y, G (y - c) ∂nu = ∫⁻ y, G (y - c) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae (hz.mono fun y hy => ?_)
    by_cases h : 0 < y
    · rw [indicator_of_mem (show y ∈ Ioi 0 from h)]
    · rw [indicator_of_notMem (show y ∉ Ioi 0 from h)]
      exact (h0 (y - c) (Or.inr (by have := lt_of_le_of_ne (not_lt.1 h) hy; linarith))).symm
  have e2 : ∫⁻ a, G a ∂nu = ∫⁻ a, G a := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae (hz.mono fun y hy => ?_)
    by_cases h : 0 < y
    · rw [indicator_of_mem (show y ∈ Ioi 0 from h)]
    · rw [indicator_of_notMem (show y ∉ Ioi 0 from h)]
      exact (h0 y (Or.inl (lt_of_le_of_ne (not_lt.1 h) hy))).symm
  rw [e1, e2, lintegral_sub_right_eq_self]

variable {μ : Measure SidePath}

open Classical in
/-- The right side of `Harmonic`, with the dyadic times. -/
def hh (n : ℝ × ℝ → ℝ≥0∞) (μ : Measure SidePath) (t : ℝ≥0) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ w, (if okAll t w p.1 then n (p.1 + w.val t, p.2) else 0) ∂μ

open Classical in
lemma hh_int_meas {n : ℝ × ℝ → ℝ≥0∞} (hn : Measurable n) (t : ℝ≥0) :
    Measurable fun q : (ℝ × ℝ) × SidePath => if okAll t q.2 q.1.1 then n (q.1.1 + q.2.val t, q.1.2) else 0 := by
  refine Measurable.ite ?_ (hn.comp (((measurable_fst.comp measurable_fst).add ((ev_meas t).comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_fst))) measurable_const
  exact (((measurable_fst.comp measurable_fst).prodMk measurable_snd :
    Measurable fun q : (ℝ × ℝ) × SidePath => (q.1.1, q.2))) (okAll_meas t)

lemma swap_q {μ : Measure SidePath} [SFinite μ] {f : (ℝ × ℝ) × SidePath → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, ∫⁻ w, f (p, w) ∂μ ∂qu = ∫⁻ w, ∫⁻ p, f (p, w) ∂qu ∂μ :=
  lintegral_lintegral_swap (f := fun x y => f (x, y)) hf.aemeasurable

/-- The right side of the limit identity as an integral over the starts. -/
lemma start_side (hμ : IsCauchySide μ) {n : ℝ × ℝ → ℝ≥0∞} (hn : Measurable n) (t : ℝ≥0) (i : ℕ) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ p, n p * (ENNReal.ofReal (vv (okAll t) μ t ((i : ℝ) + 1) p.1) * g p.2) ∂qu =
      ∫⁻ p, ENNReal.ofReal (Real.exp (-(((i : ℝ) + 1) * p.1))) * g p.2 * hh n μ t p ∂qu := by
  classical
  have := hμ.prob
  have hc : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
  have hP := okAll_good hμ t
  let A : (ℝ × ℝ) × SidePath → ℝ≥0∞ := fun q => n q.1 * (ENNReal.ofReal (vint (okAll t) t ((i : ℝ) + 1) q.1.1 q.2) * g q.1.2)
  let D : (ℝ × ℝ) × SidePath → ℝ≥0∞ := fun q => ENNReal.ofReal (Real.exp (-(((i : ℝ) + 1) * q.1.1))) * g q.1.2 *
    (if okAll t q.2 q.1.1 then n (q.1.1 + q.2.val t, q.1.2) else 0)
  have mv : Measurable fun q : (ℝ × ℝ) × SidePath => ENNReal.ofReal (vint (okAll t) t ((i : ℝ) + 1) q.1.1 q.2) :=
    ((vint_meas hP t _).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  have mA : Measurable A := (hn.comp measurable_fst).mul (mv.mul (hg.comp (measurable_snd.comp measurable_fst)))
  have mD : Measurable D := Measurable.mul (Measurable.mul (by fun_prop) (hg.comp (measurable_snd.comp measurable_fst)))
    (hh_int_meas hn t)
  have eA : ∫⁻ p, n p * (ENNReal.ofReal (vv (okAll t) μ t ((i : ℝ) + 1) p.1) * g p.2) ∂qu = ∫⁻ p, ∫⁻ w, A (p, w) ∂μ ∂qu := by
    refine lintegral_congr fun p => ?_
    have m1 : Measurable fun w => ENNReal.ofReal (vint (okAll t) t ((i : ℝ) + 1) p.1 w) := mv.comp measurable_prodMk_left
    rw [vv_l hP t hc, ← lintegral_mul_const _ m1, ← lintegral_const_mul _ (m1.mul_const _)]
  have eD : ∫⁻ p, ENNReal.ofReal (Real.exp (-(((i : ℝ) + 1) * p.1))) * g p.2 * hh n μ t p ∂qu = ∫⁻ p, ∫⁻ w, D (p, w) ∂μ ∂qu := by
    refine lintegral_congr fun p => ?_
    unfold hh
    have m1 : Measurable fun w : SidePath => if okAll t w p.1 then n (p.1 + w.val t, p.2) else 0 :=
      (hh_int_meas hn t).comp (measurable_prodMk_left (x := p))
    rw [← lintegral_const_mul _ m1]
  have mA' (w : SidePath) : Measurable fun p => A (p, w) := mA.comp (by fun_prop)
  have mD' (w : SidePath) : Measurable fun p => D (p, w) := mD.comp (by fun_prop)
  rw [eA, eD, swap_q mA, swap_q mD]
  refine lintegral_congr_ae (hP.nonneg.mp (hμ.levy.zero.mono fun w hw0 hw => ?_))
  dsimp only
  rw [lintegral_prod_symm _ (mA' w).aemeasurable, lintegral_prod_symm _ (mD' w).aemeasurable]
  refine lintegral_congr fun s => ?_
  have hend (a : ℝ) (ha : okAll t w a) : 0 ≤ a + w.val t := by
    have := ha 0 1 (by simp)
    simpa using this
  rw [← shift_start (w.val t) (G := fun a => D ((a, s), w))]
  · refine lintegral_congr fun y => ?_
    simp only [A, D, vint, sub_add_cancel]
    split_ifs
    · ring
    · simp
  · intro a ha
    simp only [D]
    rw [ite_eq_right fun h => ?_, mul_zero]
    rcases ha with ha | ha
    · exact absurd (hw a h) (not_le.2 ha)
    · exact absurd (hend a h) (not_le.2 ha)

end CriticalFK.P454
