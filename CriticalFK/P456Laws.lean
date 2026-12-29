import CriticalFK.P456Basic
import CriticalFK.P32Points
import CriticalFK.P143Transfer

/-! # P456, part 2. The Cauchy path in trunk time: facts of P143, P32 after a change of the clock -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open P143 (Val BackAt FwdAt NoLink back shift Loc leftNeBot)
open S42 (IsCauchySide)

/-- Change of the clock. -/
def tc (c : ℝ≥0) (hc : 0 < c) (w : SP) : SP := ⟨fun t => w.val (c * t), P143.cadlag_time_scale w.2 hc⟩

lemma tc_val (c : ℝ≥0) (hc : 0 < c) (w : SP) (t : ℝ≥0) : (tc c hc w).val t = w.val (c * t) := rfl

lemma meas_tc (c : ℝ≥0) (hc : 0 < c) : Measurable (tc c hc) := meas_path fun _ => meas_at _

lemma tc_left (c : ℝ≥0) (hc : 0 < c) (w : SP) (t : ℝ≥0) :
    Function.leftLim (tc c hc w).val t = Function.leftLim w.val (c * t) := by
  rcases eq_or_lt_of_le (zero_le (a := t)) with h | h
  · subst h; rw [P143.leftLim_zero, mul_zero, P143.leftLim_zero, tc_val, mul_zero]
  · have := leftNeBot h
    refine tendsto_nhds_unique ((tc c hc w).2.tendsto_nhdsLT_leftLim t) ((w.2.tendsto_nhdsLT_leftLim (c * t)).comp ?_)
    exact tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun u : ℝ≥0 => c * u).tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun u hu => mul_lt_mul_of_pos_left hu hc⟩

section
variable {c : ℝ≥0} (hc : 0 < c) {w : SP}

include hc in
lemma mul_inv_mul (r : ℝ≥0) : c * (c⁻¹ * r) = r := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

include hc in
lemma ioo_scale {s t r : ℝ≥0} (hr : r ∈ Ioo (c * s) (c * t)) : c⁻¹ * r ∈ Ioo s t := by
  constructor
  · rw [← mul_lt_mul_iff_right₀ hc, mul_inv_mul hc]; exact hr.1
  · rw [← mul_lt_mul_iff_right₀ hc, mul_inv_mul hc]; exact hr.2

lemma val_tc {t : ℝ≥0} {h : ℝ} (H : Val (tc c hc w).val t h) : Val w.val (c * t) h := by
  unfold Val at *; rwa [tc_left, tc_val] at H

lemma ge_tc {s t : ℝ≥0} {h : ℝ} (H : ∀ r ∈ Ioo s t, h ≤ (tc c hc w).val r) : ∀ r ∈ Ioo (c * s) (c * t), h ≤ w.val r := by
  intro r hr
  have := H _ (ioo_scale hc hr)
  rwa [tc_val, mul_inv_mul hc] at this

lemma back_tc {t : ℝ≥0} {h : ℝ} (H : BackAt (tc c hc w).val t h) : BackAt w.val (c * t) h := by
  obtain ⟨s, hs, hr⟩ := H
  exact ⟨c * s, mul_lt_mul_of_pos_left hs hc, ge_tc hc hr⟩

lemma fwd_tc {t : ℝ≥0} {h : ℝ} (H : FwdAt (tc c hc w).val t h) : FwdAt w.val (c * t) h := by
  obtain ⟨s, hs, hr⟩ := H
  exact ⟨c * s, mul_lt_mul_of_pos_left hs hc, ge_tc hc hr⟩

lemma Good.tc (h : Good w) : Good (tc c hc w) where
  zero := fun H => h.zero (by have := fwd_tc hc H; rwa [tc_val, mul_zero] at this)
  link := fun s t a hst hs ht hr => h.link _ _ a (mul_lt_mul_of_pos_left hst hc) (val_tc hc hs) (val_tc hc ht) (ge_tc hc hr)
  fwd := fun t ht H => by
    rw [tc_left, tc_val] at ht; exact h.fwd _ ht (fwd_tc hc H)
  back := fun t ht H => by
    rw [tc_left, tc_val] at ht; rw [tc_left] at H; exact h.back _ ht (back_tc hc H)
end

/-- The clock of P143. -/
def kap : ℝ≥0 := ⟨Real.pi / 2, by positivity⟩
lemma kap_pos : 0 < kap := by
  have : (0 : ℝ) < Real.pi / 2 := by positivity
  exact this

variable {μ : Measure SP}

lemma map_isC (hμ : IsCauchySide μ) : P143.IsC (μ.map (tc kap kap_pos)) := by
  have := hμ.prob
  have hL : MoT.Lev.IsLevy (fun t w => (tc kap kap_pos w).val t) μ :=
    { meas := fun t => (meas_at _).aemeasurable
      zero := by
        have := hμ.levy.zero
        filter_upwards [this] with w hw
        rw [tc_val, mul_zero]; exact hw
      indep := fun n t ht => hμ.levy.indep n (fun i => kap * t i) fun a b h => mul_le_mul_right (ht h) kap
      stat := fun s t hst => by
        have h := hμ.levy.stat (kap * s) (kap * t) (mul_le_mul_right hst kap)
        rwa [← mul_tsub] at h
      cadlag := .of_forall fun w => (tc kap kap_pos w).2 }
  refine ⟨(Measure.isProbabilityMeasure_map_iff (meas_tc _ _).aemeasurable).2 inferInstance,
    P143.levy_map (meas_tc _ _) hL, fun t => ⟨(meas_at t).aemeasurable, ?_⟩⟩
  rw [Measure.map_map (meas_at t) (meas_tc _ _)]
  exact (hμ.law (kap * t)).map_eq

lemma mp (hμ : IsCauchySide μ) : MeasurePreserving (tc kap⁻¹ (inv_pos.2 kap_pos)) (μ.map (tc kap kap_pos)) μ := by
  refine ⟨meas_tc _ _, ?_⟩
  rw [Measure.map_map (meas_tc _ _) (meas_tc _ _)]
  convert Measure.map_id
  funext w
  refine Subtype.ext (funext fun t => ?_)
  change w.val (kap * (kap⁻¹ * t)) = w.val t
  rw [mul_inv_mul kap_pos]

theorem ae_good (hμ : IsCauchySide μ) : ∀ᵐ w ∂μ, Good w := by
  have hC := map_isC hμ
  have h1 : ∀ᵐ w ∂(μ.map (tc kap kap_pos)), Good w := by
    have h1 : ∀ᵐ w ∂(μ.map (tc kap kap_pos)), NoLink w.val := P143.no_link hC
    filter_upwards [P143.dip_zero hC, h1, P143.jump_fwd hC, P143.jump_back hC] with w a b c d
    exact ⟨a, b, c, d⟩
  have h2 := ae_of_ae_map (meas_tc kap kap_pos).aemeasurable h1
  filter_upwards [h2] with w hw
  have := hw.tc (c := kap⁻¹) (inv_pos.2 kap_pos)
  convert this
  refine Subtype.ext (funext fun t => ?_)
  change w.val t = w.val (kap * (kap⁻¹ * t))
  rw [mul_inv_mul kap_pos]

lemma no_jump (hμ : IsCauchySide μ) (q : ℝ≥0) : ∀ᵐ w ∂μ, Function.leftLim w.val q = w.val q := by
  have := hμ.prob
  exact F04.Jumps.no_fixed_jump hμ.levy q

lemma no_loc (hμ : IsCauchySide μ) {q : ℝ≥0} (hq : 0 < q) : ∀ᵐ w ∂μ, ¬ Loc w.val q := by
  have h := P143.no_fixed_record (map_isC hμ) (mul_pos (inv_pos.2 kap_pos) hq)
  filter_upwards [ae_of_ae_map (meas_tc kap kap_pos).aemeasurable h] with w hw ⟨a, h1, h2⟩
  have e : w = tc kap⁻¹ (inv_pos.2 kap_pos) (tc kap kap_pos w) :=
    Subtype.ext (funext fun t => by change w.val t = w.val (kap * (kap⁻¹ * t)); rw [mul_inv_mul kap_pos])
  rw [e] at h1 h2
  exact hw ⟨a, val_tc _ h1, h2.imp (back_tc _) (fwd_tc _)⟩

lemma avoid (hμ : IsCauchySide μ) {a : ℝ} (ha : a ≠ 0) :
    ∀ᵐ w ∂μ, ∀ t, w.val t ≠ a ∧ Function.leftLim w.val t ≠ a := by
  have hC := map_isC hμ
  have := hC.prob
  have h : ∀ᵐ w ∂(μ.map (tc kap kap_pos)), (∀ t, w.val t ≠ a ∧ Function.leftLim w.val t ≠ a) ∧ _ :=
    F04.Boundary.scalar_avoids_all_times hC.levy P143.measurable_joint (fun w => w.2) hC.law ha
  filter_upwards [ae_of_ae_map (meas_tc kap kap_pos).aemeasurable h] with w hw t
  have h1 := hw.1 (kap⁻¹ * t)
  rwa [tc_left, tc_val, mul_inv_mul kap_pos] at h1

/-! ## Restart, reversal -/

lemma shift_mp (hμ : IsCauchySide μ) (d : ℝ≥0) : MeasurePreserving (shift d) μ μ := by
  have h := ((mp hμ).comp (P143.shift_preserving (map_isC hμ) (kap⁻¹ * d)))
  have h2 : MeasurePreserving (tc kap kap_pos) μ (μ.map (tc kap kap_pos)) := ⟨meas_tc _ _, rfl⟩
  convert h.comp h2
  funext w
  refine Subtype.ext (funext fun t => ?_)
  change _ = _ - _
  rw [tc_val, tc_val, mul_add, mul_inv_mul kap_pos, mul_inv_mul kap_pos]; rfl

lemma back_mp (hμ : IsCauchySide μ) (d : ℝ≥0) : MeasurePreserving (back d) μ μ := by
  have h := ((mp hμ).comp (P143.back_preserving (map_isC hμ) (kap⁻¹ * d)))
  have h2 : MeasurePreserving (tc kap kap_pos) μ (μ.map (tc kap kap_pos)) := ⟨meas_tc _ _, rfl⟩
  convert h.comp h2
  funext w
  refine Subtype.ext (funext fun t => ?_)
  simp only [Function.comp_apply, tc_val, back_val_all, tc_left]
  have e : (kap⁻¹ * t < kap⁻¹ * d) ↔ t < d := mul_lt_mul_iff_right₀ (inv_pos.2 kap_pos)
  simp only [e, mul_tsub, mul_inv_mul kap_pos, mul_zero]

/-- The path stopped at time `d`. -/
def stop (d : ℝ≥0) (w : SP) : SP := ⟨fun t => w.val (min t d), by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rcases lt_or_ge a d with h | h
    · rw [ContinuousWithinAt, min_eq_left h.le]
      refine (w.2.isRightContinuous a).tendsto.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT h] with t ht
      rw [min_eq_left ht.2.le]
    · rw [ContinuousWithinAt, min_eq_right h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [min_eq_right (h.trans (le_of_lt ht))]
  · rcases le_or_gt a d with h | h
    · obtain ⟨l, hl⟩ := w.2.tendsto_nhdsLT a
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [min_eq_left ((le_of_lt ht).trans h)]
    · refine ⟨w.val d, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT h] with t ht
      rw [min_eq_right ht.1.le]⟩

lemma stop_val (d t : ℝ≥0) (w : SP) : (stop d w).val t = w.val (min t d) := rfl

lemma meas_stop (d : ℝ≥0) : Measurable (stop d) := meas_path fun _ => meas_at _

lemma past_stop {ν : Measure SP} (hν : P143.IsC ν) (d : ℝ≥0) : Measurable[P143.past ν d] (stop d) := by
  have h1 : @Measurable SP (ℝ≥0 → ℝ) (P143.past ν d) _ (fun w => (stop d w).val) :=
    (@measurable_pi_iff SP ℝ≥0 (fun _ => ℝ) (P143.past ν d) _ _).2 fun u => P143.past_eval hν (min_le_right _ _)
  exact @Measurable.subtype_mk _ _ (P143.past ν d) _ _ _ h1 _

/-- **Markov property at a fixed time.** -/
theorem markov (hμ : IsCauchySide μ) (d : ℝ≥0) {F : SP → SP → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ w, F (stop d w) (shift d w) ∂μ = ∫⁻ w, ∫⁻ v, F (stop d w) v ∂μ ∂μ := by
  have := hμ.prob
  have hC := map_isC hμ
  have := hC.prob
  have hi : IndepFun (stop (kap⁻¹ * d)) (shift (kap⁻¹ * d)) (μ.map (tc kap kap_pos)) :=
    P143.indep_past_shift hC (past_stop hC _) measurable_id
  have hj : IndepFun (stop d) (shift d) μ := by
    have h1 := hi.comp (meas_tc kap⁻¹ (inv_pos.2 kap_pos)) (meas_tc kap⁻¹ (inv_pos.2 kap_pos))
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at h1 ⊢
    intro s t hs ht
    have h2 := h1 s t hs ht
    have e1 : ∀ w, (tc kap⁻¹ (inv_pos.2 kap_pos) ∘ stop (kap⁻¹ * d)) (tc kap kap_pos w) = stop d w := fun w =>
      Subtype.ext (funext fun u => by
        change w.val (kap * min (kap⁻¹ * u) (kap⁻¹ * d)) = w.val (min u d)
        rw [← mul_min, mul_inv_mul kap_pos])
    have e2 : ∀ w, (tc kap⁻¹ (inv_pos.2 kap_pos) ∘ shift (kap⁻¹ * d)) (tc kap kap_pos w) = shift d w := fun w =>
      Subtype.ext (funext fun u => by
        change w.val (kap * (kap⁻¹ * d + kap⁻¹ * u)) - w.val (kap * (kap⁻¹ * d)) = w.val (d + u) - w.val d
        rw [← mul_add, mul_inv_mul kap_pos, mul_inv_mul kap_pos])
    have m1 : Measurable (tc kap⁻¹ (inv_pos.2 kap_pos) ∘ stop (kap⁻¹ * d)) := (meas_tc _ _).comp (meas_stop _)
    have m2 : Measurable (tc kap⁻¹ (inv_pos.2 kap_pos) ∘ shift (kap⁻¹ * d)) := (meas_tc _ _).comp (P143.measurable_shift _)
    rw [Measure.map_apply (meas_tc _ _) ((m1 hs).inter (m2 ht)), Measure.map_apply (meas_tc _ _) (m1 hs),
      Measure.map_apply (meas_tc _ _) (m2 ht)] at h2
    simp only [preimage_inter, ← preimage_comp] at h2
    have f1 : (tc kap⁻¹ (inv_pos.2 kap_pos) ∘ stop (kap⁻¹ * d)) ∘ tc kap kap_pos = stop d := funext e1
    have f2 : (tc kap⁻¹ (inv_pos.2 kap_pos) ∘ shift (kap⁻¹ * d)) ∘ tc kap kap_pos = shift d := funext e2
    rwa [f1, f2] at h2
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map (meas_stop d).aemeasurable (P143.measurable_shift d).aemeasurable).1 hj
  have h4 : ∫⁻ w, F (stop d w) (shift d w) ∂μ = ∫⁻ p, Function.uncurry F p ∂(μ.map fun w => (stop d w, shift d w)) :=
    (lintegral_map hF ((meas_stop d).prodMk (P143.measurable_shift d))).symm
  rw [h4, h3, (shift_mp hμ d).map_eq, lintegral_prod _ hF.aemeasurable, lintegral_map hF.lintegral_prod_right' (meas_stop d)]
  rfl

end CriticalFK.P456
