import CriticalFK.P433Shp

/-! P433, part Q: the integral over the points of the right bank as an integral over the length `b`; bound and limit. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For
open scoped ENNReal NNReal
namespace CriticalFK.P433

variable {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞} {B : ℝ≥0∞} {δ : ℝ}

/-- Tests which see only lengths in `[δ,1/δ]` on both sides. -/
structure Tq (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (B : ℝ≥0∞) (δ : ℝ) : Prop where
  t : Tst χ G B δ
  cχ : Continuous χ
  cG : Continuous G
  fχ : ∀ p, χ p ≠ ⊤
  fG : ∀ y, G y ≠ ⊤
  one : ∀ p : ℝ × ℝ, χ p ≠ 0 → p.1 ∈ Icc δ δ⁻¹
  two : ∀ p : ℝ × ℝ, χ p ≠ 0 → p.2 ∈ Icc δ δ⁻¹

/-- The right bank and the point at length `b`. -/
def rb (L : Measure ℝ) : Measure ℝ := L.restrict (Ioi 0)
def Rt (L : Measure ℝ) : ℝ := (L (Ioi 0)).toReal

theorem rb_fin {L : Measure ℝ} (h : L univ < ⊤) : IsFiniteMeasure (rb L) :=
  ⟨by rw [rb, Measure.restrict_apply_univ]; exact (measure_mono (subset_univ _)).trans_lt h⟩

theorem sta_cont' {γ : ℝ} (h0 : γ ≠ 0) {k : HField} (hf : ln γ k univ < ⊤) (hD : Dif (ln γ k)) : Continuous fun p : ℝ => Sta γ p k := by
  rw [← fv_coe hf] at hD
  exact continuous_iff_seqContinuous.2 fun p p₀ hp => tendsto_geoC tendsto_const_nhds h0 hp (fun φ => tendsto_const_nhds) hD tendsto_const_nhds tendsto_const_nhds

/-- **The points of the right bank by length.** -/
theorem jj_q (T : Tq χ G B δ) {γ : ℝ} (h0 : γ ≠ 0) {k : HField} (hf : ln γ k univ < ⊤) (hD : Dif (ln γ k)) :
    JJ χ G γ k = ∫⁻ b, χ (b, Rt (ln γ k) - b) * G (Sta γ (P430.q (rb (ln γ k)) b) k) := by
  set L := ln γ k with hL
  have hm := rb_fin hf
  set m := rb L with hmL
  have eR : (m (Ioi 0)).toReal = Rt L := by rw [hmL, rb, Measure.restrict_apply measurableSet_Ioi, inter_self]; rfl
  have hat : ∀ x, m {x} = 0 := fun x => by
    rw [hmL, rb, Measure.restrict_apply (measurableSet_singleton x)]; exact measure_mono_null inter_subset_left (hD.atom x)
  have hS := sta_cont' h0 hf hD
  let f : ℝ × ℝ → ℝ≥0∞ := fun p => χ (p.2, Rt L - p.2) * G (Sta γ p.1 k)
  have mf : Measurable f := (T.cχ.measurable.comp (measurable_snd.prodMk (measurable_const.sub measurable_snd))).mul
    ((T.cG.comp hS).measurable.comp measurable_fst)
  have e1 : ∫⁻ b, χ (b, Rt L - b) * G (Sta γ (P430.q m b) k) = ∫⁻ b in Ioo 0 (m (Ioi 0)).toReal, f (P430.q m b, b) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun b => ?_
    by_cases hb : b ∈ Ioo 0 (m (Ioi 0)).toReal
    · rw [indicator_of_mem hb]
    · rw [indicator_of_notMem hb]
      by_contra hn
      have hχ : χ (b, Rt L - b) ≠ 0 := fun e => hn (by rw [e, zero_mul])
      have h1 := (T.one _ hχ).1
      have h2 := (T.two _ hχ).1
      have hd := T.t.d0
      simp only at h1 h2
      exact hb ⟨by linarith, by rw [eR]; linarith⟩
  rw [e1, P430.quantile hat mf]
  have e2 : ∫⁻ c, (if 0 < c then f (c, (m (Ioc 0 c)).toReal) else 0) ∂m = ∫⁻ c in Ioi (0 : ℝ), f (c, (m (Ioc 0 c)).toReal) ∂L :=
    setLIntegral_congr_fun measurableSet_Ioi fun c hc => ite_eq_left hc
  rw [e2]
  refine setLIntegral_congr_fun measurableSet_Ioi fun c hc => ?_
  have hc : 0 < c := hc
  have e1 : m (Ioc 0 c) = L (Ioo 0 c) := by
    rw [hmL, rb, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self]
    have : Ioc 0 c =ᵐ[L] Ioo 0 c := by
      rw [← Ioo_union_right hc]
      exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 (hD.atom c))
    exact measure_congr this
  have e2 : m (Ioi 0) = m (Ioc 0 c) + L (Ioi c) := by
    have hd : Disjoint (Ioc 0 c) (Ioi c) := disjoint_left.2 fun x h1 h2 => absurd h1.2 (not_le.2 h2)
    rw [← Ioc_union_Ioi_eq_Ioi hc.le]
    refine (measure_union hd measurableSet_Ioi).trans ?_
    congr 1
    rw [hmL, rb, Measure.restrict_apply measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hc.le)]
  have e3 : Rt L - (m (Ioc 0 c)).toReal = (L (Ioi c)).toReal := by
    rw [← eR, e2, ENNReal.toReal_add (measure_ne_top _ _) ((measure_mono (subset_univ _)).trans_lt hf).ne, add_sub_cancel_left]
  show _ = χ ((m (Ioc 0 c)).toReal, Rt L - (m (Ioc 0 c)).toReal) * G (Sta γ c k)
  rw [e3, e1]; rfl

theorem q_dom (T : Tq χ G B δ) (R : ℝ) (y : ℝ → S04.DiskState) (b : ℝ) : χ (b, R - b) * G (y b) ≤ (Icc δ δ⁻¹).indicator (fun _ => B) b := by
  by_cases hb : b ∈ Icc δ δ⁻¹
  · rw [indicator_of_mem hb]; exact T.t.le _ _
  · rw [indicator_of_notMem hb]
    have : χ (b, R - b) = 0 := by by_contra hn; exact hb (T.one _ hn)
    rw [this, zero_mul]

theorem dom_fin (T : Tq χ G B δ) : ∫⁻ b, (Icc δ δ⁻¹).indicator (fun _ => B) b < ⊤ := by
  rw [lintegral_indicator_const measurableSet_Icc]
  exact ENNReal.mul_lt_top T.t.St measure_Icc_lt_top

/-- The bound. -/
theorem jj_le (T : Tq χ G B δ) {γ : ℝ} (h0 : γ ≠ 0) {k : HField} (hf : ln γ k univ < ⊤) (hD : Dif (ln γ k)) :
    JJ χ G γ k ≤ ∫⁻ b, (Icc δ δ⁻¹).indicator (fun _ => B) b := by
  rw [jj_q T h0 hf hD]; exact lintegral_mono fun b => q_dom T _ (fun b => Sta γ (P430.q (rb (ln γ k)) b) k) b

/-- The point at length `b` converges. -/
theorem q_tend {L : ℕ → FiniteMeasure ℝ} {L₀ : FiniteMeasure ℝ} (hd : Dif (L₀ : Measure ℝ)) (hL : Tendsto L atTop (𝓝 L₀)) {b : ℝ} (h0 : 0 < b)
    (hb : b < Rt (L₀ : Measure ℝ)) : Tendsto (fun n => P430.q (rb (L n : Measure ℝ)) b) atTop (𝓝 (P430.q (rb (L₀ : Measure ℝ)) b)) := by
  have fm : ∀ M : FiniteMeasure ℝ, IsFiniteMeasure (rb (M : Measure ℝ)) := fun M => rb_fin (measure_lt_top _ _)
  have e0 : ∀ M : FiniteMeasure ℝ, rb (M : Measure ℝ) (Ioi 0) = (M : Measure ℝ) (Ioi 0) := fun M => by rw [rb, Measure.restrict_apply measurableSet_Ioi, inter_self]
  have e1 : ∀ (M : FiniteMeasure ℝ) (x : ℝ), rb (M : Measure ℝ) (Ioc 0 x) = (M : Measure ℝ) (Ioc 0 x) := fun M x => by
    rw [rb, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self]
  have t0 := tendsto_set hd.atom hL (fr_ioi 0)
  have t1 : ∀ x, Tendsto (fun n => (L n : Measure ℝ) (Ioc 0 x)) atTop (𝓝 ((L₀ : Measure ℝ) (Ioc 0 x))) := fun x => by
    refine tendsto_set hd.atom hL ?_
    rcases le_or_gt x 0 with h | h
    · rw [Ioc_eq_empty (not_lt.2 h), frontier_empty]; exact countable_empty
    · rw [frontier_Ioc h]; exact (Set.toFinite _).countable
  have hb' : ENNReal.ofReal b < (L₀ : Measure ℝ) (Ioi 0) := (ENNReal.ofReal_lt_iff_lt_toReal h0.le (measure_ne_top _ _)).2 hb
  have hb0 : ENNReal.ofReal b < rb (L₀ : Measure ℝ) (Ioi 0) := by rwa [e0]
  have ev : ∀ᶠ n in atTop, ENNReal.ofReal b < rb (L n : Measure ℝ) (Ioi 0) := by simp only [e0]; exact t0.eventually (lt_mem_nhds hb')
  have hat : ∀ x, rb (L₀ : Measure ℝ) {x} = 0 := fun x => by
    rw [rb, Measure.restrict_apply (measurableSet_singleton x)]; exact measure_mono_null inter_subset_left (hd.atom x)
  set q₀ := P430.q (rb (L₀ : Measure ℝ)) b with hq
  have q0 : 0 < q₀ := (P430.q_mem hb0 h0).1
  have ql : (L₀ : Measure ℝ) (Ioc 0 q₀) = ENNReal.ofReal b := by rw [← e1]; exact P430.q_len hat hb0 h0
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · -- below
    have hx' : max x (q₀ / 2) < q₀ := max_lt hx (by linarith)
    have hx0 : 0 < max x (q₀ / 2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have k1 : (L₀ : Measure ℝ) (Ioc 0 (max x (q₀ / 2))) < ENNReal.ofReal b := by
      rw [← not_le, ← e1, ← P430.q_le_iff hb0 h0 hx0]; exact not_le.2 hx'
    filter_upwards [ev, (t1 _).eventually (gt_mem_nhds k1)] with n h1 h2
    have := fm (L n)
    refine lt_of_le_of_lt (le_max_left x (q₀ / 2)) ?_
    rw [← not_le, P430.q_le_iff h1 h0 hx0, e1]; exact not_le.2 h2
  · -- above
    obtain ⟨y, hy1, hy2⟩ := exists_between hx
    have hy0 := q0.trans hy1
    have k1 : ENNReal.ofReal b < (L₀ : Measure ℝ) (Ioc 0 y) := by
      have hs : Ioc 0 q₀ ∪ Ioo q₀ y ⊆ Ioc 0 y := by
        rintro z (hz | hz)
        · exact ⟨hz.1, hz.2.trans hy1.le⟩
        · exact ⟨q0.trans hz.1, hz.2.le⟩
      have hdj : Disjoint (Ioc 0 q₀) (Ioo q₀ y) := disjoint_left.2 fun z h1 h2 => absurd h1.2 (not_le.2 h2.1)
      refine lt_of_lt_of_le ?_ (measure_mono hs)
      rw [measure_union hdj measurableSet_Ioo, ql]
      exact ENNReal.lt_add_right ENNReal.ofReal_ne_top (hd.supp _ isOpen_Ioo (nonempty_Ioo.2 hy1)).ne'
    filter_upwards [ev, (t1 y).eventually (lt_mem_nhds k1)] with n h1 h2
    have := fm (L n)
    refine lt_of_le_of_lt ?_ hy2
    rw [P430.q_le_iff h1 h0 hy0, e1]; exact h2.le

/-- **The integral over the marks converges.** -/
theorem jj_tend (T : Tq χ G B δ) {γ : ℕ → ℝ} {γ₀ : ℝ} (hγ : Tendsto γ atTop (𝓝 γ₀)) (h0 : γ₀ ≠ 0) (hn : ∀ n, γ n ≠ 0) {k : ℕ → HField} {k₀ : HField} (hk : P99.Conv k k₀)
    (f : ∀ n, ln (γ n) (k n) univ < ⊤) (f₀ : ln γ₀ k₀ univ < ⊤) (hd : ∀ n, Dif (ln (γ n) (k n))) (hd₀ : Dif (ln γ₀ k₀))
    (hL : Tendsto (fun n => fv (ln (γ n) (k n))) atTop (𝓝 (fv (ln γ₀ k₀)))) (hA : Tendsto (fun n => fv (ar (γ n) (k n))) atTop (𝓝 (fv (ar γ₀ k₀)))) :
    Tendsto (fun n => JJ χ G (γ n) (k n)) atTop (𝓝 (JJ χ G γ₀ k₀)) := by
  simp only [fun n => jj_q T (hn n) (f n) (hd n), jj_q T h0 f₀ hd₀]
  have hd' : Dif (fv (ln γ₀ k₀) : Measure ℝ) := by rwa [fv_coe f₀]
  have tR : Tendsto (fun n => Rt (ln (γ n) (k n))) atTop (𝓝 (Rt (ln γ₀ k₀))) := by
    have := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_set hd'.atom hL (fr_ioi 0))
    simp only [Function.comp_def, fv_coe f₀, fun n => fv_coe (f n)] at this
    exact this
  have mq : ∀ (L : Measure ℝ), Measurable (P430.q (rb L)) := fun L => P430.measurable_q (Ω := ℝ) (μ := fun _ => rb L) (fun _ => measurable_const) measurable_id
  refine tendsto_lintegral_of_dominated_convergence (fun b => (Icc δ δ⁻¹).indicator (fun _ => B) b) (fun n => ?_) (fun n => ae_of_all _ fun b => q_dom T _ (fun b => Sta (γ n) (P430.q (rb (ln (γ n) (k n))) b) (k n)) b) (dom_fin T).ne ?_
  · exact (T.cχ.measurable.comp (measurable_id.prodMk (measurable_const.sub measurable_id))).mul ((T.cG.comp (sta_cont' (hn n) (f n) (hd n))).measurable.comp (mq _))
  · refine ae_of_all _ fun b => ?_
    have t1 : Tendsto (fun n => χ (b, Rt (ln (γ n) (k n)) - b)) atTop (𝓝 (χ (b, Rt (ln γ₀ k₀) - b))) :=
      (T.cχ.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (tR.sub_const b))
    by_cases hb : 0 < b ∧ b < Rt (ln γ₀ k₀)
    · have t2 := q_tend hd' hL hb.1 (by rw [fv_coe f₀]; exact hb.2)
      simp only [fv_coe f₀, fun n => fv_coe (f n)] at t2
      have t3 := (T.cG.tendsto _).comp (tendsto_geoC hγ h0 t2 hk hd' hL hA)
      exact ENNReal.Tendsto.mul t1 (Or.inr (T.fG _)) t3 (Or.inr (T.fχ _))
    · have hz : ∀ᶠ n in atTop, χ (b, Rt (ln (γ n) (k n)) - b) = 0 := by
        have hp := T.t.d0
        rcases not_and_or.1 hb with h | h
        · refine Eventually.of_forall fun n => ?_
          by_contra hc; have := (T.one _ hc).1; simp only at this; linarith
        · have : Rt (ln γ₀ k₀) < b + δ := by linarith
          filter_upwards [tR.eventually (gt_mem_nhds this)] with n hn
          by_contra hc; have := (T.two _ hc).1; simp only at this; linarith
      have hz₀ : χ (b, Rt (ln γ₀ k₀) - b) = 0 := by
        have hp := T.t.d0
        by_contra hc
        have h1 := (T.one _ hc).1; have h2 := (T.two _ hc).1; simp only at h1 h2
        exact hb ⟨by linarith, by linarith⟩
      rw [hz₀, zero_mul]
      refine tendsto_const_nhds.congr' (hz.mono fun n h => ?_)
      show 0 = χ (b, Rt (ln (γ n) (k n)) - b) * _
      rw [h, zero_mul]

end CriticalFK.P433
