import CriticalFK.P442Kernel

/-! P443: the continuum bridge is left continuous at its end: before the end it tends to the end
value. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
namespace CriticalFK.P443
open F04 CriticalFK.P442

/-- A bounded gauge of the distance to the end value. -/
def gauge (x : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (min 1 ‖x‖)

lemma continuous_gauge : Continuous gauge :=
  ENNReal.continuous_ofReal.comp (continuous_const.min continuous_norm)

lemma gauge_le_one (x : ℝ × ℝ) : gauge x ≤ 1 := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

lemma gauge_eq_zero {x : ℝ × ℝ} (h : gauge x = 0) : x = 0 := by
  have h1 : min 1 ‖x‖ ≤ 0 := ENNReal.ofReal_eq_zero.1 h
  rcases min_le_iff.1 h1 with h2 | h2
  · linarith
  · exact norm_le_zero_iff.1 h2

/-- Mean gauge at a time before the end, by the mean gauge of the raw pair at a short time. -/
lemma gauge_mean_le {T b : ℝ≥0} (hT : 0 < T) (hb : 0 < b) (hbT : b ≤ T) (z : ℝ × ℝ) :
    ∫⁻ p, gauge (z - (conc T p).val (T + T - b)) ∂pairMeasure T z ≤
      (rho (T + T : ℝ≥0) z)⁻¹ * (ENNReal.ofReal (1 / (Real.pi * T / 2) * (1 / (Real.pi * T / 2))) *
        ∫⁻ w, gauge (w.val b) ∂PL) := by
  have hb' : (0 : ℝ) < b := hb
  have hT' : (0 : ℝ) < T := hT
  set s : ℝ≥0 := T + T - b with hs
  have hbTT : b ≤ T + T := hbT.trans le_self_add
  have hsb : s + b = T + T := tsub_add_cancel_of_le hbTT
  have hst : s < T + T := by rw [← hsb]; exact lt_add_of_pos_right s hb
  have hTs : T ≤ s := by rw [hs]; exact le_tsub_of_add_le_left (by rw [add_comm]; gcongr)
  have hs0 : 0 < s := hT.trans_le hTs
  have e : ((T + T : ℝ≥0) : ℝ) - s = b := by
    have : (s : ℝ) + b = (T + T : ℝ≥0) := by exact_mod_cast hsb
    linarith
  have hg : Measurable (fun x : ℝ × ℝ => gauge (z - x)) :=
    continuous_gauge.measurable.comp (measurable_const.sub measurable_id)
  have h1 := pairMeasure_prefix hT hst z (F := fun q => gauge (z - q ⟨s, mem_Iic.2 le_rfl⟩))
    (hg.comp (measurable_pi_apply _))
  rw [e] at h1
  refine h1.le.trans ?_
  gcongr
  have hm : Measurable (fun x : ℝ × ℝ => rho b (z - x) * gauge (z - x)) :=
    (measurable_rho_comp hb' (measurable_const.sub measurable_id)).mul hg
  have h2 := marginal hs0 hm
  refine h2.le.trans ?_
  have hm2 : Measurable (fun x : ℝ × ℝ => rho b x * gauge x) :=
    (measurable_rho hb').mul continuous_gauge.measurable
  rw [marginal hb continuous_gauge.measurable, ← lintegral_const_mul _ hm2,
    ← lintegral_sub_left_eq_self (fun x : ℝ × ℝ => _ * (rho b x * gauge x)) z]
  refine lintegral_mono fun x => ?_
  dsimp only
  gcongr
  have hTs' : (T : ℝ) ≤ s := by exact_mod_cast hTs
  refine ENNReal.ofReal_le_ofReal ((dens_le (NNReal.coe_pos.2 hs0) x).trans ?_)
  gcongr

lemma gauge_raw_tendsto {b : ℕ → ℝ≥0} (hb : ∀ n, 0 < b n) (h : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ w, gauge (w.val (b n)) ∂PL) atTop (𝓝 0) := by
  have h0 : ∀ᵐ w ∂PL, w.val 0 = 0 := by
    filter_upwards [P162.rawCauchy_spec.2.1.zero, P162.rawCauchy_spec.2.2.1.zero] with w h1 h2
    exact Prod.ext h1 h2
  have key := tendsto_lintegral_of_dominated_convergence (μ := PL)
    (F := fun n w => gauge (w.val (b n))) (f := fun _ => 0) (fun _ => 1)
    (fun n => continuous_gauge.measurable.comp (measurable_val _))
    (fun n => ae_of_all _ fun w => gauge_le_one _) (by simp) ?_
  · simpa using key
  · filter_upwards [h0] with w hw
    have h1 : Tendsto w.val (𝓝[>] 0) (𝓝 (w.val 0)) := w.2.isRightContinuous 0
    have h2 : Tendsto (fun n => w.val (b n)) atTop (𝓝 (w.val 0)) :=
      h1.comp (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall hb⟩)
    have h3 := (continuous_gauge.tendsto _).comp h2
    rw [hw] at h3
    have e : gauge 0 = 0 := by simp [gauge]
    rw [e] at h3
    exact h3

/-- The glued path tends to the end value at the end. -/
theorem left_end {T : ℝ≥0} (hT : 0 < T) (z : ℝ × ℝ) :
    ∀ᵐ p ∂pairMeasure T z, Tendsto (conc T p).val (𝓝[<] (T + T)) (𝓝 z) := by
  let b : ℕ → ℝ≥0 := fun n => T / (n + 1)
  have hb : ∀ n, 0 < b n := fun n => by positivity
  have hbT : ∀ n, b n ≤ T := fun n => div_le_self zero_le (le_add_of_nonneg_left zero_le)
  have hb0 : Tendsto b atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    have := (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp [b]
  have hm : ∀ n, Measurable fun p : X × X => gauge (z - (conc T p).val (T + T - b n)) := fun n =>
    continuous_gauge.measurable.comp
      (measurable_const.sub ((measurable_val _).comp (measurable_conc T)))
  have hlim : Tendsto (fun n => ∫⁻ p, gauge (z - (conc T p).val (T + T - b n)) ∂pairMeasure T z)
      atTop (𝓝 0) := by
    have hc1 : (rho (T + T : ℝ≥0) z)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2
      (rho_ne_zero (NNReal.coe_pos.2 (by positivity)) z)
    have h1 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (gauge_raw_tendsto hb hb0)
      (Or.inr (ENNReal.ofReal_ne_top (r := 1 / (Real.pi * T / 2) * (1 / (Real.pi * T / 2))))))
      (Or.inr hc1)
    simp only [mul_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => gauge_mean_le hT (hb n) (hbT n) z
  have hF : ∫⁻ p, liminf (fun n => gauge (z - (conc T p).val (T + T - b n))) atTop
      ∂pairMeasure T z = 0 :=
    le_antisymm ((lintegral_liminf_le hm).trans hlim.liminf_eq.le) zero_le
  filter_upwards [(lintegral_eq_zero_iff (Measurable.liminf hm)).1 hF] with p hp
  obtain ⟨l, hl⟩ := (conc T p).2.tendsto_nhdsLT (T + T)
  have hs : Tendsto (fun n => T + T - b n) atTop (𝓝[<] (T + T)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (tendsto_const_nhds (x := T + T)).sub hb0
      simpa using this
    · exact tsub_lt_self (by positivity) (hb n)
  have h1 : Tendsto (fun n => gauge (z - (conc T p).val (T + T - b n))) atTop (𝓝 (gauge (z - l))) :=
    (continuous_gauge.tendsto _).comp (tendsto_const_nhds.sub (hl.comp hs))
  have h2 : gauge (z - l) = 0 := h1.liminf_eq.symm.trans hp
  rw [sub_eq_zero.1 (gauge_eq_zero h2)]
  exact hl

end CriticalFK.P443
