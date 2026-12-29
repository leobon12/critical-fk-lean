import CriticalFK.P35Drift

/-! P35: the window formula when the drift tends to zero. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P35
open MoT MoT.S04L1 MoT.S04B2 MoT.S24N8A MoT.Pf.S24_N7

/-- One side without drift. -/
def side0 (y : ℝ) (S : ℝ≥0) (w : HalfPath) : ℝ≥0∞ :=
  (alive S).indicator (fun x => ENNReal.ofReal (x S)) (lin 2 0 y w)

def windowInt0 (G : C(ℝ, ℝ) → ℝ≥0) (S : ℝ≥0) (B : ℝ) (q : ℝ × (HalfPath × HalfPath)) : ℝ≥0∞ :=
  side0 q.1 S q.2.1 * side0 q.1 S q.2.2 * G (depth B (lin 2 0 q.1 q.2.1, lin 2 0 q.1 q.2.2))

theorem srv_le {a z : ℝ} (ha : 0 < a) : srv 2 a z / a ≤ z := by
  rw [div_le_iff₀ ha]
  have h := Real.add_one_le_exp (-2 * a * z / 2)
  unfold srv
  nlinarith

theorem le_srv {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) : z / (1 + a * z) ≤ srv 2 a z / a := by
  have h := Real.add_one_le_exp (a * z)
  have h1 : (0 : ℝ) < 1 + a * z := by positivity
  have h2 : Real.exp (-2 * a * z / 2) ≤ (1 + a * z)⁻¹ := by
    rw [show -2 * a * z / 2 = -(a * z) by ring, Real.exp_neg]
    exact inv_anti₀ h1 (by linarith)
  rw [div_le_div_iff₀ h1 ha]
  unfold srv
  have h3 : (1 + a * z)⁻¹ * (1 + a * z) = 1 := inv_mul_cancel₀ h1.ne'
  nlinarith [mul_le_mul_of_nonneg_right h2 h1.le]

theorem lin_apply (a y : ℝ) (w : HalfPath) (t : ℝ≥0) : lin 2 a y w t = y + √2 * w t + a * t := rfl

theorem continuous_lin_drift (y : ℝ) (w : HalfPath) : Continuous fun a : ℝ => lin 2 a y w := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun p : ℝ × ℝ≥0 => y + √2 * w p.2 + p.1 * p.2
  fun_prop

/-- The one-sided weights converge, when the driftless path does not just touch zero. -/
theorem tendsto_side {y : ℝ} {S : ℝ≥0} {w : HalfPath}
    (h : (∃ ε > 0, ∀ t ≤ S, ε ≤ y + √2 * w t) ∨ ∃ t ≤ S, y + √2 * w t < 0) {e : ℕ → ℝ} (he : ∀ n, 0 < e n)
    (hl : Tendsto e atTop (𝓝 0)) : Tendsto (fun n => side (e n) y S w) atTop (𝓝 (side0 y S w)) := by
  rcases h with ⟨ε, hε, h⟩ | ⟨t, htS, ht⟩
  · have h1 : ∀ n, lin 2 (e n) y w ∈ alive S := fun n t ht => by
      rw [lin_apply]
      have := h t ht
      have h2 : 0 ≤ e n * (t : ℝ) := mul_nonneg (he n).le t.2
      linarith
    have h0 : lin 2 0 y w ∈ alive S := fun t ht => by
      rw [lin_apply]; have := h t ht; linarith
    have e1 : ∀ n, side (e n) y S w = ENNReal.ofReal (srv 2 (e n) (lin 2 (e n) y w S) / e n) := fun n =>
      indicator_of_mem (h1 n) _
    have e0 : side0 y S w = ENNReal.ofReal (lin 2 0 y w S) := indicator_of_mem h0 _
    simp only [e1]
    rw [e0]
    refine ENNReal.tendsto_ofReal ?_
    have hz : Tendsto (fun n => lin 2 (e n) y w S) atTop (𝓝 (lin 2 0 y w S)) :=
      ((continuous_eval_const S).tendsto _).comp (((continuous_lin_drift y w).tendsto 0).comp hl)
    have hz2 : Tendsto (fun n => lin 2 (e n) y w S / (1 + e n * lin 2 (e n) y w S)) atTop (𝓝 (lin 2 0 y w S)) := by
      have := hz.div (tendsto_const_nhds.add (hl.mul hz) : Tendsto (fun n => 1 + e n * lin 2 (e n) y w S) atTop _)
        (by simp : (1 : ℝ) + 0 * lin 2 0 y w S ≠ 0)
      rw [zero_mul, add_zero, div_one] at this
      exact this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hz2 hz (fun n => le_srv (he n) (h1 n S le_rfl).le) fun n => srv_le (he n)
  · have h0 : side0 y S w = 0 := indicator_of_notMem (fun h => by
      have := h t htS; rw [lin_apply] at this; linarith) _
    rw [h0]
    have hz : Tendsto (fun n => y + √2 * w t + e n * t) atTop (𝓝 (y + √2 * w t + 0 * t)) :=
      tendsto_const_nhds.add (hl.mul_const _)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz.eventually_lt_const (show y + √2 * w t + 0 * (t : ℝ) < 0 by linarith)] with n hn
    exact (indicator_of_notMem (fun h => by
      have := h t htS; rw [lin_apply] at this; linarith) _).symm

theorem side_le {a y : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (S : ℝ≥0) (w : HalfPath) :
    side a y S w ≤ ENNReal.ofReal (|y| + 2 * |w S| + S) := by
  unfold side
  refine indicator_apply_le' (fun _ => ?_) fun _ => zero_le
  refine ENNReal.ofReal_le_ofReal ((srv_le ha).trans ?_)
  rw [lin_apply]
  have h1 : √2 * w S ≤ 2 * |w S| := by
    have h2 : √2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
    calc √2 * w S ≤ √2 * |w S| := mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg 2)
      _ ≤ 2 * |w S| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have h3 : a * (S : ℝ) ≤ S := mul_le_of_le_one_left S.2 ha1
  linarith [le_abs_self y]

theorem side_ne_zero {a y : ℝ} {S : ℝ≥0} {w : HalfPath} (hw : w 0 = 0) (h : side a y S w ≠ 0) : 0 < y := by
  by_contra hy
  refine h (indicator_of_notMem (fun h' => hy ?_) _)
  have := h' 0 zero_le
  rw [lin_apply, hw] at this
  simpa using this

/-- First moments of the values at `S`. -/
theorem lintegral_bound (S : ℝ≥0) (K : ℝ) (hK : 0 ≤ K) :
    ∫⁻ w : HalfPath, ENNReal.ofReal (K + 2 * |w S| + S) ∂MoT.wiener < ∞ := by
  have hi : Integrable (fun w : HalfPath => K + 2 * |w S| + S) MoT.wiener :=
    ((integrable_const K).add ((pre_wiener.integrable_eval S).abs.const_mul 2)).add (integrable_const _)
  exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w => by positivity)).1 hi.2)

/-- For almost all starting points the driftless path does not just touch zero. -/
theorem ae_level_prod (S : ℝ≥0) {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ] (i : α → HalfPath) (hi : Measurable i) :
    ∀ᵐ q ∂((volume : Measure ℝ).prod μ),
    (∃ ε > 0, ∀ t ≤ S, ε ≤ q.1 + √2 * i q.2 t) ∨ ∃ t ≤ S, q.1 + √2 * i q.2 t < 0 := by
  have mm : MeasurableSet {q : ℝ × α |
      (∃ ε > 0, ∀ t ≤ S, ε ≤ q.1 + √2 * i q.2 t) ∨ ∃ t ≤ S, q.1 + √2 * i q.2 t < 0} := by
    have ml : Measurable fun q : ℝ × α => lin 2 0 q.1 (i q.2) :=
      measurable_lin2 0 measurable_fst (hi.comp measurable_snd)
    have h1 : {q : ℝ × α | (∃ ε > 0, ∀ t ≤ S, ε ≤ q.1 + √2 * i q.2 t) ∨ ∃ t ≤ S, q.1 + √2 * i q.2 t < 0} =
        (fun q : ℝ × α => lin 2 0 q.1 (i q.2)) ⁻¹' (alive S ∪ {x | ∃ t ≤ S, x t < 0}) := by
      ext q
      have hx (t : ℝ≥0) : lin 2 0 q.1 (i q.2) t = q.1 + √2 * i q.2 t := by rw [lin_apply]; ring
      simp only [mem_preimage, mem_union]
      constructor
      · rintro (⟨ε, hε, h⟩ | ⟨t, ht, h⟩)
        · exact Or.inl fun t ht => by rw [hx]; exact hε.trans_le (h t ht)
        · exact Or.inr ⟨t, ht, by rw [hx]; exact h⟩
      · rintro (h | ⟨t, ht, h⟩)
        · obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := S)).exists_isMinOn
            ⟨0, le_rfl, zero_le⟩ (lin 2 0 q.1 (i q.2)).continuous.continuousOn
          exact Or.inl ⟨_, h t₀ ht₀.2, fun t ht => by rw [← hx]; exact hmin ⟨zero_le, ht⟩⟩
        · exact Or.inr ⟨t, ht, by rw [← hx]; exact h⟩
    rw [h1]
    refine ml ((measurableSet_alive S).union (IsOpen.measurableSet ?_))
    have : {x : HalfPath | ∃ t ≤ S, x t < 0} = ⋃ t ∈ Iic S, (fun x : HalfPath => x t) ⁻¹' Iio 0 := by ext x; simp
    rw [this]
    exact isOpen_biUnion fun t _ => isOpen_Iio.preimage (continuous_eval_const t)
  rw [Measure.ae_prod_iff_ae_ae mm] 
  have h2 := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := μ) (p := fun y z =>
    (∃ ε > 0, ∀ t ≤ S, ε ≤ y + √2 * i z t) ∨ ∃ t ≤ S, y + √2 * i z t < 0) mm).2
  exact h2 (ae_of_all _ fun z => ae_level S (√2 • i z))

theorem limit_right (B : ℝ) {G : C(ℝ, ℝ) → ℝ≥0} {S : ℝ≥0} {L : ℝ} {C : ℝ≥0} (hG : IsTest G S L C) {e : ℕ → ℝ}
    (he : ∀ n, 0 < e n) (he1 : ∀ n, e n ≤ 1) (hl : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ q, windowInt G S B (e n) q ∂((volume : Measure ℝ).prod W2)) atTop
      (𝓝 (∫⁻ q, windowInt0 G S B q ∂((volume : Measure ℝ).prod W2))) := by
  set K : ℝ := |B| + |L| with hK
  have hK0 : 0 ≤ K := by positivity
  let D : ℝ × (HalfPath × HalfPath) → ℝ≥0∞ := fun q => (Icc 0 K).indicator 1 q.1 *
    (ENNReal.ofReal (Real.exp (K + |B|)) * C * (ENNReal.ofReal (K + 2 * |q.2.1 S| + S) * ENNReal.ofReal (K + 2 * |q.2.2 S| + S)))
  have hz : ∀ᵐ q ∂((volume : Measure ℝ).prod W2), q.2.1 0 = 0 ∧ q.2.2 0 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae W2_zero
  refine tendsto_lintegral_of_dominated_convergence D (fun n => measurable_windowInt hG.meas S B (e n)) (fun n => ?_) ?_ ?_
  · filter_upwards [hz] with q hq
    by_cases h0 : windowInt G S B (e n) q = 0
    · rw [h0]; exact zero_le
    have hne : side (e n) q.1 S q.2.1 ≠ 0 ∧ G (depth B (lin 2 (e n) q.1 q.2.1, lin 2 (e n) q.1 q.2.2)) ≠ 0 := by
      constructor
      · intro h; exact h0 (by simp [windowInt, h])
      · intro h; exact h0 (by simp [windowInt, h])
    have hy : 0 < q.1 := side_ne_zero hq.1 hne.1
    have hy2 : q.1 < B + L := by
      by_contra hc
      refine hne.2 (hG.low _ ?_)
      rw [depth_right B _ le_rfl]
      simp only [Real.toNNReal_zero, lin_apply, hq.1]
      simp only [mul_zero, add_zero, NNReal.coe_zero]
      linarith
    have hyK : q.1 ≤ K := by rw [hK]; linarith [le_abs_self B, le_abs_self L]
    have hexp : ENNReal.ofReal (Real.exp (-(e n * (B - q.1)))) ≤ ENNReal.ofReal (Real.exp (K + |B|)) := by
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h1 : -(e n * (B - q.1)) ≤ e n * |B - q.1| := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le (B - q.1)) (he n).le
        linarith
      have h2 : e n * |B - q.1| ≤ |B - q.1| := mul_le_of_le_one_left (abs_nonneg _) (he1 n)
      have h3 : |B - q.1| ≤ |B| + |q.1| := abs_sub _ _
      rw [abs_of_pos hy] at h3
      linarith
    have hs (w : HalfPath) : side (e n) q.1 S w ≤ ENNReal.ofReal (K + 2 * |w S| + S) :=
      (side_le (he n) (he1 n) S w).trans (ENNReal.ofReal_le_ofReal (by rw [abs_of_pos hy]; linarith))
    have hGb : (G (depth B (lin 2 (e n) q.1 q.2.1, lin 2 (e n) q.1 q.2.2)) : ℝ≥0∞) ≤ C := by exact_mod_cast hG.bound _
    simp only [D]
    rw [indicator_of_mem (show q.1 ∈ Icc 0 K from ⟨hy.le, hyK⟩), Pi.one_apply, one_mul]
    calc windowInt G S B (e n) q ≤ ENNReal.ofReal (Real.exp (K + |B|)) *
          (ENNReal.ofReal (K + 2 * |q.2.1 S| + S) * ENNReal.ofReal (K + 2 * |q.2.2 S| + S) * C) :=
          mul_le_mul' hexp (mul_le_mul' (mul_le_mul' (hs _) (hs _)) hGb)
      _ = _ := by ring
  · have m1 : Measurable fun w : HalfPath => ENNReal.ofReal (K + 2 * |w S| + S) := by
      have h := measurable_eval S
      exact (((h.abs).const_mul 2).const_add K |>.add_const _).ennreal_ofReal
    have hp : ∫⁻ z : HalfPath × HalfPath, ENNReal.ofReal (K + 2 * |z.1 S| + S) * ENNReal.ofReal (K + 2 * |z.2 S| + S) ∂W2 < ∞ := by
      rw [W2, lintegral_prod_mul m1.aemeasurable m1.aemeasurable]
      exact ENNReal.mul_lt_top (lintegral_bound S K hK0) (lintegral_bound S K hK0)
    have m2 : Measurable fun z : HalfPath × HalfPath => ENNReal.ofReal (K + 2 * |z.1 S| + S) * ENNReal.ofReal (K + 2 * |z.2 S| + S) :=
      (m1.comp measurable_fst).mul (m1.comp measurable_snd)
    have e1 : ∫⁻ q, D q ∂((volume : Measure ℝ).prod W2) = (∫⁻ y, (Icc 0 K).indicator 1 y ∂(volume : Measure ℝ)) *
        ∫⁻ z : HalfPath × HalfPath, ENNReal.ofReal (Real.exp (K + |B|)) * C *
          (ENNReal.ofReal (K + 2 * |z.1 S| + S) * ENNReal.ofReal (K + 2 * |z.2 S| + S)) ∂W2 :=
      lintegral_prod_mul (measurable_one.indicator measurableSet_Icc).aemeasurable (m2.const_mul _).aemeasurable
    rw [e1, lintegral_indicator_one measurableSet_Icc, lintegral_const_mul _ m2]
    refine ENNReal.mul_ne_top ?_ (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top) hp.ne)
    exact measure_Icc_lt_top.ne
  · filter_upwards [hz, ae_level_prod S W2 Prod.fst measurable_fst, ae_level_prod S W2 Prod.snd measurable_snd] with q hq h1 h2
    have t1 := tendsto_side h1 he hl
    have t2 := tendsto_side h2 he hl
    have tG : Tendsto (fun n => (G (depth B (lin 2 (e n) q.1 q.2.1, lin 2 (e n) q.1 q.2.2)) : ℝ≥0∞)) atTop
        (𝓝 (G (depth B (lin 2 0 q.1 q.2.1, lin 2 0 q.1 q.2.2)))) := by
      refine ENNReal.tendsto_coe.2 ?_
      have hc : Continuous fun a : ℝ => G (depth B (lin 2 a q.1 q.2.1, lin 2 a q.1 q.2.2)) :=
        hG.cont.comp ((continuous_depth B).comp ((continuous_lin_drift _ _).prodMk (continuous_lin_drift _ _)))
      exact (hc.tendsto 0).comp hl
    have tE : Tendsto (fun n => ENNReal.ofReal (Real.exp (-(e n * (B - q.1))))) atTop (𝓝 1) := by
      have : Continuous fun a : ℝ => ENNReal.ofReal (Real.exp (-(a * (B - q.1)))) := ENNReal.continuous_ofReal.comp (by fun_prop)
      have h := (this.tendsto 0).comp hl
      rw [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one] at h
      exact h
    have f0 : ∀ w, side0 q.1 S w ≠ ∞ := fun w => by
      unfold side0 indicator; split_ifs <;> simp
    have t12 := ENNReal.Tendsto.mul t1 (Or.inr (f0 _)) t2 (Or.inr (f0 _))
    have t3 := ENNReal.Tendsto.mul t12 (Or.inr ENNReal.coe_ne_top) tG (Or.inr (ENNReal.mul_ne_top (f0 _) (f0 _)))
    have t4 := ENNReal.Tendsto.mul tE (Or.inl one_ne_zero) t3 (Or.inr ENNReal.one_ne_top)
    rw [one_mul] at t4
    exact t4

end CriticalFK.P35
