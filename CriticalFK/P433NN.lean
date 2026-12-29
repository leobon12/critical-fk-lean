import CriticalFK.P433Qt

/-! P433, part N: the integrals over the shapes of drift `1/η` converge when `η → 2`, at a fixed length on the left. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal
namespace CriticalFK.P433

variable {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞} {B : ℝ≥0∞} {δ : ℝ}

/-! ## Uniform integrability -/

theorem cut_le {K : ℝ≥0∞} (h0 : K ≠ 0) (ht : K ≠ ⊤) (x : ℝ≥0∞) : x ≤ min x K + x ^ (5 / 4 : ℝ) * K ^ (-(1 / 4) : ℝ) := by
  rcases le_total x K with h | h
  · rw [min_eq_left h]; exact le_self_add
  · refine le_trans ?_ le_add_self
    have hK : K ^ (-(1 / 4) : ℝ) ≠ 0 := by
      rw [ENNReal.rpow_neg]; exact ENNReal.inv_ne_zero.2 (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ht)
    by_cases hx : x = ⊤
    · rw [hx, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.top_mul hK]
    · have hx0 : x ≠ 0 := fun e => h0 (le_antisymm (h.trans e.le) zero_le)
      calc x = x ^ (5 / 4 : ℝ) * x ^ (-(1 / 4) : ℝ) := by rw [← ENNReal.rpow_add _ _ hx0 hx]; norm_num
        _ ≤ _ := by
          refine mul_le_mul_right ?_ _
          rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h (by norm_num))

theorem ui_lim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ≥0∞} {F₀ : Ω → ℝ≥0∞} (mF : ∀ n, AEMeasurable (F n) P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (F₀ ω))) {C : ℝ≥0∞} (hC : C < ⊤) (b : ∀ n, ∫⁻ ω, F n ω ^ (5 / 4 : ℝ) ∂P ≤ C) :
    Tendsto (fun n => ∫⁻ ω, F n ω ∂P) atTop (𝓝 (∫⁻ ω, F₀ ω ∂P)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · calc ∫⁻ ω, F₀ ω ∂P = ∫⁻ ω, liminf (fun n => F n ω) atTop ∂P := lintegral_congr_ae (h.mono fun ω h => h.liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le' mF
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε hf => ?_
    have hε' : (0 : ℝ≥0∞) < ε := ENNReal.coe_pos.2 hε
    have h1 : Tendsto (fun k : ℕ => C * ((k + 1 : ℕ) : ℝ≥0∞) ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ≥0∞) ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) := by
        have h3 : Tendsto (fun x : ℝ≥0∞ => x ^ (-(1 / 4) : ℝ)) (𝓝 ⊤) (𝓝 0) := by
          have := (ENNReal.continuous_rpow_const (y := (-(1 / 4) : ℝ))).tendsto ⊤
          rwa [ENNReal.top_rpow_of_neg (by norm_num)] at this
        exact h3.comp (ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1))
      simpa using ENNReal.Tendsto.const_mul h2 (Or.inr hC.ne)
    obtain ⟨k, hk⟩ := (h1.eventually (gt_mem_nhds hε')).exists
    set K : ℝ≥0∞ := ((k + 1 : ℕ) : ℝ≥0∞) with hK
    have hK0 : K ≠ 0 := by rw [hK]; exact_mod_cast Nat.succ_ne_zero k
    have hKt : K ≠ ⊤ := ENNReal.natCast_ne_top _
    have t1 : Tendsto (fun n => ∫⁻ ω, min (F n ω) K ∂P) atTop (𝓝 (∫⁻ ω, min (F₀ ω) K ∂P)) :=
      tendsto_lintegral_of_dominated_convergence' (fun _ => K) (fun n => (mF n).min aemeasurable_const) (fun n => ae_of_all _ fun ω => min_le_right _ _)
        (by simpa using hKt) (h.mono fun ω h => h.min tendsto_const_nhds)
    have le : ∀ n, ∫⁻ ω, F n ω ∂P ≤ ∫⁻ ω, min (F n ω) K ∂P + ε := fun n => by
      refine (lintegral_mono fun ω => cut_le hK0 hKt (F n ω)).trans ?_
      rw [lintegral_add_left' ((mF n).min aemeasurable_const), lintegral_mul_const'' _ ((mF n).pow_const _)]
      exact add_le_add le_rfl ((mul_le_mul_left (b n) _).trans hk.le)
    have t2 := t1.add_const (ε : ℝ≥0∞)
    calc _ ≤ limsup (fun n => ∫⁻ ω, min (F n ω) K ∂P + ε) atTop := limsup_le_limsup (Eventually.of_forall le)
      _ = ∫⁻ ω, min (F₀ ω) K ∂P + ε := t2.limsup_eq
      _ ≤ _ := add_le_add (lintegral_mono fun ω => min_le_left _ _) le_rfl

/-! ## The moment of the length on the left -/

theorem lf_mom : ∃ (g : ℝ) (C : ℝ≥0∞), g ∈ Ico (19 / 10 : ℝ) 2 ∧ C < ⊤ ∧ ∀ η ∈ Ioo g 2, ∫⁻ ω, lf η (hl (1 / η) η ω) ^ (3 / 4 : ℝ) ∂S04.stripNoiseLaw ≤ C := by
  obtain ⟨B, g, hg, hB⟩ := scale_bd
  obtain ⟨g₂, hg₂, ⟨CB, hCB, b1⟩, -⟩ := P283.pack P149.local_chaos 1
  refine ⟨max (19 / 10) (max g g₂), ENNReal.ofReal B ^ (3 / 4 : ℝ) * CB, ⟨le_max_left _ _, max_lt (by norm_num) (max_lt hg.2 hg₂.2)⟩,
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) hCB, fun η hη => ?_⟩
  simp only [mem_Ioo, max_lt_iff] at hη
  obtain ⟨⟨e0, e1, e2⟩, e4⟩ := hη
  have h34 : (0 : ℝ) ≤ 3 / 4 := by norm_num
  have hc : 1 / η ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩
  have k1 : ∀ ω, lf η (hl (1 / η) η ω) ^ (3 / 4 : ℝ) ≤ ENNReal.ofReal B ^ (3 / 4 : ℝ) * P283.leM η (1 / η) ω univ ^ (3 / 4 : ℝ) := fun ω => by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ h34]
    refine ENNReal.rpow_le_rpow ((measure_mono (subset_univ _)).trans ?_) h34
    show ENNReal.ofReal (S04.boundaryScale η) * P283.leM η (1 / η) ω univ ≤ _
    gcongr
    exact hB η ⟨e1, e4⟩
  refine (lintegral_mono k1).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg h34 ENNReal.ofReal_ne_top).ne]
  exact mul_le_mul' le_rfl (b1 η ⟨e2, e4.le⟩ _ hc)

/-- The integrand. -/
def Nf (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (η a f : ℝ) (ω : S04.StripNoise) : ℝ≥0∞ :=
  lf η (hl a η ω) ^ (2 * a / η) * JJ χ G η (shift (hl a η ω) (2 / η * Real.log (f / (lf η (hl a η ω)).toReal)))

theorem mNf {η a : ℝ} (hη : η ∈ Ioo (0 : ℝ) 2) (ha : 0 < a) (hχ : Measurable χ) (hG : Measurable G) (f : ℝ) : AEMeasurable (Nf χ G η a f) S04.stripNoiseLaw := by
  have m1 : Measurable fun ω => lf η (hl a η ω) := measurable_lf.comp (P283.measurable_hl a η)
  have m2 : Measurable fun ω => shift (hl a η ω) (2 / η * Real.log (f / (lf η (hl a η ω)).toReal)) :=
    S04C3.meas_shift (P283.measurable_hl a η) ((Real.measurable_log.comp (measurable_const.div m1.ennreal_toReal)).const_mul _)
  have m3 : Measurable fun ω => lf η (hl a η ω) ^ (2 * a / η) * JB χ G η (shift (hl a η ω) (2 / η * Real.log (f / (lf η (hl a η ω)).toReal))) :=
    (m1.pow_const _).mul ((measurable_JB hχ hG).comp m2)
  refine m3.aemeasurable.congr ?_
  have h : ∀ᵐ ω ∂S04.stripNoiseLaw, Fi η (hl a η ω) := ae_Fi_hl hη ha
  refine h.mono fun ω F => ?_
  show _ = lf η (hl a η ω) ^ (2 * a / η) * JJ χ G η _
  rw [JJ_eq hη (F.shift hη _)]

theorem p_mem {η : ℝ} (h : η ∈ Ioo (19 / 10 : ℝ) 2) : 0 ≤ 2 * (1 / η) / η ∧ 2 * (1 / η) / η * (5 / 4) ≤ 3 / 4 := by
  have h0 : 0 < η := by linarith [h.1]
  refine ⟨by positivity, ?_⟩
  have e : 2 * (1 / η) / η * (5 / 4) = 5 / 2 / (η * η) := by field_simp; norm_num
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith [h.1]

/-- The bounds. -/
theorem nf_bd (T : Tq χ G B δ) {η f : ℝ} (hη : η ∈ Ioo (19 / 10 : ℝ) 2) {ω : S04.StripNoise} (F : Fi η (hl (1 / η) η ω)) :
    Nf χ G η (1 / η) f ω ^ (5 / 4 : ℝ) ≤ (1 + lf η (hl (1 / η) η ω) ^ (3 / 4 : ℝ)) * (∫⁻ b, (Icc δ δ⁻¹).indicator (fun _ => B) b) ^ (5 / 4 : ℝ) ∧
    Nf χ G η (1 / η) f ω ≤ (1 + lf η (hl (1 / η) η ω) ^ (3 / 4 : ℝ)) * ∫⁻ b, (Icc δ δ⁻¹).indicator (fun _ => B) b := by
  have h0 : 0 < η := by linarith [hη.1]
  have hη' : η ∈ Ioo (0 : ℝ) 2 := ⟨h0, hη.2⟩
  obtain ⟨p0, p1⟩ := p_mem hη
  have F' := F.shift hη' (2 / η * Real.log (f / (lf η (hl (1 / η) η ω)).toReal))
  have hJ := jj_le T h0.ne' (F'.lt hη') (F'.dif hη')
  constructor
  · unfold Nf
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    exact mul_le_mul' (rpow_small (by positivity) p1) (ENNReal.rpow_le_rpow hJ (by norm_num))
  · exact mul_le_mul' (rpow_small p0 (by linarith)) hJ

theorem nn_bd : ∃ (g : ℝ) (C : ℝ≥0∞), g ∈ Ico (19 / 10 : ℝ) 2 ∧ C < ⊤ ∧ ∀ η ∈ Ioo g 2, ∀ (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (B : ℝ≥0∞) (δ : ℝ), Tq χ G B δ → ∀ f,
    NN χ G η (1 / η) f ≤ C * ∫⁻ b, (Icc δ δ⁻¹).indicator (fun _ => B) b ∧
    ∫⁻ ω, Nf χ G η (1 / η) f ω ^ (5 / 4 : ℝ) ∂S04.stripNoiseLaw ≤ C * (∫⁻ b, (Icc δ δ⁻¹).indicator (fun _ => B) b) ^ (5 / 4 : ℝ) := by
  obtain ⟨g, C, hg, hC, h⟩ := lf_mom
  have hP : IsProbabilityMeasure S04.stripNoiseLaw := by unfold S04.stripNoiseLaw; infer_instance
  refine ⟨g, 1 + C, hg, ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hC⟩, fun η hη χ G B δ T f => ?_⟩
  have h9 : η ∈ Ioo (19 / 10 : ℝ) 2 := ⟨hg.1.trans_lt hη.1, hη.2⟩
  have h0 : 0 < η := by linarith [h9.1]
  have hη' : η ∈ Ioo (0 : ℝ) 2 := ⟨h0, hη.2⟩
  have hF : ∀ᵐ ω ∂S04.stripNoiseLaw, Fi η (hl (1 / η) η ω) := ae_Fi_hl hη' (one_div_pos.2 h0)
  have m1 : Measurable fun ω => lf η (hl (1 / η) η ω) ^ (3 / 4 : ℝ) := (measurable_lf.comp (P283.measurable_hl _ η)).pow_const _
  have e : ∀ D : ℝ≥0∞, ∫⁻ ω, (1 + lf η (hl (1 / η) η ω) ^ (3 / 4 : ℝ)) * D ∂S04.stripNoiseLaw ≤ (1 + C) * D := fun D => by
    have m2 : Measurable fun ω => 1 + lf η (hl (1 / η) η ω) ^ (3 / 4 : ℝ) := measurable_const.add m1
    rw [lintegral_mul_const _ m2, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    exact mul_le_mul' (add_le_add le_rfl (h η hη)) le_rfl
  constructor
  · exact (lintegral_mono_ae (hF.mono fun ω F => (nf_bd T h9 F).2)).trans (e _)
  · exact (lintegral_mono_ae (hF.mono fun ω F => (nf_bd T h9 F).1)).trans (e _)

/-- **Convergence for one sample.** -/
theorem nf_tend (T : Tq χ G B δ) {η : ℕ → ℝ} (h9 : ∀ n, η n ∈ Ioo (19 / 10 : ℝ) 2) (h2 : Tendsto η atTop (𝓝 2)) {ω : S04.StripNoise}
    (C : Cv η (fun n => 1 / η n) (1 / 2) ω) (F : ∀ n, Fi (η n) (hl (1 / η n) (η n) ω)) (M : ∀ c : ℝ, P435.Mv (shift (hl (1 / 2) 2 ω) c)) {f : ℝ} (hf : 0 < f) :
    Tendsto (fun n => Nf χ G (η n) (1 / η n) f ω) atTop (𝓝 (Nf χ G 2 (1 / 2) f ω)) := by
  have hη : ∀ n, η n ∈ Ioo (0 : ℝ) 2 := fun n => ⟨by linarith [(h9 n).1], (h9 n).2⟩
  have M0 : P435.Mv (hl (1 / 2) 2 ω) := by have := M 0; rwa [S11T.shift_zero] at this
  have fL := C.dif.fin.1
  have dL : Dif (fv (ln 2 (hl (1 / 2) 2 ω)) : Measure ℝ) := by rw [fv_coe fL]; exact C.dif
  -- the left lengths
  have t1 : Tendsto (fun n => lf (η n) (hl (1 / η n) (η n) ω)) atTop (𝓝 (lf 2 (hl (1 / 2) 2 ω))) := by
    have := tendsto_set dL.atom C.ln (fr_iio 0)
    simp only [fv_coe fL, fun n => fv_coe (C.lnf n)] at this
    exact this
  have l0 : lf 2 (hl (1 / 2) 2 ω) ≠ 0 := (C.dif.supp _ isOpen_Iio ⟨-1, by norm_num⟩).ne'
  have lt : lf 2 (hl (1 / 2) 2 ω) ≠ ⊤ := ((measure_mono (subset_univ _)).trans_lt fL).ne
  have r1 := (ENNReal.tendsto_toReal lt).comp t1
  have r0 : (lf 2 (hl (1 / 2) 2 ω)).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨l0, lt⟩
  -- the constants
  set m : ℕ → ℝ := fun n => 2 / η n * Real.log (f / (lf (η n) (hl (1 / η n) (η n) ω)).toReal) with hm
  set m₀ : ℝ := 2 / 2 * Real.log (f / (lf 2 (hl (1 / 2) 2 ω)).toReal) with hm₀
  have tm : Tendsto m atTop (𝓝 m₀) := by
    have a1 : Tendsto (fun n => 2 / η n) atTop (𝓝 (2 / 2)) := tendsto_const_nhds.div h2 two_ne_zero
    have a2 : Tendsto (fun n => f / (lf (η n) (hl (1 / η n) (η n) ω)).toReal) atTop (𝓝 (f / (lf 2 (hl (1 / 2) 2 ω)).toReal)) := tendsto_const_nhds.div r1 r0
    exact a1.mul ((Real.continuousAt_log (div_ne_zero hf.ne' r0)).tendsto.comp a2)
  have s1 : Tendsto (fun n => (Real.exp (η n / 2 * m n)).toNNReal) atTop (𝓝 (Real.exp m₀).toNNReal) := by
    refine (continuous_real_toNNReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ?_)
    simpa using (h2.div_const 2).mul tm
  have s2 : Tendsto (fun n => (Real.exp (η n * m n)).toNNReal) atTop (𝓝 (Real.exp (2 * m₀)).toNNReal) :=
    (continuous_real_toNNReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp (h2.mul tm))
  have a0 := C.arf
  have cL : Tendsto (fun n => fv (ln (η n) (shift (hl (1 / η n) (η n) ω) (m n)))) atTop (𝓝 (fv (ln 2 (shift (hl (1 / 2) 2 ω) m₀)))) := by
    rw [ln_two_shift, fv_scale (Real.exp_pos _) fL]
    refine (s1.smul C.ln).congr fun n => ?_
    rw [ln_shift (hη n) (F n).edge, fv_scale (Real.exp_pos _) (C.lnf n)]
  have cA : Tendsto (fun n => fv (ar (η n) (shift (hl (1 / η n) (η n) ω) (m n)))) atTop (𝓝 (fv (ar 2 (shift (hl (1 / 2) 2 ω) m₀)))) := by
    rw [ar_two_shift M0.area.good, fv_scale (Real.exp_pos _) a0]
    refine (s2.smul C.ar).congr fun n => ?_
    rw [ar_shift (hη n) (F n).area, fv_scale (Real.exp_pos _) (C.aref n)]
  have cK : P99.Conv (fun n => shift (hl (1 / η n) (η n) ω) (m n)) (shift (hl (1 / 2) 2 ω) m₀) := fun φ => by
    simp only [shift_app]
    exact (C.fld φ).add (tm.mul_const _)
  have F' := fun n => (F n).shift (hη n) (m n)
  have f₀ := fin_univ (M m₀).fl.nice (M m₀).fin
  have d₀ : Dif (ln 2 (shift (hl (1 / 2) 2 ω) m₀)) := by have := dif_two (M m₀).fl f₀; rwa [fv_coe f₀] at this
  have cJ := jj_tend T h2 two_ne_zero (fun n => (hη n).1.ne') cK (fun n => (F' n).lt (hη n)) f₀ (fun n => (F' n).dif (hη n)) d₀ cL cA
  have hJ := (jj_le T two_ne_zero f₀ d₀).trans_lt (dom_fin T)
  -- the powers
  have cp : Tendsto (fun n => lf (η n) (hl (1 / η n) (η n) ω) ^ (2 * (1 / η n) / η n)) atTop (𝓝 (lf 2 (hl (1 / 2) 2 ω) ^ (2 * (1 / 2) / 2 : ℝ))) := by
    have b1 : Tendsto (fun n => 2 * (1 / η n) / η n) atTop (𝓝 (2 * (1 / 2) / 2)) := ((tendsto_const_nhds.div h2 two_ne_zero).const_mul 2).div h2 two_ne_zero
    have b2 := ENNReal.tendsto_ofReal (r1.rpow b1 (Or.inl r0))
    have e : ∀ {x : ℝ≥0∞} (p : ℝ), x ≠ 0 → x ≠ ⊤ → ENNReal.ofReal (x.toReal ^ p) = x ^ p := fun {x} p h1 h2 => by
      rw [← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos h1 h2), ENNReal.ofReal_toReal h2]
    rw [e _ l0 lt] at b2
    refine b2.congr fun n => ?_
    exact e _ (lf_pos (hη n) (F n)).1 (lf_pos (hη n) (F n)).2
  exact ENNReal.Tendsto.mul cp (Or.inr hJ.ne) cJ (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) lt))

/-- **The integrals over the shapes converge.** -/
theorem nn_tend : ∃ g ∈ Ico (19 / 10 : ℝ) 2, ∀ η : ℕ → ℝ, (∀ n, η n ∈ Ioo g 2) → Tendsto η atTop (𝓝 2) → ∃ ms : ℕ → ℕ, StrictMono ms ∧
    ∀ (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (B : ℝ≥0∞) (δ : ℝ), Tq χ G B δ → ∀ f, 0 < f →
      Tendsto (fun j => NN χ G (η (ms j)) (1 / η (ms j)) f) atTop (𝓝 (NN χ G 2 (1 / 2) f)) := by
  obtain ⟨g₁, hg₁, h1⟩ := beads_conv
  obtain ⟨g₂, C, hg₂, hC, h2⟩ := nn_bd
  refine ⟨max g₁ g₂, ⟨hg₂.1.trans (le_max_right _ _), max_lt hg₁.2 hg₂.2⟩, fun η hη ht => ?_⟩
  have m₂ : ∀ n, η n ∈ Ioo g₂ 2 := fun n => ⟨(le_max_right _ _).trans_lt (hη n).1, (hη n).2⟩
  have h9 : ∀ n, η n ∈ Ioo (19 / 10 : ℝ) 2 := fun n => ⟨hg₂.1.trans_lt (m₂ n).1, (m₂ n).2⟩
  have h0 : ∀ n, η n ∈ Ioo (0 : ℝ) 2 := fun n => ⟨by linarith [(h9 n).1], (h9 n).2⟩
  have hP : IsProbabilityMeasure S04.stripNoiseLaw := by unfold S04.stripNoiseLaw; infer_instance
  obtain ⟨ms, hms, k⟩ := h1 η (fun n => ⟨(le_max_left _ _).trans_lt (hη n).1, (hη n).2⟩) ht (fun n => 1 / η n) (1 / 2)
    (fun n => ⟨(one_div_pos.2 (h0 n).1).le, by rw [div_le_one (h0 n).1]; linarith [(h9 n).1]⟩) (tendsto_const_nhds.div ht two_ne_zero)
  refine ⟨ms, hms, fun χ G B δ T f hf => ?_⟩
  refine ui_lim (P := S04.stripNoiseLaw) (F := fun j => Nf χ G (η (ms j)) (1 / η (ms j)) f) (fun j => mNf (h0 _) (one_div_pos.2 (h0 _).1) T.cχ.measurable (cont_meas T.cG) f) ?_
    (ENNReal.mul_lt_top hC (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (dom_fin T).ne)) (fun j => (h2 _ (m₂ _) χ G B δ T f).2)
  have hF : ∀ᵐ ω ∂S04.stripNoiseLaw, ∀ n, Fi (η n) (hl (1 / η n) (η n) ω) := ae_all_iff.2 fun n => ae_Fi_hl (h0 n) (one_div_pos.2 (h0 n).1)
  filter_upwards [k, hF, ae_mv_shape] with ω c1 c2 c3
  exact nf_tend T (fun j => h9 _) (ht.comp hms.tendsto_atTop) c1 (fun j => c2 _) c3 hf

end CriticalFK.P433
