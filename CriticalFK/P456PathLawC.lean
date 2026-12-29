import CriticalFK.P456PathLawB
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # P456. The law of the pieces is the law of the bridge; the formula for one excursion of the bridge -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev BoundedContinuousFunction
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (IsCauchySide IsBridge Masses bridgeLaw)
open P143 (shift back shift_val leftNeBot)

variable {μ : Measure SP} {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {M : ℝ × ℝ → Measure SP} {H : E → ℝ≥0∞}

/-- Properties of the bridge for almost all lengths. -/
lemma ae_bridge (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hb : IsBridge n1 μ M) {S : Set E} (hS : MeasurableSet S)
    (h : ∀ᵐ p ∂volume.restrict S41.quadrant, ∀ᵐ x ∂M p, (p, x) ∈ S) : ∀ᵐ q ∂bridgeLaw n1 M, q ∈ S := by
  refine mem_ae_iff.2 ?_
  have h1 := lint_bridge hn hb.meas hb.prob (measurable_one.indicator hS.compl)
  rw [lintegral_indicator_one hS.compl] at h1
  refine h1.trans (lintegral_eq_zero_of_ae_eq_zero ?_)
  filter_upwards [h] with p hp
  have : ∫⁻ x, Sᶜ.indicator (1 : E → ℝ≥0∞) (p, x) ∂M p = 0 := lintegral_eq_zero_of_ae_eq_zero (hp.mono fun x hx => by simp [hx])
  simp [this]

/-- The path is 0 from the end on. -/
def S0 : Set E := {e | 0 < e.1.2} ∩ ⋂ n, ({e : E | e.1.2 ≤ dq n}ᶜ ∪ {e | e.2.val (dq n) = 0})

lemma measSet_S0 : MeasurableSet S0 := by
  have mT : Measurable fun e : E => e.1.2 := by fun_prop
  exact (measurableSet_lt measurable_const mT).inter (.iInter fun n => (measurableSet_le mT measurable_const).compl.union
    (measurableSet_eq_fun ((meas_at _).comp measurable_snd) measurable_const))

lemma S0_zero {e : E} (h : e ∈ S0) {r : ℝ≥0} (hr : e.1.2 ≤ r) : e.2.val r = 0 := by
  by_contra hne
  have h1 : ∀ᶠ v in 𝓝[>] r, e.2.val v ≠ 0 := (e.2.2.isRightContinuous r).tendsto.eventually (isOpen_ne.mem_nhds hne)
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one r)).1 h1
  obtain ⟨n, hn⟩ := exists_dq hb
  exact hsub hn ((mem_iInter.1 h.2 n).resolve_left (not_not.2 (hr.trans (by exact_mod_cast hn.1.le))))

lemma cutn_tendsto {e : E} (h : e ∈ S0) : Tendsto (fun n => Vr (cutn n e)) atTop (𝓝 (Vr e)) := by
  refine tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 fun m => ?_)
  have hT : 0 < e.1.2 := h.1
  rcases lt_or_ge ((dy m : ℝ≥0) : ℝ) e.1.2 with hl | hl
  · refine tendsto_const_nhds.congr' ?_
    have h1 : Tendsto (fun n : ℕ => (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) atTop (𝓝 0) := (NNReal.continuous_coe.tendsto 0).comp pow_tendsto
    filter_upwards [h1.eventually (gt_mem_nhds (sub_pos.2 hl))] with n hn
    have h2 := (kn_bounds n hT).2
    have h3 : dy m < tn n (kn n e) := by
      have : ((dy m : ℝ≥0) : ℝ) < tn n (kn n e) := by linarith
      exact_mod_cast this
    change _ = if dy m < tn n (kn n e) then e.2.val (dy m) - 0 else 0
    rw [ite_eq_left h3, sub_zero]
  · refine tendsto_const_nhds.congr fun n => ?_
    have h2 := (kn_bounds n hT).1
    have h3 : ¬ dy m < tn n (kn n e) := fun hc => by
      have : ((dy m : ℝ≥0) : ℝ) < tn n (kn n e) := by exact_mod_cast hc
      linarith
    change e.2.val (dy m) = if dy m < tn n (kn n e) then e.2.val (dy m) - 0 else 0
    rw [ite_eq_right h3, S0_zero h hl]

lemma GE.S0 {e : E} (h : GE e) : e ∈ S0 :=
  ⟨h.pT, mem_iInter.2 fun n => or_iff_not_imp_left.2 fun h1 => h.zeroq n (not_not.1 h1)⟩

/-- Measures with one finite weight, equal on functions of the values at dyadic times. -/
lemma eq_of_weight {ρ ρ' : Measure E} (hf : ∫⁻ e, ex2 1 1 e.1 ∂ρ ≠ ⊤) (hf' : ∫⁻ e, ex2 1 1 e.1 ∂ρ' ≠ ⊤)
    (h : ∀ f : W →ᵇ ℝ≥0, ∫⁻ e, f (Vr e) * ex2 1 1 e.1 ∂ρ = ∫⁻ e, f (Vr e) * ex2 1 1 e.1 ∂ρ') : ρ = ρ' := by
  have m1 : ∀ α β, Measurable fun e : E => ex2 α β e.1 := fun α β => (meas_ex2 α β).comp measurable_fst
  have i1 : IsFiniteMeasure (ρ.withDensity fun e => ex2 1 1 e.1) := isFiniteMeasure_withDensity hf
  have i2 : IsFiniteMeasure (ρ'.withDensity fun e => ex2 1 1 e.1) := isFiniteMeasure_withDensity hf'
  have j1 := Measure.isFiniteMeasure_map (ρ.withDensity fun e => ex2 1 1 e.1) Vr
  have j2 := Measure.isFiniteMeasure_map (ρ'.withDensity fun e => ex2 1 1 e.1) Vr
  have e1 : (ρ.withDensity fun e => ex2 1 1 e.1).map Vr = (ρ'.withDensity fun e => ex2 1 1 e.1).map Vr := by
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
    have mf : Measurable fun x : W => (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
    rw [lintegral_map mf meas_Vr, lintegral_map mf meas_Vr]
    have h2 : ∀ ρ : Measure E, ∫⁻ e, (f (Vr e) : ℝ≥0∞) ∂ρ.withDensity (fun e => ex2 1 1 e.1) = ∫⁻ e, f (Vr e) * ex2 1 1 e.1 ∂ρ := fun ρ =>
      (lintegral_withDensity_eq_lintegral_mul _ (m1 1 1) (mf.comp meas_Vr)).trans (lintegral_congr fun e => mul_comm (ex2 1 1 e.1) _)
    rw [h2, h2, h f]
  have e2 : (ρ.withDensity fun e => ex2 1 1 e.1) = ρ'.withDensity fun e => ex2 1 1 e.1 := by
    refine Measure.ext fun A hA => ?_
    obtain ⟨A', hA', rfl⟩ := comap_Vr A hA
    rw [← Measure.map_apply meas_Vr hA', ← Measure.map_apply meas_Vr hA', e1]
  have back : ∀ ρ : Measure E, ∀ G : E → ℝ≥0∞, Measurable G → ∫⁻ e, G e ∂ρ = ∫⁻ e, ex2 (-1) (-1) e.1 * G e ∂ρ.withDensity fun e => ex2 1 1 e.1 := by
    intro ρ G hG
    refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul _ (m1 1 1) ((m1 _ _).mul hG)).symm
    refine lintegral_congr fun e => ?_
    simp only [Pi.mul_apply, ex2]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show -(1 * e.1.1 + 1 * e.1.2) + -(-1 * e.1.1 + -1 * e.1.2) = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  exact Measure.ext_of_lintegral _ fun G hG => by rw [back ρ G hG, back ρ' G hG, e2]

section
variable (h1 : S42.Q10_exponent) (h2 : S42.Q10_unique) (hμ : IsCauchySide μ) (hm : Masses n1 n3 c) (hb : IsBridge n1 μ M)
include h1 h2 hμ hm hb

/-- **The law of the pieces is that of the bridge.** -/
theorem BB_eq : BB μ = ENNReal.ofReal (kc c) • bridgeLaw n1 M := by
  have m1 : Measurable fun e : E => ex2 1 1 e.1 := (meas_ex2 1 1).comp measurable_fst
  have hk : ENNReal.ofReal (kc c) ≠ 0 := (ENNReal.ofReal_pos.2 (kc_pos hm.pos)).ne'
  have a1 : ∀ᵐ e ∂BB μ, e ∈ S0 := (ae_GE hμ).mono fun e he => he.S0
  have a2 : ∀ᵐ e ∂bridgeLaw n1 M, e ∈ S0 := by
    refine ae_bridge hm.meas1 hb measSet_S0 ?_
    filter_upwards [hb.path, ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp hQ
    filter_upwards [hp] with x hx
    exact ⟨hQ.2, mem_iInter.2 fun n => or_iff_not_imp_left.2 fun h => hx.2.2.1 _ (not_not.1 h)⟩
  have f1 : ∫⁻ e, ex2 1 1 e.1 ∂BB μ ≠ ⊤ := LT_ne_top hμ zero_le_one one_pos
  have hcut := fun n {Ψ : E → ℝ≥0∞} (hΨ : Measurable Ψ) => cutn_eq h1 h2 hμ hm hb n hΨ
  have f2 : ∫⁻ e, ex2 1 1 e.1 ∂(ENNReal.ofReal (kc c) • bridgeLaw n1 M) ≠ ⊤ := by
    rw [lintegral_smul_measure, smul_eq_mul]
    exact fun h => f1 ((hcut 0 m1).trans h)
  refine eq_of_weight f1 f2 fun f => ?_
  have mf : Measurable fun e : E => (f (Vr e) : ℝ≥0∞) * ex2 1 1 e.1 :=
    ((f.continuous.measurable.comp meas_Vr).coe_nnreal_ennreal).mul m1
  have hlim : ∀ (ρ : Measure E), ∫⁻ e, ex2 1 1 e.1 ∂ρ ≠ ⊤ → (∀ᵐ e ∂ρ, e ∈ S0) →
      Tendsto (fun n => ∫⁻ e, (f (Vr (cutn n e)) : ℝ≥0∞) * ex2 1 1 (cutn n e).1 ∂ρ) atTop (𝓝 (∫⁻ e, f (Vr e) * ex2 1 1 e.1 ∂ρ)) := by
    intro ρ hρ h0
    have mc : ∀ n, Measurable (cutn n) := fun n => measurable_fst.prodMk (meas_cut' (by
      exact (measurable_of_countable (tn n)).comp (meas_kn n)) measurable_const measurable_snd)
    refine tendsto_lintegral_of_dominated_convergence (fun e => (nndist f 0 : ℝ≥0∞) * ex2 1 1 e.1) (fun n => mf.comp (mc n)) (fun n => .of_forall fun e => ?_) ?_ ?_
    · change (f (Vr (cutn n e)) : ℝ≥0∞) * ex2 1 1 e.1 ≤ _
      refine mul_le_mul_left ?_ _
      rw [nndist_comm]
      exact_mod_cast f.apply_le_nndist_zero _
    · rw [lintegral_const_mul _ m1]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top hρ
    · filter_upwards [h0] with e he
      have h3 : Tendsto (fun n => (f (Vr (cutn n e)) : ℝ≥0∞)) atTop (𝓝 (f (Vr e))) :=
        ENNReal.tendsto_coe.2 ((f.continuous.tendsto _).comp (cutn_tendsto he))
      exact ENNReal.Tendsto.mul_const h3 (Or.inr ENNReal.ofReal_ne_top)
  have l1 := hlim (BB μ) f1 a1
  have l2 := hlim _ f2 (Measure.ae_smul_measure a2 _)
  refine tendsto_nhds_unique l1 (l2.congr fun n => ?_)
  rw [lintegral_smul_measure, smul_eq_mul]
  exact (hcut n mf).symm

/-- **The formula for one excursion of the bridge.** -/
theorem palmB {F : E → ℝ × E → E → ℝ≥0∞} (hF : Measurable fun p : E × (ℝ × E) × E => F p.1 p.2.1 p.2.2) :
    ∫⁻ e, sD F e ∂bridgeLaw n1 M = ∫⁻ e1, ∫⁻ y, (∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (c * (l + y.1.1) ^ (-2 : ℝ)) *
      ∫⁻ e2, F e1 (l, y) e2 ∂bridgeLaw n1 M) ∂bridgeLaw n1 M ∂bridgeLaw n1 M := by
  have hk : ENNReal.ofReal (kc c) ≠ 0 := (ENNReal.ofReal_pos.2 (kc_pos hm.pos)).ne'
  have hk' : ENNReal.ofReal (kc c) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h := palm hF hμ
  rw [BB_eq h1 h2 hμ hm hb, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul] at h
  have h3 := (ENNReal.mul_right_inj hk hk').1 h
  rw [h3]
  refine lintegral_congr fun e1 => ?_
  rw [lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ hk']
  refine lintegral_congr fun y => ?_
  rw [← lintegral_const_mul' _ _ hk']
  refine setLIntegral_congr_fun measurableSet_Ioi fun l _ => ?_
  rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [jd, ← ENNReal.ofReal_mul (kc_pos hm.pos).le, mul_comm, ← ENNReal.ofReal_mul (kc_pos hm.pos).le]
  congr 1
  have := kc_sq hm.pos
  calc _ = 1 / Real.pi * (kc c * kc c) * (l + y.1.1) ^ (-2 : ℝ) := by ring
    _ = _ := by rw [this]; field_simp

end

end CriticalFK.P456
