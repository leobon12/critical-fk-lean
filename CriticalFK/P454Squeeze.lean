import CriticalFK.P454Plane
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Topology.Order.LeftRightLim

/-! P454, step 15: convergence for functions `e^{-cy} M(y) G`, `M` monotone, when the limit measure has a density. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P454

/-- A continuous function which tends to zero at infinity, read through `s = e^{-y}`. -/
def ext0 (h : ℝ → ℝ) (s : ℝ) : ℝ := if 0 < s then h (-Real.log s) else 0

lemma ext0_exp (h : ℝ → ℝ) (y : ℝ) : ext0 h (Real.exp (-y)) = h y := by
  unfold ext0; rw [ite_eq_left (Real.exp_pos _), Real.log_exp, neg_neg]

lemma ext0_meas {h : ℝ → ℝ} (hh : Measurable h) : Measurable (ext0 h) :=
  Measurable.ite measurableSet_Ioi (hh.comp Real.measurable_log.neg) measurable_const

lemma ext0_cont {h : ℝ → ℝ} (hc : Continuous h) (h0 : Tendsto h atTop (𝓝 0)) : ContinuousOn (ext0 h) (Icc 0 1) := by
  intro s hs
  rcases hs.1.eq_or_lt with h1 | h1
  · subst h1
    refine ContinuousWithinAt.mono (t := Ici 0) ?_ Icc_subset_Ici_self
    rw [← continuousWithinAt_Ioi_iff_Ici]
    unfold ContinuousWithinAt
    have e : ext0 h 0 = 0 := ite_eq_right (lt_irrefl _)
    rw [e]
    have h2 : Tendsto (fun s => h (-Real.log s)) (𝓝[>] 0) (𝓝 0) :=
      h0.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    refine h2.congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)
    exact (ite_eq_left hs).symm
  · refine ContinuousAt.continuousWithinAt ?_
    have h2 : ContinuousAt (fun s => h (-Real.log s)) s := hc.continuousAt.comp (Real.continuousAt_log h1.ne').neg
    refine h2.congr (Filter.eventually_of_mem (Ioi_mem_nhds h1) fun s hs => ?_)
    exact (ite_eq_left hs).symm

/-- Averages over a short interval. -/
def av (M : ℝ → ℝ) (y r : ℝ) : ℝ := r⁻¹ * ∫ z in y..y + r, M z

section
variable {M : ℝ → ℝ} (hM : Monotone M)
include hM

lemma ii (x y : ℝ) : IntervalIntegrable M volume x y := hM.intervalIntegrable

lemma av_cont (r : ℝ) : Continuous fun y => av M y r := by
  have h : Continuous fun y => ∫ z in (0 : ℝ)..y, M z := intervalIntegral.continuous_primitive (fun a b => ii hM a b) 0
  have e : (fun y => av M y r) = fun y => r⁻¹ * ((∫ z in (0 : ℝ)..y + r, M z) - ∫ z in (0 : ℝ)..y, M z) := by
    funext y; unfold av; rw [intervalIntegral.integral_interval_sub_left (ii hM _ _) (ii hM _ _)]
  rw [e]
  exact continuous_const.mul ((h.comp (continuous_id.add_const r)).sub h)

lemma av_ge {r : ℝ} (hr : 0 < r) (y : ℝ) : M y ≤ av M y r := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (by linarith : y ≤ y + r) (by simp : IntervalIntegrable (fun _ => M y) volume y (y + r))
    (ii hM y (y + r)) fun x hx => hM hx.1
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h
  unfold av; rw [inv_mul_eq_div, le_div_iff₀ hr]; linarith

lemma av_le {r : ℝ} (hr : 0 < r) (y : ℝ) : av M y r ≤ M (y + r) := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (by linarith : y ≤ y + r) (ii hM y (y + r))
    (by simp : IntervalIntegrable (fun _ => M (y + r)) volume y (y + r)) fun x hx => hM hx.2
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h
  unfold av; rw [inv_mul_eq_div, div_le_iff₀ hr]; linarith

/-- **Squeeze.** -/
theorem squeeze {ρ : ℕ → Measure (ℝ × ℝ)} {ρ' : Measure (ℝ × ℝ)} [∀ k, IsFiniteMeasure (ρ k)] [IsFiniteMeasure ρ']
    (h : ∀ k, OnQ (ρ k)) (h' : OnQ ρ') (hac : ρ' ≪ volume)
    (hm : ∀ i j : ℕ, Tendsto (fun k => lap2 (ρ k) i j) atTop (𝓝 (lap2 ρ' i j)))
    {c : ℝ} (hc : 0 ≤ c) (hM0 : ∀ y, 0 ≤ M y) (hM1 : ∀ y, Real.exp (-(c * y)) * M y ≤ 1)
    (hMi : Tendsto (fun y => Real.exp (-(c * y)) * M y) atTop (𝓝 0))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) (hgm : Measurable g) (hg0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x) :
    Tendsto (fun k => ∫ p, Real.exp (-(c * p.1)) * M p.1 * g (Real.exp (-p.2)) ∂ρ k) atTop
      (𝓝 (∫ p, Real.exp (-(c * p.1)) * M p.1 * g (Real.exp (-p.2)) ∂ρ')) := by
  let v : ℝ → ℝ := fun y => Real.exp (-(c * y)) * M y
  let U : ℕ → ℝ → ℝ := fun r y => Real.exp (-(c * y)) * av M y (1 / ((r : ℝ) + 1))
  let L : ℕ → ℝ → ℝ := fun r y => Real.exp (-(c * y)) * av M (y - 1 / ((r : ℝ) + 1)) (1 / ((r : ℝ) + 1))
  have rp (r : ℕ) : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
  have r1 (r : ℕ) : 1 / ((r : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have rl : Tendsto (fun r : ℕ => 1 / ((r : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have Uv (r : ℕ) (y : ℝ) : v y ≤ U r y := mul_le_mul_of_nonneg_left (av_ge hM (rp r) y) (Real.exp_pos _).le
  have Lv (r : ℕ) (y : ℝ) : L r y ≤ v y := by
    refine mul_le_mul_of_nonneg_left ((av_le hM (rp r) _).trans_eq ?_) (Real.exp_pos _).le
    rw [sub_add_cancel]
  have Up (r : ℕ) (y : ℝ) : U r y ≤ Real.exp c * v (y + 1 / ((r : ℝ) + 1)) := by
    have h1 := av_le hM (rp r) y
    have e : Real.exp (-(c * y)) = Real.exp (c * (1 / ((r : ℝ) + 1))) * Real.exp (-(c * (y + 1 / ((r : ℝ) + 1)))) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (c * (1 / ((r : ℝ) + 1))) ≤ Real.exp c :=
      Real.exp_le_exp.2 (mul_le_of_le_one_right hc (r1 r))
    calc U r y ≤ Real.exp (-(c * y)) * M (y + 1 / ((r : ℝ) + 1)) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (c * (1 / ((r : ℝ) + 1))) * v (y + 1 / ((r : ℝ) + 1)) := by rw [e]; simp only [v]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (mul_nonneg (Real.exp_pos _).le (hM0 _))
  have v0 (y : ℝ) : 0 ≤ v y := mul_nonneg (Real.exp_pos _).le (hM0 _)
  have L0 (r : ℕ) (y : ℝ) : 0 ≤ L r y := mul_nonneg (Real.exp_pos _).le ((hM0 _).trans (av_ge hM (rp r) _))
  have Uc (r : ℕ) : Continuous (U r) := (by fun_prop : Continuous fun y : ℝ => Real.exp (-(c * y))).mul (av_cont hM _)
  have Lc (r : ℕ) : Continuous (L r) :=
    (by fun_prop : Continuous fun y : ℝ => Real.exp (-(c * y))).mul ((av_cont hM _).comp (continuous_id.sub continuous_const))
  have Ui (r : ℕ) : Tendsto (U r) atTop (𝓝 0) := by
    refine squeeze_zero (fun y => (v0 y).trans (Uv r y)) (Up r) ?_
    simpa using (hMi.comp (tendsto_atTop_add_const_right _ (1 / ((r : ℝ) + 1)) tendsto_id)).const_mul (Real.exp c)
  have Li (r : ℕ) : Tendsto (L r) atTop (𝓝 0) := squeeze_zero (L0 r) (Lv r) hMi
  have conv (f : ℝ → ℝ) (hf : Continuous f) (hf0 : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun k => ∫ p, f p.1 * g (Real.exp (-p.2)) ∂ρ k) atTop (𝓝 (∫ p, f p.1 * g (Real.exp (-p.2)) ∂ρ')) := by
    simpa only [ext0_exp] using q_conv h h' hm (ext0_cont hf hf0) hg (ext0_meas hf.measurable) hgm
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hgb {p : ℝ × ℝ} (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) : 0 ≤ g (Real.exp (-p.2)) ∧ g (Real.exp (-p.2)) ≤ D := by
    have hx : Real.exp (-p.2) ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith [hp.2])⟩
    exact ⟨hg0 _ hx, (le_abs_self _).trans (hD _ hx)⟩
  have hGm : Measurable fun p : ℝ × ℝ => g (Real.exp (-p.2)) := hgm.comp (by fun_prop)
  have vm : Measurable v := (by fun_prop : Measurable fun y : ℝ => Real.exp (-(c * y))).mul hM.measurable
  have ec : (1 : ℝ) ≤ Real.exp c := Real.one_le_exp hc
  have Ub (r : ℕ) (y : ℝ) : U r y ≤ Real.exp c := (Up r y).trans (mul_le_of_le_one_right (Real.exp_pos _).le (hM1 _))
  have intg {m : Measure (ℝ × ℝ)} [IsFiniteMeasure m] (hm : OnQ m) {f : ℝ → ℝ} (hf : Measurable f) (f0 : ∀ y, 0 ≤ f y)
      (f1 : ∀ y, f y ≤ Real.exp c) : Integrable (fun p : ℝ × ℝ => f p.1 * g (Real.exp (-p.2))) m := by
    refine Integrable.of_bound (C := Real.exp c * D) ((hf.comp measurable_fst).mul hGm).aestronglyMeasurable (hm.mono fun p hp => ?_)
    have := hgb hp
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (f0 _) this.1)]
    exact mul_le_mul (f1 _) this.2 this.1 (Real.exp_pos _).le
  have mono {m : Measure (ℝ × ℝ)} [IsFiniteMeasure m] (hm : OnQ m) {f f' : ℝ → ℝ} (hf : Measurable f) (hf' : Measurable f')
      (f0 : ∀ y, 0 ≤ f y) (f1 : ∀ y, f' y ≤ Real.exp c) (hle : ∀ y, f y ≤ f' y) :
      ∫ p, f p.1 * g (Real.exp (-p.2)) ∂m ≤ ∫ p, f' p.1 * g (Real.exp (-p.2)) ∂m := by
    refine integral_mono_ae (intg hm hf f0 fun y => (hle y).trans (f1 y)) (intg hm hf' (fun y => (f0 y).trans (hle y)) f1)
      (hm.mono fun p hp => ?_)
    exact mul_le_mul_of_nonneg_right (hle _) (hgb hp).1
  -- the averages converge at every point of continuity
  have aec : ∀ᵐ p ∂ρ', ContinuousAt M p.1 := by
    refine hac.ae_le ?_
    have h1 : ∀ᵐ y : ℝ, ContinuousAt M y := by
      rw [ae_iff]; exact hM.countable_not_continuousAt.measure_zero _
    exact Measure.quasiMeasurePreserving_fst.ae h1
  have ptU {y : ℝ} (hy : ContinuousAt M y) : Tendsto (fun r => U r y) atTop (𝓝 (v y)) := by
    have h1 : Tendsto (fun r : ℕ => M (y + 1 / ((r : ℝ) + 1))) atTop (𝓝 (M y)) := by
      refine hy.tendsto.comp ?_
      simpa using tendsto_const_nhds.add rl
    exact (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun r => av_ge hM (rp r) y)
      (fun r => av_le hM (rp r) y)).const_mul _
  have ptL {y : ℝ} (hy : ContinuousAt M y) : Tendsto (fun r => L r y) atTop (𝓝 (v y)) := by
    have h1 : Tendsto (fun r : ℕ => M (y - 1 / ((r : ℝ) + 1))) atTop (𝓝 (M y)) := by
      refine hy.tendsto.comp ?_
      simpa using tendsto_const_nhds.sub rl
    refine (tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun r => av_ge hM (rp r) _)
      (fun r => (av_le hM (rp r) _).trans_eq ?_)).const_mul _
    rw [sub_add_cancel]
  have dct {f : ℕ → ℝ → ℝ} (hf : ∀ r, Measurable (f r)) (f0 : ∀ r y, 0 ≤ f r y) (f1 : ∀ r y, f r y ≤ Real.exp c)
      (pt : ∀ y, ContinuousAt M y → Tendsto (fun r => f r y) atTop (𝓝 (v y))) :
      Tendsto (fun r => ∫ p, f r p.1 * g (Real.exp (-p.2)) ∂ρ') atTop (𝓝 (∫ p, v p.1 * g (Real.exp (-p.2)) ∂ρ')) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp c * D)
      (fun r => (((hf r).comp measurable_fst).mul hGm).aestronglyMeasurable) (integrable_const _)
      (fun r => h'.mono fun p hp => ?_) (aec.mono fun p hp => (pt _ hp).mul_const _)
    have := hgb hp
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (f0 _ _) this.1)]
    exact mul_le_mul (f1 _ _) this.2 this.1 (Real.exp_pos _).le
  have LL := dct (fun r => (Lc r).measurable) L0 (fun r y => (Lv r y).trans ((hM1 y).trans ec)) fun y hy => ptL hy
  have UU := dct (fun r => (Uc r).measurable) (fun r y => (v0 y).trans (Uv r y)) Ub fun y hy => ptU hy
  rw [tendsto_order]
  constructor
  · intro x hx
    obtain ⟨r, hr⟩ := (LL.eventually_const_lt hx).exists
    filter_upwards [(conv _ (Lc r) (Li r)).eventually_const_lt hr] with k hk
    exact hk.trans_le (mono (h k) (Lc r).measurable vm (L0 r) (fun y => (hM1 y).trans ec) (Lv r))
  · intro x hx
    obtain ⟨r, hr⟩ := (UU.eventually_lt_const hx).exists
    filter_upwards [(conv _ (Uc r) (Ui r)).eventually_lt_const hr] with k hk
    exact (mono (h k) vm (Uc r).measurable v0 (Ub r) (Uv r)).trans_lt hk

end
end CriticalFK.P454
