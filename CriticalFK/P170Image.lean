import CriticalFK.P170Planar
import CriticalFK.P170Bridge

/-! P170: the image of a path under a map, run with the clock of a weight. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.S24N5A
open scoped ENNReal NNReal
namespace CriticalFK.P170

/-- A continuous weight between two positive constants. -/
structure Weight (ρ : ℂ → ℝ) (c C : ℝ) : Prop where
  cont : Continuous ρ
  pos : 0 < c
  mem : ∀ z, c ≤ ρ z ∧ ρ z ≤ C

/-- The clock `∫_0^t ρ(ω)`. -/
def ck (ρ : ℂ → ℝ) (ω : PathC) (t : ℝ≥0) : ℝ := ∫ r in (0 : ℝ)..t, ρ (ω r.toNNReal)

/-- The inverse clock. -/
def ick (ρ : ℂ → ℝ) (ω : PathC) (s : ℝ≥0) : ℝ≥0 := ZhanGT4.invClockT (ck ρ) s ω

variable {ρ : ℂ → ℝ} {c C : ℝ} {Φ φ : ℂ → ℂ}

theorem path_cont (hρ : Continuous ρ) (ω : PathC) : Continuous fun r : ℝ => ρ (ω r.toNNReal) :=
  hρ.comp (ω.continuous.comp continuous_real_toNNReal)

theorem ck_zero (ω : PathC) : ck ρ ω 0 = 0 := by simp [ck]

theorem ck_cont (h : Weight ρ c C) (ω : PathC) : Continuous (ck ρ ω) :=
  (intervalIntegral.continuous_primitive (fun _ _ => (path_cont h.cont ω).intervalIntegrable _ _) 0).comp
    NNReal.continuous_coe

theorem ck_inc (h : Weight ρ c C) (ω : PathC) {s t : ℝ≥0} (hst : s ≤ t) :
    c * (t - s) ≤ ck ρ ω t - ck ρ ω s := by
  have hc := path_cont h.cont ω
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s t)
  have h2 : ∫ _ in (s : ℝ)..t, c ≤ ∫ r in (s : ℝ)..t, ρ (ω r.toNNReal) :=
    intervalIntegral.integral_mono_on (NNReal.coe_le_coe.2 hst) (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) fun r _ => (h.mem _).1
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  simp only [ck]; linarith

theorem ck_lower (h : Weight ρ c C) (ω : PathC) (t : ℝ≥0) : c * t ≤ ck ρ ω t := by
  have := ck_inc h ω (zero_le (a := t))
  rw [ck_zero] at this; simpa using this

theorem ck_mono (h : Weight ρ c C) (ω : PathC) : StrictMono (ck ρ ω) := fun s t hst => by
  have h1 := ck_inc h ω hst.le
  have h2 : 0 < c * ((t : ℝ) - s) := mul_pos h.pos (sub_pos.2 (NNReal.coe_lt_coe.2 hst))
  linarith

theorem ck_nonneg (h : Weight ρ c C) (ω : PathC) (t : ℝ≥0) : 0 ≤ ck ρ ω t :=
  (mul_nonneg h.pos.le t.coe_nonneg).trans (ck_lower h ω t)

theorem ck_ick (h : Weight ρ c C) (ω : PathC) (s : ℝ≥0) : ck ρ ω (ick ρ ω s) = s :=
  (ZhanGT4.invClock_eq_coe (ck_cont h) ck_zero h.pos (ck_lower h) s ω).2.1

theorem ick_ck (h : Weight ρ c C) (ω : PathC) (t : ℝ≥0) : ick ρ ω (ck ρ ω t).toNNReal = t := by
  apply (ck_mono h ω).injective
  rw [ck_ick h, Real.coe_toNNReal _ (ck_nonneg h ω t)]

theorem ick_cont (h : Weight ρ c C) (ω : PathC) : Continuous (ick ρ ω) :=
  ZhanGT4.continuous_invClockT (ck_cont h) (ck_mono h) ck_zero h.pos (ck_lower h) ω

theorem ick_le_iff (h : Weight ρ c C) (ω : PathC) (s t : ℝ≥0) : ick ρ ω s ≤ t ↔ (s : ℝ) ≤ ck ρ ω t := by
  rw [← (ck_mono h ω).le_iff_le, ck_ick h]

/-- The clock does not see the path after the time. -/
theorem ck_congr {ω ω' : PathC} {t : ℝ≥0} (h : ∀ s ≤ t, ω s = ω' s) : ck ρ ω t = ck ρ ω' t := by
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le t.coe_nonneg] at hr
  have : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
  simp only [h _ this]

theorem ick_congr (h : Weight ρ c C) {ω ω' : PathC} {t s : ℝ≥0} (he : ∀ s ≤ t, ω s = ω' s)
    (hs : (s : ℝ) ≤ ck ρ ω t) : ick ρ ω s = ick ρ ω' s := by
  have h1 : ick ρ ω s ≤ t := (ick_le_iff h ω s t).2 hs
  apply (ck_mono h ω').injective
  rw [ck_ick h, ← ck_congr (fun r hr => he r (hr.trans h1)), ck_ick h]

theorem measurable_ck (h : Weight ρ c C) : Measurable fun p : PathC × ℝ≥0 => ck ρ p.1 p.2 := by
  have h1 (t : ℝ≥0) : Measurable fun ω : PathC => ck ρ ω t := by
    have m : Measurable fun q : PathC × ℝ => ρ (q.1 q.2.toNNReal) :=
      h.cont.measurable.comp (measurable_eval2.comp (by fun_prop : Measurable fun q : PathC × ℝ => (q.1, q.2.toNNReal)))
    have e : (fun ω : PathC => ck ρ ω t) = fun ω => ∫ r in Ioc (0 : ℝ) t, ρ (ω r.toNNReal) := by
      funext ω; exact intervalIntegral.integral_of_le t.coe_nonneg
    rw [e]
    exact (m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) t))).measurable
  exact measurable_uncurry_of_continuous_of_measurable (u := fun t ω => ck ρ ω t) (ck_cont h) h1 |>.comp measurable_swap

theorem measurable_ick (h : Weight ρ c C) (s : ℝ≥0) : Measurable fun ω : PathC => ick ρ ω s := by
  refine measurable_of_Iic fun t => ?_
  have : (fun ω : PathC => ick ρ ω s) ⁻¹' Iic t = {ω | (s : ℝ) ≤ ck ρ ω t} := by
    ext ω; exact ick_le_iff h ω s t
  rw [this]
  exact measurableSet_le measurable_const ((measurable_ck h).comp (measurable_id.prodMk measurable_const))

/-- The image path. -/
def im (Φ : ℂ → ℂ) (ρ : ℂ → ℝ) (ω : PathC) : PathC := toC fun s => Φ (ω (ick ρ ω s))

theorem im_apply (h : Weight ρ c C) (hΦ : Continuous Φ) (ω : PathC) (s : ℝ≥0) :
    im Φ ρ ω s = Φ (ω (ick ρ ω s)) := by
  have hc : Continuous fun s => Φ (ω (ick ρ ω s)) := hΦ.comp (ω.continuous.comp (ick_cont h ω))
  rw [im, toC, dite_eq_left hc]; rfl

theorem im_ck (h : Weight ρ c C) (hΦ : Continuous Φ) (ω : PathC) (t : ℝ≥0) :
    im Φ ρ ω (ck ρ ω t).toNNReal = Φ (ω t) := by rw [im_apply h hΦ, ick_ck h]

theorem measurable_im (h : Weight ρ c C) (hΦ : Continuous Φ) : Measurable (im Φ ρ) := measurable_path fun s => by
  simp only [im_apply h hΦ]
  exact hΦ.measurable.comp (measurable_eval2.comp (measurable_id.prodMk (measurable_ick h s)))

/-- The image of a stopped path. -/
theorem im_stop (h : Weight ρ c C) (hΦ : Continuous Φ) (ω : PathC) (b : ℝ≥0) :
    im Φ ρ (stopC b ω) = stopC (ck ρ ω b).toNNReal (im Φ ρ ω) := by
  refine ContinuousMap.ext fun s => ?_
  have he : ∀ r ≤ b, stopC b ω r = ω r := fun r hr => by rw [stopC_apply, min_eq_left hr]
  rw [stopC_apply, im_apply h hΦ]
  rcases le_total (s : ℝ) (ck ρ ω b) with hs | hs
  · have h1 : s ≤ (ck ρ ω b).toNNReal := NNReal.le_toNNReal_of_coe_le hs
    have h2 : (s : ℝ) ≤ ck ρ (stopC b ω) b := by rwa [ck_congr he]
    rw [min_eq_left h1, im_apply h hΦ, ick_congr h he h2, stopC_apply,
      min_eq_left ((ick_le_iff h ω s b).2 hs)]
  · have h1 : (ck ρ ω b).toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hs
    have h2 : b ≤ ick ρ (stopC b ω) s := by
      rw [← (ck_mono h (stopC b ω)).le_iff_le, ck_ick h, ck_congr he]; exact hs
    rw [min_eq_right h1, im_ck h hΦ, stopC_apply, min_eq_right h2]

/-- The path stays in the set up to the time. -/
def Stay (V : Set ℂ) (p : ℝ≥0 × PathC) : Prop := ∀ s ≤ p.1, p.2 s ∈ V

theorem stay_iff {V : Set ℂ} (p : ℝ≥0 × PathC) : Stay V p ↔ ∀ s ∈ Icc (0 : ℝ≥0) 1, p.2 (s * p.1) ∈ V := by
  constructor
  · intro h s hs
    exact h _ (mul_le_of_le_one_left zero_le hs.2)
  · intro h s hs
    rcases eq_or_ne p.1 0 with h0 | h0
    · have := h 0 ⟨le_rfl, zero_le⟩
      rw [h0, nonpos_iff_eq_zero] at hs
      rwa [h0, zero_mul, ← hs] at this
    · have := h (s / p.1) ⟨zero_le, div_le_one_of_le₀ hs zero_le⟩
      rwa [div_mul_cancel₀ _ h0] at this

theorem isOpen_stay {V : Set ℂ} (hV : IsOpen V) : IsOpen {p | Stay V p} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have h1 : ∀ s ∈ Icc (0 : ℝ≥0) 1, ∀ᶠ q : (ℝ≥0 × PathC) × ℝ≥0 in 𝓝 (p, s), q.1.2 (q.2 * q.1.1) ∈ V := by
    intro s hs
    have hc : Continuous fun q : (ℝ≥0 × PathC) × ℝ≥0 => q.1.2 (q.2 * q.1.1) := by fun_prop
    exact hc.continuousAt.eventually (hV.mem_nhds ((stay_iff p).1 hp s hs))
  exact (isCompact_Icc.eventually_forall_of_forall_eventually h1).mono fun q hq => (stay_iff q).2 hq

theorem measurable_stay {V : Set ℂ} (hV : IsOpen V) : MeasurableSet {p | Stay V p} := (isOpen_stay hV).measurableSet

end CriticalFK.P170
