import CriticalFK.P170LoopPath
import CriticalFK.P170Image

/-! P170: the loop of an image path is the image of the loop. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology MoT.Lev MoT.S24N5A
open scoped ENNReal NNReal
namespace CriticalFK.P170
open CriticalFK.ST3

/-- An increasing change of the parameter interval gives a homeomorphism of the circle. -/
theorem circle_change {α : ℝ → ℝ} (hc : Continuous α) (hm : StrictMonoOn α (Icc 0 1)) (h0 : α 0 = 0) (h1 : α 1 = 1) :
    ∃ h : LoopCircle ≃ₜ LoopCircle, ∀ r ∈ Ico (0 : ℝ) 1, h (r : LoopCircle) = ((α r : ℝ) : LoopCircle) := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let f : LoopCircle → LoopCircle := AddCircle.liftIco (1 : ℝ) 0 fun r => ((α r : ℝ) : LoopCircle)
  have hf : Continuous f := by
    apply AddCircle.liftIco_zero_continuous
    · rw [h0, h1, AddCircle.coe_period, AddCircle.coe_zero]
    · exact ((AddCircle.continuous_mk' (1 : ℝ)).comp hc).continuousOn
  have hv (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) : f r = ((α r : ℝ) : LoopCircle) :=
    AddCircle.liftIco_zero_coe_apply hr
  have hr' (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) : α r ∈ Ico (0 : ℝ) 1 :=
    ⟨h0 ▸ hm.monotoneOn m0 ⟨hr.1, hr.2.le⟩ hr.1, h1 ▸ hm ⟨hr.1, hr.2.le⟩ m1 hr.2⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    obtain ⟨r, hr, rfl⟩ := circle_rep x
    obtain ⟨s, hs, rfl⟩ := circle_rep y
    rw [hv r hr, hv s hs] at hxy
    have h2 : α r = α s := by
      have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by simpa using hr' r hr)
        (by simpa using hr' s hs)).1 hxy
      exact this
    rw [hm.injOn ⟨hr.1, hr.2.le⟩ ⟨hs.1, hs.2.le⟩ h2]
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨s, hs, rfl⟩ := circle_rep y
    obtain ⟨r, hr, hrs⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
      (show s ∈ Icc (α 0) (α 1) by rw [h0, h1]; exact ⟨hs.1, hs.2.le⟩)
    have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun e => by rw [e, h1] at hrs; exact absurd hrs.symm hs.2.ne
    exact ⟨r, by rw [hv r ⟨hr.1, hr1⟩, hrs]⟩
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩), hv⟩

variable {ρ : ℂ → ℝ} {c C : ℝ} {Φ : ℂ → ℂ}

/-- The loop only sees the path up to its duration. -/
theorem lp_congr {t : ℝ≥0} {ω ω' : PathC} (h : ∀ s ≤ t, ω s = ω' s) : lp (t, ω) = lp (t, ω') := by
  refine congrArg loopOf (ContinuousMap.ext fun x => ?_)
  obtain ⟨r, hr, rfl⟩ := circle_rep x
  have e : cycFun t ω r = cycFun t ω' r := by
    have h1 : r.toNNReal * t ≤ t := mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hr.2.le)
    simp only [cycFun, h _ h1, h t le_rfl, h 0 zero_le]
  change AddCircle.liftIco (1 : ℝ) 0 (cycFun t ω) _ = AddCircle.liftIco (1 : ℝ) 0 (cycFun t ω') _
  rw [AddCircle.liftIco_zero_coe_apply hr, AddCircle.liftIco_zero_coe_apply hr, e]

/-- **The loop of the image path.** -/
theorem lp_im (h : Weight ρ c C) (hΦ : Continuous Φ) (g : Sphere ≃ₜ Sphere) {t : ℝ≥0} (ht : 0 < t) {ω : PathC}
    (hcl : ω t = ω 0) (hg : ∀ s ≤ t, g (OnePoint.some (ω s)) = OnePoint.some (Φ (ω s))) :
    (lp (t, ω)).map g = lp ((ck ρ ω t).toNNReal, im Φ ρ ω) := by
  have hT : 0 < ck ρ ω t := (mul_pos h.pos (NNReal.coe_pos.2 ht)).trans_le (ck_lower h ω t)
  let α : ℝ → ℝ := fun r => ck ρ ω (r.toNNReal * t) / ck ρ ω t
  have hc : Continuous α := ((ck_cont h ω).comp (by fun_prop)).div_const _
  have hm : StrictMonoOn α (Icc 0 1) := fun r hr s hs hrs => by
    refine div_lt_div_of_pos_right (ck_mono h ω ?_) hT
    exact mul_lt_mul_of_pos_right ((Real.toNNReal_lt_toNNReal_iff_of_nonneg hr.1).2 hrs) ht
  have h0 : α 0 = 0 := by simp [α, ck_zero]
  have h1 : α 1 = 1 := by simp [α, div_self hT.ne']
  obtain ⟨e, he⟩ := circle_change hc hm h0 h1
  have hcl' : im Φ ρ ω (ck ρ ω t).toNNReal = im Φ ρ ω 0 := by
    have h2 : im Φ ρ ω 0 = Φ (ω 0) := by
      have := im_ck h hΦ ω 0
      rwa [ck_zero, Real.toNNReal_zero] at this
    rw [im_ck h hΦ, h2, hcl]
  rw [lp, loop_map_wellDefined]
  refine loopOf_reparam e fun x => ?_
  obtain ⟨r, hr, rfl⟩ := circle_rep x
  have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.le⟩
  have hα : α r ∈ Icc (0 : ℝ) 1 := ⟨h0 ▸ hm.monotoneOn ⟨le_rfl, zero_le_one⟩ hr1 hr.1,
    h1 ▸ hm.monotoneOn hr1 ⟨zero_le_one, le_rfl⟩ hr.2.le⟩
  rw [he r hr, cyc_eval hcl' hα]
  change g (cyc t ω (r : LoopCircle)) = _
  rw [cyc_eval hcl hr1, hg _ (mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hr.2.le))]
  have e2 : (α r).toNNReal * (ck ρ ω t).toNNReal = (ck ρ ω (r.toNNReal * t)).toNNReal := by
    rw [← Real.toNNReal_mul hα.1, div_mul_cancel₀ _ hT.ne']
  rw [e2, im_ck h hΦ]

/-- The clock of a pasted path. -/
theorem ck_ps (h : Weight ρ c C) {b : ℝ≥0} {ω₁ ω₂ : PathC} (h1 : ω₁ b = ω₂ 0) (s : ℝ≥0) :
    ck ρ (ps b ω₁ ω₂) (b + s) = ck ρ ω₁ b + ck ρ ω₂ s := by
  have hc := path_cont h.cont (ps b ω₁ ω₂)
  have e1 : ck ρ (ps b ω₁ ω₂) b = ck ρ ω₁ b := ck_congr fun r hr => ps_left hr _ _
  rw [ck, NNReal.coe_add, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 b)
    (hc.intervalIntegrable b _)]
  congr 1
  have e2 := intervalIntegral.integral_comp_add_left (a := 0) (b := (s : ℝ))
    (fun r : ℝ => ρ (ps b ω₁ ω₂ r.toNNReal)) (b : ℝ)
  rw [add_zero] at e2
  rw [← e2, ck]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le s.coe_nonneg] at hr
  beta_reduce
  rw [Real.toNNReal_add b.coe_nonneg hr.1, Real.toNNReal_coe, ps_right h1]

/-- The image of a pasted path is the pasted image, up to the end. -/
theorem im_ps (h : Weight ρ c C) (hΦ : Continuous Φ) {b d : ℝ≥0} {ω₁ ω₂ : PathC} (h1 : ω₁ b = ω₂ 0) (s : ℝ≥0)
    (hs : s ≤ (ck ρ ω₁ b).toNNReal + (ck ρ ω₂ d).toNNReal) :
    im Φ ρ (ps b ω₁ ω₂) s = ps (ck ρ ω₁ b).toNNReal (im Φ ρ ω₁) (im Φ ρ ω₂) s := by
  have hj : im Φ ρ ω₁ (ck ρ ω₁ b).toNNReal = im Φ ρ ω₂ 0 := by
    have h2 := im_ck h hΦ ω₂ 0
    rw [ck_zero, Real.toNNReal_zero] at h2
    rw [im_ck h hΦ, h2, h1]
  rcases le_total s (ck ρ ω₁ b).toNNReal with h2 | h2
  · rw [ps_left h2]
    have h3 : (s : ℝ) ≤ ck ρ ω₁ b := by
      rw [← Real.coe_toNNReal _ (ck_nonneg h ω₁ b)]; exact NNReal.coe_le_coe.2 h2
    have h4 : ick ρ ω₁ s ≤ b := (ick_le_iff h ω₁ s b).2 h3
    rw [im_apply h hΦ, im_apply h hΦ, ← ick_congr h (ω := ω₁) (t := b) (fun r hr => (ps_left hr _ _).symm) h3,
      ps_left h4]
  · obtain ⟨u, rfl⟩ := exists_add_of_le h2
    rw [ps_right hj, im_apply h hΦ, im_apply h hΦ]
    have h3 : ick ρ (ps b ω₁ ω₂) ((ck ρ ω₁ b).toNNReal + u) = b + ick ρ ω₂ u := by
      apply (ck_mono h (ps b ω₁ ω₂)).injective
      rw [ck_ick h, ck_ps h h1, ck_ick h, NNReal.coe_add, Real.coe_toNNReal _ (ck_nonneg h ω₁ b)]
    rw [h3, ps_right h1]

end CriticalFK.P170
