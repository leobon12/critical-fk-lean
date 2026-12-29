import CriticalFK.P170Bridge
import CriticalFK.ST3Soup

/-! P170: closed paths as loops; rotation of the root and change of the clock. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology MoT.Lev MoT.S24N5A
open scoped ENNReal NNReal
namespace CriticalFK.P170
open CriticalFK.ST3

/-- The circle map of a path of duration `t` (the chord is removed, so that it closes). -/
def cycFun (t : ℝ≥0) (ω : PathC) (r : ℝ) : Sphere :=
  OnePoint.some (ω (r.toNNReal * t) - (r : ℂ) * (ω t - ω 0))

theorem cycFun_continuous (t : ℝ≥0) (ω : PathC) : Continuous (AddCircle.liftIco (1 : ℝ) 0 (cycFun t ω)) := by
  apply AddCircle.liftIco_zero_continuous
  · simp [cycFun]
  · apply Continuous.continuousOn
    unfold cycFun
    have : Continuous fun r : ℝ => r.toNNReal := continuous_real_toNNReal
    exact OnePoint.continuous_coe.comp (by fun_prop)

def cyc (t : ℝ≥0) (ω : PathC) : ParametrizedLoop := ⟨_, cycFun_continuous t ω⟩

/-- The loop of a path of duration `t`. -/
def lp (p : ℝ≥0 × PathC) : Loop := loopOf (cyc p.1 p.2)

theorem measurable_lp : Measurable lp := by
  let : MeasurableSpace ParametrizedLoop := borel ParametrizedLoop
  have hm : Measurable fun p : ℝ≥0 × PathC => cyc p.1 p.2 := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    change Measurable fun p : ℝ≥0 × PathC => AddCircle.liftIco (1 : ℝ) 0 (cycFun p.1 p.2) s
    unfold AddCircle.liftIco
    apply Continuous.measurable
    unfold cycFun
    exact OnePoint.continuous_coe.comp (by fun_prop)
  exact loopOf_continuous.measurable.comp hm

theorem cyc_eval {t : ℝ≥0} {ω : PathC} (h : ω t = ω 0) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    cyc t ω (r : LoopCircle) = OnePoint.some (ω (r.toNNReal * t)) := by
  have h2 (r : ℝ) : cycFun t ω r = OnePoint.some (ω (r.toNNReal * t)) := by simp [cycFun, h]
  rcases hr.2.lt_or_eq with h1 | rfl
  · change AddCircle.liftIco (1 : ℝ) 0 (cycFun t ω) _ = _
    rw [AddCircle.liftIco_zero_coe_apply ⟨hr.1, h1⟩, h2]
  · have : ((1 : ℝ) : LoopCircle) = ((0 : ℝ) : LoopCircle) := by
      rw [AddCircle.coe_period, AddCircle.coe_zero]
    rw [this]
    change AddCircle.liftIco (1 : ℝ) 0 (cycFun t ω) _ = _
    rw [AddCircle.liftIco_zero_coe_apply ⟨le_rfl, one_pos⟩, h2]
    simp [h]

theorem loopOf_reparam {η ζ : ParametrizedLoop} (h : LoopCircle ≃ₜ LoopCircle) (e : ∀ x, η x = ζ (h x)) :
    loopOf η = loopOf ζ := by
  refine Quot.sound (le_antisymm ?_ (Real.sInf_nonneg ?_))
  · refine csInf_le ⟨0, ?_⟩ ⟨h, ?_⟩
    · rintro _ ⟨g, rfl⟩; exact dist_nonneg
    · have : η = ζ.comp ⟨h, h.continuous⟩ := ContinuousMap.ext e
      simp only [this, dist_self]
  · rintro _ ⟨g, rfl⟩; exact dist_nonneg

theorem circle_rep (x : LoopCircle) : ∃ r ∈ Ico (0 : ℝ) 1, (r : LoopCircle) = x := by
  have hx := (AddCircle.equivIco (1 : ℝ) 0 x).2
  exact ⟨_, ⟨hx.1, hx.2.trans_eq (zero_add 1)⟩, AddCircle.coe_equivIco⟩

/-- Two paths one after the other. -/
def ps (b : ℝ≥0) (ω₁ ω₂ : PathC) : PathC := ⟨fun s => ω₁ (min s b) + (ω₂ (s - b) - ω₂ 0), by fun_prop⟩

theorem ps_apply (b : ℝ≥0) (ω₁ ω₂ : PathC) (s : ℝ≥0) :
    ps b ω₁ ω₂ s = ω₁ (min s b) + (ω₂ (s - b) - ω₂ 0) := rfl
theorem ps_left {b s : ℝ≥0} (h : s ≤ b) (ω₁ ω₂ : PathC) : ps b ω₁ ω₂ s = ω₁ s := by
  simp [ps_apply, h, tsub_eq_zero_of_le h]
theorem ps_right {b s : ℝ≥0} {ω₁ ω₂ : PathC} (h : ω₁ b = ω₂ 0) : ps b ω₁ ω₂ (b + s) = ω₂ s := by
  simp [ps_apply, h]

theorem ps_cut (b : ℝ≥0) (ω : PathC) : ps b (stopC b ω) (shiftC b ω) = ω := by
  refine ContinuousMap.ext fun s => ?_
  rw [ps_apply, stopC_apply, shiftC_apply, shiftC_apply, min_assoc, min_self, add_zero]
  rcases le_total s b with h | h
  · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]; ring
  · rw [min_eq_right h, add_tsub_cancel_of_le h]; ring

theorem measurable_ps {α : Type*} [MeasurableSpace α] {b : α → ℝ≥0} {f g : α → PathC} (hb : Measurable b)
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => ps (b a) (f a) (g a) :=
  measurable_path fun s => by
    have e (h : α → PathC) (hh : Measurable h) (r : α → ℝ≥0) (hr : Measurable r) :
        Measurable fun a => h a (r a) := measurable_eval2.comp (hh.prodMk hr)
    exact (e f hf _ (measurable_const.min hb)).add
      ((e g hg _ (measurable_const.sub hb)).sub (e g hg _ measurable_const))

/-- The loop does not see the root. -/
theorem lp_rotate {b c : ℝ≥0} (hb : 0 < b) (hc : 0 < c) {ω₁ ω₂ : PathC} (h1 : ω₁ b = ω₂ 0) (h2 : ω₂ c = ω₁ 0) :
    lp (b + c, ps b ω₁ ω₂) = lp (c + b, ps c ω₂ ω₁) := by
  have ht : (0 : ℝ) < b + c := add_pos hb hc
  have c1 : ps b ω₁ ω₂ (b + c) = ps b ω₁ ω₂ 0 := by rw [ps_right h1, ps_left zero_le, h2]
  have c2 : ps c ω₂ ω₁ (c + b) = ps c ω₂ ω₁ 0 := by rw [ps_right h2, ps_left zero_le, h1]
  refine loopOf_reparam (Homeomorph.addRight (((c : ℝ) / (b + c) : ℝ) : LoopCircle)) fun x => ?_
  obtain ⟨r, hr, rfl⟩ := circle_rep x
  rw [cyc_eval c1 ⟨hr.1, hr.2.le⟩, Homeomorph.coe_addRight]
  beta_reduce
  rw [← AddCircle.coe_add]
  rcases le_or_gt (r * (b + c)) b with h | h
  · have hle : r + c / (b + c) ≤ 1 := by
      rw [← sub_nonneg]
      have : 1 - (r + c / (b + c)) = (b - r * (b + c)) / (b + c) := by field_simp; ring
      rw [this]; exact div_nonneg (sub_nonneg.2 h) ht.le
    have hn : 0 ≤ r + (c : ℝ) / (b + c) := add_nonneg hr.1 (div_nonneg c.coe_nonneg ht.le)
    rw [cyc_eval c2 ⟨hn, hle⟩]
    have e1 : (r + (c : ℝ) / (b + c)).toNNReal * (c + b) = c + r.toNNReal * (b + c) := by
      apply NNReal.coe_injective
      push_cast
      rw [Real.coe_toNNReal _ hn, Real.coe_toNNReal _ hr.1]; field_simp; ring
    have e2 : r.toNNReal * (b + c) ≤ b := by
      rw [← NNReal.coe_le_coe]; push_cast; rwa [Real.coe_toNNReal _ hr.1]
    rw [e1, ps_right h2, ps_left e2]
  · have hn : 0 ≤ r + (c : ℝ) / (b + c) - 1 := by
      have : r + c / (b + c) - 1 = (r * (b + c) - b) / (b + c) := by field_simp; ring
      rw [this]; exact div_nonneg (sub_nonneg.2 h.le) ht.le
    have hle : r + (c : ℝ) / (b + c) - 1 ≤ 1 := by
      have : (c : ℝ) / (b + c) ≤ 1 := (div_le_one ht).2 (by have := b.coe_nonneg; linarith)
      linarith [hr.2]
    have e0 : ((r + (c : ℝ) / (b + c) : ℝ) : LoopCircle) = ((r + (c : ℝ) / (b + c) - 1 : ℝ) : LoopCircle) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rw [e0, cyc_eval c2 ⟨hn, hle⟩]
    obtain ⟨u, hu⟩ : ∃ u : ℝ≥0, r.toNNReal * (b + c) = b + u := by
      refine exists_add_of_le ?_
      rw [← NNReal.coe_le_coe]; push_cast; rw [Real.coe_toNNReal _ hr.1]; exact h.le
    have hu' : (r * (b + c) : ℝ) = b + u := by
      have := congrArg NNReal.toReal hu
      push_cast at this; rwa [Real.coe_toNNReal _ hr.1] at this
    have e1 : (r + (c : ℝ) / (b + c) - 1).toNNReal * (c + b) = u := by
      apply NNReal.coe_injective
      push_cast
      rw [Real.coe_toNNReal _ hn]
      have : (r + (c : ℝ) / (b + c) - 1) * (c + b) = r * (b + c) - b := by field_simp; ring
      rw [this, hu']; ring
    have e2 : u ≤ c := by
      rw [← NNReal.coe_le_coe]; have := mul_le_mul_of_nonneg_right hr.2.le ht.le; linarith
    rw [e1, hu, ps_right h1, ps_left e2]

end CriticalFK.P170
