import InteractingSLE.Frozen.Spec.IsIntegratedSLEPath

/-! P288, 1: the two gaps `p = V^R - W`, `q = W - V^L` of an `SLE_κ(ρ;ρ)` with `ρ` near `-1`, driven by a given path.
`S = p + q` solves `S' = 2/p + 2/q`, and `D = q - p` is `2 √κ b` up to `|2 + 2ρ| S / 2`. So the system depends continuously on the driving path. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P288

/-- The two gaps, their sum and their difference. -/
structure Gaps (p q : ℝ → ℝ) : Prop where
  cp : Continuous p
  cq : Continuous q
  p0 : ∀ t, 0 ≤ p t
  q0 : ∀ t, 0 ≤ q t
  ip : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => 2 / p s) volume 0 t
  iq : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => 2 / q s) volume 0 t
  pp : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), 0 < p s
  pq : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), 0 < q s
  sum : ∀ t, 0 ≤ t → p t + q t = (∫ s in (0 : ℝ)..t, 2 / p s) + ∫ s in (0 : ℝ)..t, 2 / q s

variable {p q p' q' : ℝ → ℝ}

theorem Gaps.sum_sub (h : Gaps p q) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    p t + q t - (p s + q s) = ∫ r in s..t, (2 / p r + 2 / q r) := by
  have h1 := intervalIntegral.integral_interval_sub_left (h.ip t ht) (h.ip s hs)
  have h2 := intervalIntegral.integral_interval_sub_left (h.iq t ht) (h.iq s hs)
  rw [intervalIntegral.integral_add ((h.ip s hs).symm.trans (h.ip t ht)) ((h.iq s hs).symm.trans (h.iq t ht)), ← h1, ← h2,
    h.sum t ht, h.sum s hs]
  ring

/-- **The sum is a monotone function of the difference**: one side. -/
theorem Gaps.sum_le (h : Gaps p q) (h' : Gaps p' q') {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hD : ∀ s ∈ Icc 0 T, |(q s - p s) - (q' s - p' s)| ≤ δ) : p T + q T ≤ p' T + q' T + δ := by
  by_contra hc
  push Not at hc
  let f : ℝ → ℝ := fun t => p t + q t - (p' t + q' t) - δ
  have hf : Continuous f := ((h.cp.add h.cq).sub (h'.cp.add h'.cq)).sub continuous_const
  have hf0 : f 0 ≤ 0 := by
    have h1 := h.sum 0 le_rfl
    have h2 := h'.sum 0 le_rfl
    simp only [intervalIntegral.integral_same, add_zero] at h1 h2
    show p 0 + q 0 - (p' 0 + q' 0) - δ ≤ 0
    rw [h1, h2]; linarith
  have hfT : 0 < f T := by show 0 < p T + q T - (p' T + q' T) - δ; linarith
  -- the last time at which `f ≤ 0`
  let A := {t ∈ Icc (0 : ℝ) T | f t ≤ 0}
  have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_le hf continuous_const)
  have hA0 : A.Nonempty := ⟨0, ⟨le_rfl, hT⟩, hf0⟩
  obtain ⟨s, hs, hsm⟩ := hAc.exists_isMaxOn hA0 continuous_id.continuousOn
  have hsT : s < T := lt_of_le_of_ne hs.1.2 fun e => by rw [← e] at hfT; exact absurd hs.2 (not_le.2 hfT)
  have hpos : ∀ r ∈ Ioc s T, 0 < f r := fun r hr => by
    by_contra hn
    exact absurd (hsm (show r ∈ A from ⟨⟨hs.1.1.trans hr.1.le, hr.2⟩, not_lt.1 hn⟩)) (not_le.2 hr.1)
  have e1 := h.sum_sub hs.1.1 hT
  have e2 := h'.sum_sub hs.1.1 hT
  have i1 := ((h.ip s hs.1.1).symm.trans (h.ip T hT)).add ((h.iq s hs.1.1).symm.trans (h.iq T hT))
  have i2 := ((h'.ip s hs.1.1).symm.trans (h'.ip T hT)).add ((h'.iq s hs.1.1).symm.trans (h'.iq T hT))
  have hle : ∫ r in s..T, (2 / p r + 2 / q r) ≤ ∫ r in s..T, (2 / p' r + 2 / q' r) := by
    refine intervalIntegral.integral_mono_ae_restrict hsT.le i1 i2 ?_
    have hsub : Icc s T ⊆ Ici (0 : ℝ) := fun r hr => hs.1.1.trans hr.1
    have hne : ∀ᵐ r ∂volume.restrict (Icc s T), r ≠ s := by
      refine ae_restrict_of_ae ?_
      exact (measure_eq_zero_iff_ae_notMem.1 (measure_singleton s)).mono fun r hr => hr
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h'.pp, ae_restrict_of_ae_restrict_of_subset hsub h'.pq, hne,
      ae_restrict_mem measurableSet_Icc] with r h1 h2 h3 hr
    have hfr : 0 < p r + q r - (p' r + q' r) - δ := hpos r ⟨lt_of_le_of_ne hr.1 (Ne.symm h3), hr.2⟩
    have hd := abs_le.1 (hD r ⟨hs.1.1.trans hr.1, hr.2⟩)
    have a1 : p' r ≤ p r := by linarith [hd.2]
    have a2 : q' r ≤ q r := by linarith [hd.1]
    exact add_le_add (div_le_div_of_nonneg_left zero_le_two h1 a1) (div_le_div_of_nonneg_left zero_le_two h2 a2)
  have hfs : f s ≤ 0 := hs.2
  have : f T - f s ≤ 0 := by
    show p T + q T - (p' T + q' T) - δ - (p s + q s - (p' s + q' s) - δ) ≤ 0
    linarith
  linarith

theorem Gaps.abs_sum_sub_le (h : Gaps p q) (h' : Gaps p' q') {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hD : ∀ s ∈ Icc 0 T, |(q s - p s) - (q' s - p' s)| ≤ δ) : |(p T + q T) - (p' T + q' T)| ≤ δ := by
  have h1 := h.sum_le h' hT hδ hD
  have h2 := h'.sum_le h hT hδ fun s hs => by rw [abs_sub_comm]; exact hD s hs
  rw [abs_le]; constructor <;> linarith

theorem Gaps.sum_mono (h : Gaps p q) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : p s + q s ≤ p t + q t := by
  have h1 := h.sum_sub hs (hs.trans hst)
  have h2 : 0 ≤ ∫ r in s..t, (2 / p r + 2 / q r) :=
    intervalIntegral.integral_nonneg hst fun r _ => add_nonneg (div_nonneg zero_le_two (h.p0 r)) (div_nonneg zero_le_two (h.q0 r))
  linarith

/-- The difference of the gaps is `β` up to a force with the small factor `c`. -/
def Forced (c : ℝ) (β p q : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → q t - p t = β t + c * ((∫ s in (0 : ℝ)..t, 1 / q s) - ∫ s in (0 : ℝ)..t, 1 / p s)

theorem Forced.near (h : Gaps p q) {c : ℝ} {β : ℝ → ℝ} (hF : Forced c β p q) {t : ℝ} (ht : 0 ≤ t) :
    |q t - p t - β t| ≤ |c| * (p t + q t) / 2 := by
  have e1 : (∫ s in (0 : ℝ)..t, 1 / p s) = (∫ s in (0 : ℝ)..t, 2 / p s) / 2 := by
    rw [← intervalIntegral.integral_div]; congr 1; funext s; ring
  have e2 : (∫ s in (0 : ℝ)..t, 1 / q s) = (∫ s in (0 : ℝ)..t, 2 / q s) / 2 := by
    rw [← intervalIntegral.integral_div]; congr 1; funext s; ring
  have n1 : 0 ≤ ∫ s in (0 : ℝ)..t, 2 / p s := intervalIntegral.integral_nonneg ht fun r _ => div_nonneg zero_le_two (h.p0 r)
  have n2 : 0 ≤ ∫ s in (0 : ℝ)..t, 2 / q s := intervalIntegral.integral_nonneg ht fun r _ => div_nonneg zero_le_two (h.q0 r)
  have hs := h.sum t ht
  rw [hF t ht, e1, e2, show β t + c * ((∫ s in (0 : ℝ)..t, 2 / q s) / 2 - (∫ s in (0 : ℝ)..t, 2 / p s) / 2) - β t =
    c * (((∫ s in (0 : ℝ)..t, 2 / q s) - ∫ s in (0 : ℝ)..t, 2 / p s) / 2) by ring, abs_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  rw [abs_le]; constructor <;> linarith

/-- **Stability of the gaps.** The second system has no force. -/
theorem stab (h : Gaps p q) (h' : Gaps p' q') {c : ℝ} (hc : |c| ≤ 1) {β β' : ℝ → ℝ} (hF : Forced c β p q) (hF' : Forced 0 β' p' q')
    {T e : ℝ} (hT : 0 ≤ T) (hβ : ∀ s ∈ Icc 0 T, |β s - β' s| ≤ e) :
    ∀ s ∈ Icc 0 T, |p s - p' s| ≤ 2 * e + |c| * (p' T + q' T) ∧ |q s - q' s| ≤ 2 * e + |c| * (p' T + q' T) := by
  let d : ℝ → ℝ := fun s => |(q s - p s) - (q' s - p' s)|
  have hd : Continuous d := ((h.cq.sub h.cp).sub (h'.cq.sub h'.cp)).abs
  obtain ⟨s₀, hs₀, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) hd.continuousOn
  set δ := d s₀ with hδ
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have hD : ∀ s ∈ Icc 0 T, |(q s - p s) - (q' s - p' s)| ≤ δ := fun s hs => hm hs
  have hS : ∀ s ∈ Icc 0 T, |(p s + q s) - (p' s + q' s)| ≤ δ := fun s hs =>
    h.abs_sum_sub_le h' hs.1 hδ0 fun r hr => hD r ⟨hr.1, hr.2.trans hs.2⟩
  have hc0 := abs_nonneg c
  have key : δ ≤ 2 * e + |c| * (p' T + q' T) := by
    have h1 := hF.near h hs₀.1
    have h2 := hF'.near h' hs₀.1
    rw [abs_zero, zero_mul, zero_div] at h2
    have h3 := hβ s₀ hs₀
    have h4 := (abs_le.1 (hS s₀ hs₀)).2
    have h5 := h'.sum_mono hs₀.1 hs₀.2
    have h6 : δ ≤ |q s₀ - p s₀ - β s₀| + |β s₀ - β' s₀| + |q' s₀ - p' s₀ - β' s₀| := by
      show |(q s₀ - p s₀) - (q' s₀ - p' s₀)| ≤ _
      rw [show (q s₀ - p s₀) - (q' s₀ - p' s₀) = (q s₀ - p s₀ - β s₀) + (β s₀ - β' s₀) - (q' s₀ - p' s₀ - β' s₀) by ring]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have h7 : |c| * (p s₀ + q s₀) ≤ |c| * (p' T + q' T) + δ := by
      have : |c| * (p s₀ + q s₀) ≤ |c| * (p' T + q' T + δ) := mul_le_mul_of_nonneg_left (by linarith) hc0
      nlinarith
    linarith
  intro s hs
  have a1 := abs_le.1 (hD s hs)
  have a2 := abs_le.1 (hS s hs)
  constructor <;> rw [abs_le] <;> constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end CriticalFK.P288
