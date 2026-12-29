import CriticalFK.P860Mart
import CriticalFK.P860Visit
import CriticalFK.P860Disc

/-!
# P860: paths of `SLE₄(ρ)` with one force point on each side of `0`

The driver is Hölder of every exponent below `1/2`; the interval between the force points has a positive length when a point `w`
of size `≥ c₀` is mapped near the tip; the weight of a visit is bounded by the observable.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory InteractingSLE InteractingSLE.Ito QuantumZipper CriticalFK.P302
open scoped NNReal ENNReal

namespace CriticalFK.P860

/-- The displacement of the force point on one side. -/
theorem force_step {w v : ℝ → ℝ} {t t' o : ℝ} (htt : t ≤ t') (ho : 0 ≤ o) (hw : ContinuousOn w (Icc t t')) (hv : ContinuousOn v (Icc t t'))
    (hwv : ∀ r ∈ Icc t t', w r ≤ v r) (hint : IntervalIntegrable (fun r => 2 / (v r - w r)) volume t t')
    (hve : ∀ a ∈ Icc t t', v t' - v a = ∫ r in a..t', 2 / (v r - w r))
    (hwo : ∀ r ∈ Icc t t', w r - w t ≤ 2 * o + 1 / 2 * (v r - v t)) : v t' - v t ≤ 4 * o + 4 * Real.sqrt (t' - t) := by
  set η := Real.sqrt (t' - t) with hη
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  rcases htt.eq_or_lt with rfl | hlt
  · linarith
  have hηp : 0 < η := Real.sqrt_pos.2 (by linarith)
  have hηs : η * η = t' - t := Real.mul_self_sqrt (by linarith)
  -- a stretch without small gaps
  have hfar : ∀ a ∈ Icc t t', (∀ r ∈ Ioc a t', η ≤ v r - w r) → v t' - v a ≤ 2 * η := by
    intro a ha h
    rw [hve a ha]
    have h1 : ‖∫ r in a..t', 2 / (v r - w r)‖ ≤ 2 / η * |t' - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
      rw [uIoc_of_le ha.2] at hr
      have h2 := h r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by norm_num) (by linarith))]
      exact div_le_div_of_nonneg_left (by norm_num) hηp h2
    rw [abs_of_nonneg (by linarith [ha.2])] at h1
    refine (le_abs_self _).trans (h1.trans ?_)
    calc 2 / η * (t' - a) ≤ 2 / η * (η * η) := by gcongr; linarith [ha.1]
      _ = 2 * η := by field_simp
  set E := {r ∈ Icc t t' | v r - w r ≤ η} with hE
  rcases E.eq_empty_or_nonempty with h0 | hne
  · have := hfar t (left_mem_Icc.2 htt) fun r hr => by
      by_contra h
      have : r ∈ E := ⟨⟨hr.1.le, hr.2⟩, (not_le.1 h).le⟩
      rw [h0] at this; exact this
    linarith
  · have hEc : IsCompact E := isCompact_Icc.of_isClosed_subset
      ((hv.sub hw).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) fun _ h => h.1
    obtain ⟨u, hu, hmax⟩ := hEc.exists_isGreatest hne
    have h1 := hfar u hu.1 fun r hr => by
      by_contra h
      have h2 : r ∈ E := ⟨⟨hu.1.1.trans hr.1.le, hr.2⟩, (not_le.1 h).le⟩
      exact absurd (hmax h2) (not_le.2 hr.1)
    have h2 := hwo u hu.1
    have h3 := hwv t (left_mem_Icc.2 htt)
    have h4 := hu.2
    linarith

section OnePath

variable {ρL ρR : Fin 1 → ℝ} {w : ℝ≥0 → ℝ} {vL vR : Fin 1 → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ}

/-- A weight of the tree. -/
def Wt (ρ : Fin 1 → ℝ) : Prop := ρ 0 = 0 ∨ ρ 0 = -1

/-- The path in real time. -/
structure RP (ρL ρR : Fin 1 → ℝ) (w vL vR b : ℝ → ℝ) : Prop where
  w0 : w 0 = 0
  l0 : vL 0 = 0
  r0 : vR 0 = 0
  wc : Continuous w
  lc : Continuous vL
  rc : Continuous vR
  lw : ∀ t, vL t ≤ w t
  wr : ∀ t, w t ≤ vR t
  we : ∀ t, 0 ≤ t → w t = 2 * b t - ρL 0 / 2 * vL t - ρR 0 / 2 * vR t
  il : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => 2 / (vL s - w s)) volume 0 t
  ir : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => 2 / (vR s - w s)) volume 0 t
  le : ∀ t, 0 ≤ t → vL t = ∫ s in (0 : ℝ)..t, 2 / (vL s - w s)
  re : ∀ t, 0 ≤ t → vR t = ∫ s in (0 : ℝ)..t, 2 / (vR s - w s)
  nr : ∀ t, 0 ≤ t → ∀ᵐ s : ℝ, s ∈ Ioc 0 t → vR s ≠ w s

theorem rp_of_path (hP : IsIntegratedSLEPath 4 (fun _ => 0) (fun _ => 0) ρL ρR w vL vR b ⊤) :
    RP ρL ρR (rpath w) (rpath (vL 0)) (rpath (vR 0)) (rpath b) := by
  obtain ⟨w0, l0, r0, wc, lc, rc, -, lw, wr, -, il, ir, we, le, re, cl, cr, -⟩ := id hP
  have huniv : {t : ℝ≥0 | (t : ℝ≥0∞) < ⊤} = univ := eq_univ_of_forall fun t => ENNReal.coe_lt_top
  rw [huniv] at wc
  have hcomp : ∀ {f : ℝ≥0 → ℝ}, ContinuousOn f univ → Continuous (rpath f) := fun hf =>
    (continuousOn_univ.1 hf).comp continuous_real_toNNReal
  have hle : ∀ t, 0 ≤ t → rpath (vL 0) t = ∫ s in (0 : ℝ)..t, 2 / (rpath (vL 0) s - rpath w s) := fun t ht => by
    have := le t.toNNReal ENNReal.coe_lt_top 0
    rw [Real.coe_toNNReal _ ht, zero_add] at this; exact this
  have hre : ∀ t, 0 ≤ t → rpath (vR 0) t = ∫ s in (0 : ℝ)..t, 2 / (rpath (vR 0) s - rpath w s) := fun t ht => by
    have := re t.toNNReal ENNReal.coe_lt_top 0
    rw [Real.coe_toNNReal _ ht, zero_add] at this; exact this
  have hconv : ∀ v : ℝ → ℝ, (fun s => 2 / (v s - rpath w s)) = fun s => (-2) * (rpath w s - v s)⁻¹ := fun v => by
    funext s; rw [← neg_sub (rpath w s), div_neg, div_eq_mul_inv]; ring
  refine ⟨by simp [rpath, w0], by simp [rpath, l0], by simp [rpath, r0], hcomp wc, hcomp (huniv ▸ lc 0), hcomp (huniv ▸ rc 0),
    fun t => lw _ ENNReal.coe_lt_top 0, fun t => wr _ ENNReal.coe_lt_top 0, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, hle, hre, fun t ht => ?_⟩
  · have h1 := we t.toNNReal ENNReal.coe_lt_top
    rw [Real.coe_toNNReal _ ht, Fin.sum_univ_one, Fin.sum_univ_one, sqrt4] at h1
    have e : ∀ (ρ : ℝ) (v : ℝ → ℝ), ∫ s in (0 : ℝ)..t, ρ / (rpath w s - v s) = -(ρ / 2) * ∫ s in (0 : ℝ)..t, 2 / (v s - rpath w s) :=
      fun ρ v => by
        rw [hconv, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [div_eq_mul_inv]; ring
    have h2 := e (ρL 0) (rpath (vL 0))
    have h3 := e (ρR 0) (rpath (vR 0))
    rw [← hle t ht] at h2
    rw [← hre t ht] at h3
    have h4 : rpath w t = 2 * rpath b t + (∫ s in (0 : ℝ)..t, ρL 0 / (rpath w s - rpath (vL 0) s)) +
      ∫ s in (0 : ℝ)..t, ρR 0 / (rpath w s - rpath (vR 0) s) := h1
    rw [h4, h2, h3]; ring
  · have := il t.toNNReal ENNReal.coe_lt_top 0
    rw [Real.coe_toNNReal _ ht] at this
    rw [hconv]; exact this.const_mul _
  · have := ir t.toNNReal ENNReal.coe_lt_top 0
    rw [Real.coe_toNNReal _ ht] at this
    rw [hconv]; exact this.const_mul _
  · have := measure_eq_zero_iff_ae_notMem.1 (cr 0)
    filter_upwards [this] with s hs hs' h
    exact hs ⟨hs'.1.le, ENNReal.coe_lt_top, h.symm⟩

variable {W VL VR B : ℝ → ℝ}

/-- **The driver is Hölder.** -/
theorem RP.hol (h : RP ρL ρR W VL VR B) (hL : Wt ρL) (hR : Wt ρR) {N : ℕ} (hB : Hol B N) : Hol W N := by
  intro a ha
  obtain ⟨C, hC, hCb⟩ := hB (max a 0) (max_lt ha (by norm_num))
  have key : ∀ t ∈ Icc (0 : ℝ) N, ∀ t' ∈ Icc (0 : ℝ) N, t ≤ t' → t' - t ≤ 1 / 2 →
      |W t' - W t| ≤ (6 * C + 4) * (t' - t) ^ (max a 0) := by
    intro t ht t' ht' htt hs
    set o := C * (t' - t) ^ (max a 0) with ho
    have hs0 : 0 ≤ t' - t := by linarith
    have ho0 : 0 ≤ o := by positivity
    have hbo : ∀ r ∈ Icc t t', |B r - B t| ≤ o := fun r hr => by
      have h1 := hCb r ⟨ht.1.trans hr.1, hr.2.trans ht'.2⟩ t ht (by rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2])
      rw [abs_of_nonneg (by linarith [hr.1] : 0 ≤ r - t)] at h1
      refine h1.trans ?_
      rw [ho]
      have := Real.rpow_le_rpow (by linarith [hr.1] : 0 ≤ r - t) (by linarith [hr.2] : r - t ≤ t' - t) (le_max_right a 0)
      gcongr
    have hsubi : ∀ {f : ℝ → ℝ}, (∀ t, 0 ≤ t → IntervalIntegrable f volume 0 t) → ∀ c d, 0 ≤ c → c ≤ d → IntervalIntegrable f volume c d :=
      fun hf c d hc hcd => (hf c hc).symm.trans (hf d (hc.trans hcd))
    have hinc : ∀ {v f : ℝ → ℝ}, (∀ t, 0 ≤ t → IntervalIntegrable f volume 0 t) → (∀ t, 0 ≤ t → v t = ∫ s in (0 : ℝ)..t, f s) →
        ∀ c d, 0 ≤ c → c ≤ d → v d - v c = ∫ s in c..d, f s := fun hf hv c d hc hcd => by
      rw [hv d (hc.trans hcd), hv c hc, intervalIntegral.integral_interval_sub_left (hf d (hc.trans hcd)) (hf c hc)]
    have hRmono : ∀ r ∈ Icc t t', 0 ≤ VR r - VR t := fun r hr => by
      rw [hinc h.ir h.re t r ht.1 hr.1]
      exact intervalIntegral.integral_nonneg hr.1 fun s _ => div_nonneg (by norm_num) (by linarith [h.wr s])
    have hLmono : ∀ r ∈ Icc t t', VL r - VL t ≤ 0 := fun r hr => by
      rw [hinc h.il h.le t r ht.1 hr.1, ← neg_nonneg, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg hr.1 fun s _ => by
        rw [← div_neg]; exact div_nonneg (by norm_num) (by linarith [h.lw s])
    have hWe : ∀ r ∈ Icc t t', W r - W t = 2 * (B r - B t) - ρL 0 / 2 * (VL r - VL t) - ρR 0 / 2 * (VR r - VR t) := fun r hr => by
      rw [h.we r (ht.1.trans hr.1), h.we t ht.1]; ring
    have hVR : VR t' - VR t ≤ 4 * o + 4 * Real.sqrt (t' - t) := by
      refine force_step htt ho0 h.wc.continuousOn h.rc.continuousOn (fun r _ => h.wr r) (hsubi h.ir t t' ht.1 htt)
        (fun a ha => hinc h.ir h.re a t' (ht.1.trans ha.1) ha.2) fun r hr => ?_
      rw [hWe r hr]
      have h1 := (abs_le.1 (hbo r hr)).2
      have h2 := hRmono r hr
      have h3 := hLmono r hr
      rcases hL with e | e <;> rcases hR with e' | e' <;> rw [e, e'] <;> linarith
    have hVL : (-VL t') - (-VL t) ≤ 4 * o + 4 * Real.sqrt (t' - t) := by
      have e : (fun r => 2 / (-VL r - -W r)) = fun r => -(2 / (VL r - W r)) := by
        funext r; rw [← div_neg]; congr 1; ring
      refine force_step (w := fun r => -W r) (v := fun r => -VL r) htt ho0 h.wc.neg.continuousOn h.lc.neg.continuousOn
        (fun r _ => neg_le_neg (h.lw r)) (by rw [e]; exact (hsubi h.il t t' ht.1 htt).neg)
        (fun a ha => ?_) fun r hr => ?_
      · rw [e, intervalIntegral.integral_neg, ← hinc h.il h.le a t' (ht.1.trans ha.1) ha.2]; ring
      · have h0 := hWe r hr
        have h1 := (abs_le.1 (hbo r hr)).1
        have h2 := hRmono r hr
        have h3 := hLmono r hr
        show -W r - -W t ≤ 2 * o + 1 / 2 * (-VL r - -VL t)
        rcases hL with e | e <;> rcases hR with e' | e' <;> rw [e, e'] at h0 <;> linarith
    have hsq : Real.sqrt (t' - t) ≤ (t' - t) ^ (max a 0) := by
      rcases hs0.eq_or_lt with h0 | h0
      · rw [← h0, Real.sqrt_zero]; positivity
      · rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge h0 (by linarith) (max_le ha.le (by norm_num))
    have htt' : t' ∈ Icc t t' := right_mem_Icc.2 htt
    have h0 := hWe t' htt'
    have h1 := abs_le.1 (hbo t' htt')
    have h2 := hRmono t' htt'
    have h3 := hLmono t' htt'
    have e1 : (6 * C + 4) * (t' - t) ^ (max a 0) = 6 * o + 4 * (t' - t) ^ (max a 0) := by rw [ho]; ring
    rw [e1, abs_le]
    rcases hL with e | e <;> rcases hR with e' | e' <;> rw [e, e'] at h0 <;> constructor <;> linarith [h1.1, h1.2]
  have hfin : ∀ t ∈ Icc (0 : ℝ) N, ∀ t' ∈ Icc (0 : ℝ) N, t ≤ t' → t' - t ≤ 1 / 2 → |W t' - W t| ≤ (6 * C + 4) * (t' - t) ^ a := by
    intro t ht t' ht' htt hs
    rcases htt.eq_or_lt with rfl | hlt
    · rw [sub_self, abs_zero]; positivity
    · refine (key t ht t' ht' htt hs).trans ?_
      have := Real.rpow_le_rpow_of_exponent_ge (by linarith : 0 < t' - t) (by linarith) (le_max_left a 0)
      gcongr
  refine ⟨6 * C + 4, by positivity, fun s hs t ht hst => ?_⟩
  rcases le_total t s with hts | hts
  · rw [abs_of_nonneg (by linarith : 0 ≤ s - t)] at hst ⊢
    exact hfin t ht s hs hts hst
  · rw [abs_sub_comm (W s), abs_sub_comm s] at *
    rw [abs_of_nonneg (by linarith : 0 ≤ t - s)] at hst ⊢
    exact hfin s hs t ht hts hst

/-- **The force points are apart** when a point of size `≥ c₀` is near the tip. -/
theorem RP.apart (h : RP ρL ρR W VL VR B) {z : ℂ} (hz : 0 < z.im) {c₀ s : ℝ} (hc : 0 < c₀) (hzc : c₀ ≤ ‖z‖) (hs : 0 ≤ s) {u : ℝ → ℂ}
    (hu : IsForwardSol W z s u) (hus : ‖u s‖ ≤ c₀ / 2) : c₀ / 8 ≤ VR s - VL s := by
  by_contra hlt
  push Not at hlt
  set η := c₀ / 8 with hη
  have hη0 : 0 < η := by positivity
  have hsubi : ∀ {f : ℝ → ℝ}, (∀ t, 0 ≤ t → IntervalIntegrable f volume 0 t) → ∀ c d, 0 ≤ c → c ≤ d → IntervalIntegrable f volume c d :=
    fun hf c d hc hcd => (hf c hc).symm.trans (hf d (hc.trans hcd))
  have hRm : ∀ r ∈ Icc 0 s, VR r ≤ VR s := fun r hr => by
    have h1 : VR s - VR r = ∫ q in r..s, 2 / (VR q - W q) := by
      rw [h.re s hs, h.re r hr.1, intervalIntegral.integral_interval_sub_left (h.ir s hs) (h.ir r hr.1)]
    have := intervalIntegral.integral_nonneg (μ := volume) hr.2 fun q (_ : q ∈ Icc r s) =>
      div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith [h.wr q] : 0 ≤ VR q - W q)
    linarith
  have hLm : ∀ r ∈ Icc 0 s, VL s ≤ VL r := fun r hr => by
    have h1 : VL s - VL r = ∫ q in r..s, 2 / (VL q - W q) := by
      rw [h.le s hs, h.le r hr.1, intervalIntegral.integral_interval_sub_left (h.il s hs) (h.il r hr.1)]
    have h2 := intervalIntegral.integral_nonneg (μ := volume) hr.2 fun q (_ : q ∈ Icc r s) =>
      div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith [h.lw q] : 0 ≤ -(VL q - W q))
    have e : ∫ q in r..s, 2 / -(VL q - W q) = -∫ q in r..s, 2 / (VL q - W q) := by
      rw [← intervalIntegral.integral_neg]; simp only [div_neg]
    linarith
  have hR0 : 0 ≤ VR s := by have := hRm 0 ⟨le_rfl, hs⟩; rwa [h.r0] at this
  have hL0 : VL s ≤ 0 := by have := hLm 0 ⟨le_rfl, hs⟩; rwa [h.l0] at this
  have hWb : ∀ r ∈ Icc 0 s, |W r| ≤ η := fun r hr => abs_le.2
    ⟨by linarith [hLm r hr, h.lw r], by linarith [hRm r hr, h.wr r]⟩
  -- the time is short
  have hst : s ≤ η ^ 2 / 2 := by
    have h1 : ∫ _q in (0 : ℝ)..s, 2 / η ≤ ∫ q in (0 : ℝ)..s, 2 / (VR q - W q) := by
      refine intervalIntegral.integral_mono_ae_restrict hs intervalIntegrable_const (h.ir s hs) ?_
      have h2 := h.nr s hs
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      have h0 : ∀ᵐ q : ℝ, q ≠ 0 := by simp [ae_iff]
      filter_upwards [h2, h0] with q hq hq0 hq'
      have hne := hq ⟨lt_of_le_of_ne hq'.1 (Ne.symm hq0), hq'.2⟩
      have h3 : 0 < VR q - W q := lt_of_le_of_ne (by linarith [h.wr q]) (Ne.symm (sub_ne_zero.2 hne))
      exact div_le_div_of_nonneg_left (by norm_num) h3 (by linarith [hRm q hq', hLm q hq', h.lw q])
    rw [← h.re s hs, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    have h2 : s * (2 / η) ≤ η := by linarith
    rw [mul_div_assoc', div_le_iff₀ hη0] at h2
    nlinarith
  -- the first time at which the solution is small
  set A := {r ∈ Icc 0 s | ‖u r‖ ≤ c₀ / 2} with hA
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hu.1.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) fun _ h => h.1
  obtain ⟨a, ha, hmin⟩ := hAc.exists_isLeast ⟨s, ⟨hs, le_rfl⟩, hus⟩
  have hu0 : u 0 = z := by
    have := (hu.2 0 ⟨le_rfl, hs⟩).2
    simpa [h.w0] using this
  have hbig : ∀ r ∈ Icc 0 a, c₀ / 2 ≤ ‖u r‖ := by
    have h1 : ∀ r ∈ Ico 0 a, c₀ / 2 ≤ ‖u r‖ := fun r hr => by
      by_contra hr'
      exact absurd (hmin ⟨⟨hr.1, hr.2.le.trans ha.1.2⟩, (not_le.1 hr').le⟩) (not_le.2 hr.2)
    have ha0 : 0 < a := lt_of_le_of_ne ha.1.1 fun h0 => by
      have := ha.2; rw [← h0, hu0] at this; linarith
    intro r hr
    have hcl : IsClosed {r ∈ Icc 0 a | c₀ / 2 ≤ ‖u r‖} :=
      (hu.1.mono (Icc_subset_Icc le_rfl ha.1.2)).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have h2 := closure_minimal (s := Ico 0 a) (t := {r ∈ Icc 0 a | c₀ / 2 ≤ ‖u r‖}) (fun r hr => ⟨⟨hr.1, hr.2.le⟩, h1 r hr⟩) hcl
    rw [closure_Ico ha0.ne] at h2
    exact (h2 hr).2
  have h1 := sol_step hu hz h.wc le_rfl ha.1.1 ha.1.2 (by positivity) hbig
  rw [hu0, h.w0, sub_zero, sub_zero] at h1
  have h2 := hWb a ha.1
  have h3 : 2 / (c₀ / 2) * a ≤ c₀ / 32 := by
    have h4 : a ≤ η ^ 2 / 2 := ha.1.2.trans hst
    calc 2 / (c₀ / 2) * a ≤ 2 / (c₀ / 2) * (η ^ 2 / 2) := by gcongr
      _ = c₀ / 32 := by rw [hη]; field_simp; norm_num
  have h4 := norm_sub_norm_le z (u a)
  rw [norm_sub_rev] at h4
  linarith [ha.2]

/-- **The weight of a visit.** -/
theorem visit_weight (hL : Wt ρL) (hR : Wt ρR) {c₀ : ℝ} (hc : 0 < c₀) : ∃ C : ℝ, 0 < C ∧
    ∀ (w : ℝ≥0 → ℝ) (vL vR : Fin 1 → ℝ≥0 → ℝ) (b : ℝ≥0 → ℝ), IsIntegratedSLEPath 4 (fun _ => 0) (fun _ => 0) ρL ρR w vL vR b ⊤ →
      ∀ y : ℝ, 0 < y → y ≤ 1 → y ≤ c₀ / 4 → ∀ z : ℂ, 0 < z.im → c₀ ≤ ‖z‖ → ∀ s : ℝ≥0, (∃ u, IsForwardSol (rpath w) z s u) →
        ‖fwdMap (rpath w) s z - y * Complex.I‖ ≤ y / 8 →
          crw (rpath w) s z ≤ C * y ^ (1 / 32 : ℝ) * Real.sqrt (obs ρL ρR (coordAt 4 z w vL vR b s, b s)) := by
  set C2 : ℝ := Real.log (8 / 7) + |Real.log (c₀ / 16)| with hC2
  have hl87 : 0 < Real.log (8 / 7) := Real.log_pos (by norm_num)
  refine ⟨Real.exp (1 / 32 * Real.log (8 / 7) + 1 / 8 * Real.log (9 / 8) + 1 / 16 * C2), Real.exp_pos _,
    fun w vL vR b hP y hy hy1 hyc z hz hzc s hsol hv => ?_⟩
  obtain ⟨u, hu⟩ := hsol
  have hrp := rp_of_path hP
  have huf : fwdMap (rpath w) s z = u s := fwdMap_eq hrp.wc hz hu ⟨s.coe_nonneg, le_rfl⟩
  set Z := fwdMap (rpath w) s z with hZ
  have him := (Complex.abs_im_le_norm (Z - y * Complex.I)).trans hv
  simp at him
  have hY1 : 7 / 8 * y ≤ Z.im := by linarith [(abs_le.1 him).1]
  have hZn : ‖Z‖ ≤ 9 / 8 * y := by
    have h2 := norm_sub_norm_le Z (y * Complex.I)
    simp [abs_of_pos hy] at h2
    linarith
  have hY0 : 0 < Z.im := by linarith
  have hZY : Z.im ≤ ‖Z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm Z)
  have hap := hrp.apart hz hc hzc s.coe_nonneg hu (by rw [← huf]; linarith)
  rw [rpath_coe, rpath_coe] at hap
  set QL : ℂ := Z - ((vL 0 s - w s : ℝ) : ℂ) with hQL
  set QR : ℂ := Z - ((vR 0 s - w s : ℝ) : ℂ) with hQR
  have hQLy : 7 / 8 * y ≤ ‖QL‖ := by
    have : QL.im = Z.im := by simp [hQL]
    rw [← this] at hY1
    exact hY1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hQRy : 7 / 8 * y ≤ ‖QR‖ := by
    have : QR.im = Z.im := by simp [hQR]
    rw [← this] at hY1
    exact hY1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hly : Real.log y ≤ 0 := Real.log_nonpos hy.le hy1
  have hl78 : Real.log (7 / 8 * y) = Real.log y - Real.log (8 / 7) := by
    rw [Real.log_mul (by norm_num) hy.ne', show (7 / 8 : ℝ) = (8 / 7)⁻¹ by norm_num, Real.log_inv]; ring
  have hlow : ∀ {q : ℝ}, 7 / 8 * y ≤ q → Real.log y - Real.log (8 / 7) ≤ Real.log q := fun hq => by
    rw [← hl78]; exact Real.log_le_log (by positivity) hq
  have hL' := hlow hQLy
  have hR' := hlow hQRy
  have hab := abs_nonneg (Real.log (c₀ / 16))
  have hQ : ρL 0 * Real.log ‖QL‖ + ρR 0 * Real.log ‖QR‖ ≤ -Real.log y + C2 := by
    rcases hL with e | e <;> rcases hR with e' | e' <;> rw [e, e']
    · linarith
    · linarith
    · linarith
    · have h1 : c₀ / 8 ≤ ‖QL - QR‖ := by
        have e3 : QL - QR = ((vR 0 s - vL 0 s : ℝ) : ℂ) := by rw [hQL, hQR]; push_cast; ring
        rw [e3, Complex.norm_real]; exact hap.trans (le_abs_self _)
      have h2 := norm_sub_le QL QR
      rcases le_total ‖QL‖ ‖QR‖ with h3 | h3
      · have h4 := Real.log_le_log (by positivity) (show c₀ / 16 ≤ ‖QR‖ by linarith)
        linarith [neg_abs_le (Real.log (c₀ / 16))]
      · have h4 := Real.log_le_log (by positivity) (show c₀ / 16 ≤ ‖QL‖ by linarith)
        linarith [neg_abs_le (Real.log (c₀ / 16))]
  have hZl : Real.log ‖Z‖ ≤ Real.log (9 / 8) + Real.log y := by
    rw [← Real.log_mul (by norm_num) hy.ne']; exact Real.log_le_log (hY0.trans_le hZY) hZn
  have hYl := hlow hY1
  have e1 : crw (rpath w) s z = Real.exp (1 / 64 * ((logDerivFwd (rpath w) s z).re - Real.log Z.im)) := by
    unfold crw
    rw [← hZ, Real.rpow_def_of_pos (by positivity), Real.log_div (Real.exp_pos _).ne' hY0.ne', Real.log_exp]
    congr 1; ring
  have e2 : obs ρL ρR (coordAt 4 z w vL vR b s, b s) = Real.exp (1 / 32 * (logDerivFwd (rpath w) s z).re + 1 / 32 * Real.log Z.im
      + -(1 / 4) * Real.log ‖Z‖ + ρL 0 * (-(1 / 8) * Real.log ‖QL‖) + ρR 0 * (-(1 / 8) * Real.log ‖QR‖)) := by
    unfold obs lobs
    rw [coordF_coordAt, Fin.sum_univ_one, Fin.sum_univ_one]; rfl
  rw [e1, e2, Real.sqrt_eq_rpow, ← Real.exp_mul, Real.rpow_def_of_pos hy, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

end OnePath

end CriticalFK.P860
