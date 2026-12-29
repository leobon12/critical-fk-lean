import CriticalFK.P456PathLaw
import CriticalFK.P456IdentB

/-! # P456. The law of the pieces is the law of the bridge -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev BoundedContinuousFunction
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (IsCauchySide IsBridge Masses bridgeLaw)
open P143 (shift back shift_val leftNeBot)

variable {μ : Measure SP} {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {M : ℝ × ℝ → Measure SP} {H : E → ℝ≥0∞}

/-- The common value of both sides, for one path. -/
def Cm (n1 : ℝ → ℝ → ℝ≥0∞) (H : E → ℝ≥0∞) (t : ℝ≥0) (p : ℝ × ℝ) (w : SP) : ℝ≥0∞ :=
  if (t : ℝ) < p.2 ∧ Ps t p.1 w then H (p, stop t (addc p.1 w)) * n1 (p.1 + w.val t) (p.2 - t) else 0

lemma meas_Cm (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hH : Measurable H) (t : ℝ≥0) :
    Measurable fun q : (ℝ × ℝ) × SP => Cm n1 H t q.1 q.2 := by
  have m1 : Measurable fun q : (ℝ × ℝ) × SP => q.1.1 := by fun_prop
  have m2 : Measurable fun q : (ℝ × ℝ) × SP => q.1.2 := by fun_prop
  have mv : Measurable fun q : (ℝ × ℝ) × SP => q.2.val t := (meas_at t).comp measurable_snd
  have s1 : MeasurableSet {q : (ℝ × ℝ) × SP | (t : ℝ) < q.1.2} := measurableSet_lt measurable_const m2
  exact .ite (s1.inter (measSet_Ps m1 measurable_snd)) ((hH.comp (measurable_fst.prodMk ((meas_stop t).comp (meas_addc m1 measurable_snd)))).mul
    (hn.comp ((m1.add mv).prodMk (m2.sub_const _)))) measurable_const

lemma bridge_test (hμ : IsCauchySide μ) (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hb : IsBridge n1 μ M) (hH : Measurable H) (t : ℝ≥0) :
    ∫⁻ q, (if (t : ℝ) < q.1.2 then H (q.1, stop t q.2) else 0) ∂bridgeLaw n1 M = ∫⁻ p in S41.quadrant, ∫⁻ w, Cm n1 H t p w ∂μ := by
  have m0 : Measurable fun e : E => if (t : ℝ) < e.1.2 then H (e.1, stop t e.2) else 0 :=
    .ite (measurableSet_lt measurable_const (by fun_prop)) (hH.comp (measurable_fst.prodMk ((meas_stop t).comp measurable_snd))) measurable_const
  rw [lint_bridge hn hb.meas hb.prob m0]
  refine lintegral_congr_ae ?_
  filter_upwards [hb.pre t, ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp hpQ
  by_cases ht : (t : ℝ) < p.2
  · have h1 : Measurable[MeasurableSpace.comap (fun x : SP => x.val) MeasurableSpace.pi] fun x : SP => H (p, x) := hH.comp measurable_prodMk_left
    obtain ⟨F, hF, hFe⟩ := h1.exists_eq_measurable_comp
    have hFe' : ∀ x, H (p, x) = F x.val := fun x => congrFun hFe x
    have h2 := hp ht F hF
    have e1 : ∫⁻ x, (if (t : ℝ) < p.2 then H (p, stop t x) else 0) ∂M p = ∫⁻ x, F (fun s => x.val (min s t)) ∂M p :=
      lintegral_congr fun x => by rw [ite_eq_left ht, hFe']; rfl
    rw [e1, h2]
    have h0 : -p.1 ≠ 0 := (neg_neg_of_pos hpQ.1).ne
    refine lintegral_congr_ae ((avoid hμ h0).mono fun w hw => ?_)
    have h3 := Ps_iff (t := t) hw
    dsimp only
    rw [Cm]
    by_cases h4 : Ps t p.1 w
    · rw [ite_eq_left (h3.2 h4), ite_eq_left ⟨ht, h4⟩, hFe']; rfl
    · rw [ite_eq_right fun h => h4 (h3.1 h), ite_eq_right fun h => h4 h.2]
  · have e1 : ∀ x, (if (t : ℝ) < p.2 then H (p, stop t x) else 0) = 0 := fun x => ite_eq_right ht
    have e2 : ∀ w, Cm n1 H t p w = 0 := fun w => ite_eq_right fun h => ht h.1
    simp only [e1, e2, lintegral_zero, mul_zero]

/-- Change of the two lengths. -/
lemma trans_len (t : ℝ≥0) {w : SP} (h0 : w.val 0 = 0) :
    ∫⁻ q in S41.quadrant, n1 q.1 q.2 * Th H t w q = ∫⁻ p in S41.quadrant, Cm n1 H t p w := by
  have hQ : MeasurableSet S41.quadrant := measurableSet_Ioi.prod measurableSet_Ioi
  rw [← lintegral_indicator hQ, ← lintegral_indicator hQ,
    ← lintegral_add_right_eq_self (μ := (volume : Measure (ℝ × ℝ))) (S41.quadrant.indicator fun q => n1 q.1 q.2 * Th H t w q) (w.val t, -(t : ℝ))]
  refine lintegral_congr fun p => ?_
  have e1 : (p + (w.val t, -(t : ℝ))).1 = p.1 + w.val t := rfl
  have e2 : (p + (w.val t, -(t : ℝ))).2 = p.2 - t := by change p.2 + -(t : ℝ) = _; ring
  have hT : Th H t w (p + (w.val t, -(t : ℝ))) = if Ps t p.1 w then H (p, stop t (addc p.1 w)) else 0 := by
    rw [Th, e1, e2, add_sub_cancel_right, sub_add_cancel]
  by_cases hP : Ps t p.1 w
  · have a1 : 0 < p.1 := by
      have h1 : min (mn t w) (w.val t) ≤ 0 := by
        rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with e | e
        · rw [← e, h0]; exact min_le_right _ _
        · exact (min_le_left _ _).trans ((mn_le e w).trans_eq h0)
      have : 0 < p.1 + min (mn t w) (w.val t) := hP
      linarith
    have a2 : 0 < p.1 + w.val t := hP.trans_le (add_le_add_right (min_le_right _ _) _)
    have hm : p + (w.val t, -(t : ℝ)) ∈ S41.quadrant ↔ (t : ℝ) < p.2 := by
      constructor
      · intro h
        have h2 : (0 : ℝ) < (p + (w.val t, -(t : ℝ))).2 := h.2
        rw [e2] at h2; linarith
      · intro h
        refine ⟨?_, ?_⟩
        · change (0 : ℝ) < (p + (w.val t, -(t : ℝ))).1; rw [e1]; exact a2
        · change (0 : ℝ) < (p + (w.val t, -(t : ℝ))).2; rw [e2]; linarith
    by_cases ht : (t : ℝ) < p.2
    · rw [indicator_of_mem (hm.2 ht), indicator_of_mem (show p ∈ S41.quadrant from ⟨a1, t.2.trans_lt ht⟩), hT, ite_eq_left hP, Cm, ite_eq_left ⟨ht, hP⟩, e1, e2, mul_comm]
    · rw [indicator_of_notMem fun h => ht (hm.1 h)]
      by_cases hp : p ∈ S41.quadrant
      · rw [indicator_of_mem hp, Cm, ite_eq_right fun h => ht h.1]
      · rw [indicator_of_notMem hp]
  · have l0 : S41.quadrant.indicator (fun q => n1 q.1 q.2 * Th H t w q) (p + (w.val t, -(t : ℝ))) = 0 := by
      by_cases hp : p + (w.val t, -(t : ℝ)) ∈ S41.quadrant
      · rw [indicator_of_mem hp, hT, ite_eq_right hP, mul_zero]
      · rw [indicator_of_notMem hp]
    rw [l0]
    by_cases hp : p ∈ S41.quadrant
    · rw [indicator_of_mem hp, Cm, ite_eq_right fun h => hP h.2]
    · rw [indicator_of_notMem hp]

section
variable (h1 : S42.Q10_exponent) (h2 : S42.Q10_unique) (hμ : IsCauchySide μ) (hm : Masses n1 n3 c) (hb : IsBridge n1 μ M)
include h1 h2 hμ hm hb

/-- **Comparison up to a fixed time.** -/
theorem test_eq (hH : Measurable H) (t : ℝ≥0) :
    ∫⁻ e, (if (t : ℝ) < e.1.2 then H (e.1, stop t e.2) else 0) ∂BB μ =
      ENNReal.ofReal (kc c) * ∫⁻ q, (if (t : ℝ) < q.1.2 then H (q.1, stop t q.2) else 0) ∂bridgeLaw n1 M := by
  have := hμ.prob
  have mC := meas_Cm hm.meas1 hH t
  have hs : ∫⁻ p in S41.quadrant, ∫⁻ w, Cm n1 H t p w ∂μ = ∫⁻ w, (∫⁻ p in S41.quadrant, Cm n1 H t p w) ∂μ := lintegral_lintegral_swap mC.aemeasurable
  rw [BB_test hH hμ, bridge_test hμ hm.meas1 hb hH, hs, ← lintegral_const_mul _ mC.lintegral_prod_left']
  refine lintegral_congr_ae ((start0 hμ).mono fun w hw => ?_)
  beta_reduce
  rw [len_law h1 h2 hμ hm (G := Th H t w) ((meas_Th hH).comp measurable_prodMk_left), trans_len t hw]

/-- The last dyadic time before the end. -/
def kn (n : ℕ) (e : E) : ℕ := ⌈e.1.2 * 2 ^ n⌉₊ - 1
def tn (n k : ℕ) : ℝ≥0 := k / 2 ^ n
def cutn (n : ℕ) (e : E) : E := (e.1, cut (tn n (kn n e)) 0 e.2)

omit h1 h2 hμ hm hb in
lemma meas_kn (n : ℕ) : Measurable (kn n) := by
  have : Measurable fun e : E => ⌈e.1.2 * 2 ^ n⌉₊ := Nat.measurable_ceil.comp (by fun_prop)
  exact (measurable_of_countable (fun k : ℕ => k - 1)).comp this

omit h1 h2 hμ hm hb in
lemma kn_bounds (n : ℕ) {e : E} (hT : 0 < e.1.2) : (tn n (kn n e) : ℝ) < e.1.2 ∧ e.1.2 ≤ tn n (kn n e) + (1 / 2 ^ n : ℝ≥0) := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : 0 < ⌈e.1.2 * 2 ^ n⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h2 : kn n e < ⌈e.1.2 * 2 ^ n⌉₊ := Nat.sub_lt h1 one_pos
  have h3 := Nat.lt_ceil.1 h2
  have h4 : (⌈e.1.2 * 2 ^ n⌉₊ : ℝ) = kn n e + 1 := by
    rw [kn]; push_cast [Nat.cast_sub h1]; ring
  have h5 := Nat.le_ceil (e.1.2 * 2 ^ n)
  rw [h4] at h5
  constructor
  · rw [tn]; push_cast; rwa [div_lt_iff₀ hp]
  · rw [tn]; push_cast; rwa [← add_div, le_div_iff₀ hp]

/-- Comparison of the path cut at the last dyadic time. -/
lemma cutn_eq (n : ℕ) {Ψ : E → ℝ≥0∞} (hΨ : Measurable Ψ) : ∫⁻ e, Ψ (cutn n e) ∂BB μ = ENNReal.ofReal (kc c) * ∫⁻ q, Ψ (cutn n q) ∂bridgeLaw n1 M := by
  let Hk : ℕ → E → ℝ≥0∞ := fun k e => if kn n e = k then Ψ (e.1, cut (tn n k) 0 e.2) else 0
  have mH : ∀ k, Measurable (Hk k) := fun k => .ite (meas_kn n (measurableSet_singleton k))
    (hΨ.comp (measurable_fst.prodMk (meas_cut' measurable_const measurable_const measurable_snd))) measurable_const
  have hs : ∀ e : E, 0 < e.1.2 → Ψ (cutn n e) = ∑' k, if (tn n k : ℝ) < e.1.2 then Hk k (e.1, stop (tn n k) e.2) else 0 := by
    intro e he
    have e1 : ∀ k, kn n (e.1, stop (tn n k) e.2) = kn n e := fun _ => rfl
    have e2 : ∀ t : ℝ≥0, cut t 0 (stop t e.2) = cut t 0 e.2 := fun t => Subtype.ext (funext fun r => by
      change (if r < t then e.2.val (min r t) - 0 else 0) = if r < t then e.2.val r - 0 else 0
      split_ifs with h
      · rw [min_eq_left h.le]
      · rfl)
    rw [tsum_eq_single (kn n e)]
    · rw [ite_eq_left (kn_bounds n he).1]
      simp only [Hk, e1, e2]
      exact (ite_eq_left trivial).symm
    · intro k hk
      split_ifs
      · simp only [Hk, e1]; exact ite_eq_right hk.symm
      · rfl
  have ms : ∀ k, Measurable fun e : E => if (tn n k : ℝ) < e.1.2 then Hk k (e.1, stop (tn n k) e.2) else 0 := fun k =>
    .ite (measurableSet_lt measurable_const (by fun_prop)) ((mH k).comp (measurable_fst.prodMk ((meas_stop _).comp measurable_snd))) measurable_const
  have a1 : ∀ᵐ e ∂BB μ, 0 < e.1.2 := (ae_GE hμ).mono fun e he => he.pT
  have a2 : ∀ᵐ q ∂bridgeLaw n1 M, 0 < q.1.2 := by
    have hS : MeasurableSet {q : E | 0 < q.1.2}ᶜ := (measurableSet_lt measurable_const (by fun_prop)).compl
    refine mem_ae_iff.2 ?_
    have h := lint_bridge hm.meas1 hb.meas hb.prob (measurable_one.indicator hS)
    rw [lintegral_indicator_one hS] at h
    refine h.trans (lintegral_eq_zero_of_ae_eq_zero ?_)
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    have h0 : (0 : ℝ) < p.2 := hp.2
    simp [h0]
  rw [lintegral_congr_ae (a1.mono fun e he => hs e he), lintegral_congr_ae (a2.mono fun e he => hs e he), lintegral_tsum fun k => (ms k).aemeasurable,
    lintegral_tsum fun k => (ms k).aemeasurable, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun k => test_eq h1 h2 hμ hm hb (mH k) _

end

end CriticalFK.P456
