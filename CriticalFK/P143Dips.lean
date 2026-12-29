import CriticalFK.P143Walk

/-! # P143, part 12. Local records: definitions, and none at a fixed time -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 MoT.Lev

variable {μ : Measure SP}

/-- `h` is the value or the left limit at time `t`. -/
def Val (f : ℝ≥0 → ℝ) (t : ℝ≥0) (h : ℝ) : Prop := f t = h ∨ Function.leftLim f t = h

/-- The path is at least `h` just before `t`. -/
def BackAt (f : ℝ≥0 → ℝ) (t : ℝ≥0) (h : ℝ) : Prop := ∃ s < t, ∀ r ∈ Ioo s t, h ≤ f r

/-- The path is at least `h` just after `t`. -/
def FwdAt (f : ℝ≥0 → ℝ) (t : ℝ≥0) (h : ℝ) : Prop := ∃ s > t, ∀ r ∈ Ioo t s, h ≤ f r

lemma leftLim_zero (f : ℝ≥0 → ℝ) : Function.leftLim f 0 = f 0 :=
  leftLim_eq_of_eq_bot _ (show 𝓝[<] (0 : ℝ≥0) = ⊥ by simp)

lemma leftNeBot {t : ℝ≥0} (ht : 0 < t) : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩

lemma le_leftLim_of {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {s t : ℝ≥0} (hst : s < t) {h : ℝ}
    (hr : ∀ r ∈ Ioo s t, h ≤ f r) : h ≤ Function.leftLim f t := by
  have := leftNeBot (zero_le.trans_lt hst)
  apply ge_of_tendsto (hf.tendsto_nhdsLT_leftLim t)
  filter_upwards [Ioo_mem_nhdsLT hst] with r hr' using hr r hr'

lemma le_value_of {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {s t : ℝ≥0} (hst : t < s) {h : ℝ}
    (hr : ∀ r ∈ Ioo t s, h ≤ f r) : h ≤ f t := by
  apply ge_of_tendsto (hf.isRightContinuous t).tendsto
  filter_upwards [Ioo_mem_nhdsGT hst] with r hr' using hr r hr'

/-! ## The reversed and reflected path -/

def back (q : ℝ≥0) (w : SP) : SP := neg (rev q w)

lemma back_preserving (hμ : IsC μ) (q : ℝ≥0) : MeasurePreserving (back q) μ μ :=
  (neg_preserving hμ).comp (rev_preserving hμ q)

lemma back_val {q u : ℝ≥0} (h : u < q) (w : SP) :
    (back q w).val u = Function.leftLim w.val (q - u) - w.val q := by
  rw [back, neg_val, rev_lt h]; ring

lemma back_leftLim {q u : ℝ≥0} (h0 : 0 < u) (h : u ≤ q) (w : SP) :
    Function.leftLim (back q w).val u = w.val (q - u) - w.val q := by
  have := leftNeBot h0
  apply tendsto_nhds_unique ((back q w).property.tendsto_nhdsLT_leftLim u)
  apply (((tendsto_leftLim_right w.property _).comp (tendsto_sub_right h)).sub_const (w.val q)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (back_val (lt_of_lt_of_le hs h) w).symm

lemma back_sub {q t : ℝ≥0} (h : t ≤ q) : q - (q - t) = t := tsub_tsub_cancel_of_le h

lemma back_Val {q t : ℝ≥0} (h0 : 0 < t) (h : t < q) (w : SP) {a : ℝ} (hv : Val w.val t a) :
    Val (back q w).val (q - t) (a - w.val q) := by
  have h1 : 0 < q - t := tsub_pos_of_lt h
  have h2 : q - t < q := tsub_lt_self (h0.trans h) h0
  rcases hv with hv | hv
  · right; rw [back_leftLim h1 tsub_le_self, back_sub h.le, hv]
  · left; rw [back_val h2, back_sub h.le, hv]

lemma back_ge {q s t : ℝ≥0} (ht : t ≤ q) (w : SP) {a : ℝ} (hr : ∀ r ∈ Ioo s t, a ≤ w.val r) :
    ∀ u ∈ Ioo (q - t) (q - s), a - w.val q ≤ (back q w).val u := by
  intro u hu
  have hs : s < q := by
    by_contra hh
    push Not at hh
    have := hu.2
    rw [tsub_eq_zero_of_le hh] at this
    exact absurd this (not_lt.2 zero_le)
  have huq : u < q := hu.2.trans_le tsub_le_self
  rw [back_val huq]
  have h1 : s < q - u := lt_tsub_comm.1 hu.2
  have h2 : q - u < t := by
    rw [tsub_lt_iff_left huq.le]
    have := hu.1
    rwa [tsub_lt_iff_right ht] at this
  have := le_leftLim_of w.property h1 fun r hr' => hr r ⟨hr'.1, hr'.2.trans h2⟩
  linarith

/-! ## No record at a fixed time -/

lemma stayP_small (hμ : IsC μ) {c : ℝ≥0∞} (h : ∀ m : ℕ, c ≤ stayP μ m) : c = 0 := by
  by_contra hc
  have hc2 : c * c ≠ 0 := mul_ne_zero hc hc
  have hb : ∀ m : ℕ, ((m : ℝ≥0∞) + 1) * (c * c) ≤ 1 := fun m =>
    (mul_le_mul_right (mul_le_mul' (h m) (h m)) _).trans (stayP_bound hμ m)
  have ht : ∀ m : ℕ, (m : ℝ≥0∞) ≤ (c * c)⁻¹ := fun m => by
    refine ENNReal.le_inv_iff_mul_le.2 (le_trans ?_ (hb m))
    gcongr
    exact le_self_add
  have hfin : (c * c)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hc2
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hfin
  exact absurd (ht m) (not_le.2 hm)

lemma dip_zero (hμ : IsC μ) : ∀ᵐ w ∂μ, ¬ FwdAt w.val 0 (w.val 0) := by
  have h1 : ∀ n : ℕ, ∀ᵐ w ∂μ, ¬ ∀ r < (1 / ((n : ℝ≥0) + 1)), 0 ≤ w.val r := by
    intro n
    rw [ae_iff]
    simp only [not_not]
    apply stayP_small hμ
    intro m
    have hτ : 0 < (1 / ((n : ℝ≥0) + 1)) / ((m : ℝ≥0) + 1) := by positivity
    rw [← stay_scale hμ hτ]
    apply measure_mono
    intro w hw j hj
    apply hw
    rw [pt, ← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    exact_mod_cast Nat.lt_succ_of_le hj
  filter_upwards [ae_all_iff.2 h1, hμ.levy.zero] with w hw h0 hf
  have h0' : w.val 0 = 0 := h0
  obtain ⟨s, hs, hr⟩ := hf
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ≥0) < s from hs)
  apply hw n
  intro r hrn
  rcases eq_or_lt_of_le (zero_le (a := r)) with h | h
  · rw [← h, h0']
  · have := hr r ⟨h, hrn.trans hn⟩
    rwa [h0'] at this

lemma dip_fwd (hμ : IsC μ) (q : ℝ≥0) : ∀ᵐ w ∂μ, ¬ FwdAt w.val q (w.val q) := by
  filter_upwards [(shift_preserving hμ q).quasiMeasurePreserving.ae (dip_zero hμ)] with w hw hf
  obtain ⟨s, hs, hr⟩ := hf
  refine hw ⟨s - q, tsub_pos_of_lt hs, fun r hr' => ?_⟩
  have h := hr (q + r) ⟨lt_add_of_pos_right _ hr'.1, lt_tsub_iff_left.1 hr'.2⟩
  simp only [shift_val, add_zero, sub_self]
  linarith

lemma dip_back (hμ : IsC μ) {q : ℝ≥0} (hq : 0 < q) : ∀ᵐ w ∂μ, ¬ BackAt w.val q (w.val q) := by
  have := hμ.prob
  filter_upwards [(back_preserving hμ q).quasiMeasurePreserving.ae (dip_zero hμ),
    Jumps.no_fixed_jump hμ.levy q] with w hw hj hf
  obtain ⟨s, hs, hr⟩ := hf
  have hj' : Function.leftLim w.val q = w.val q := hj
  refine hw ⟨q - s, tsub_pos_of_lt hs, fun u hu => ?_⟩
  have h := back_ge le_rfl w hr u (by rwa [tsub_self])
  rwa [back_val hq, tsub_zero, hj']

/-- A nontrivial local record at time `t`. -/
def Loc (f : ℝ≥0 → ℝ) (t : ℝ≥0) : Prop := ∃ h, Val f t h ∧ (BackAt f t h ∨ FwdAt f t h)

theorem no_fixed_record (hμ : IsC μ) {q : ℝ≥0} (hq : 0 < q) : ∀ᵐ w ∂μ, ¬ Loc w.val q := by
  have := hμ.prob
  filter_upwards [dip_fwd hμ q, dip_back hμ hq, Jumps.no_fixed_jump hμ.levy q] with w h1 h2 h3
  rintro ⟨h, hv, hr⟩
  have h3' : Function.leftLim w.val q = w.val q := h3
  have hh : h = w.val q := by
    rcases hv with hv | hv
    · exact hv.symm
    · rw [← hv, h3']
  rw [hh] at hr
  exact hr.elim h2 h1

end CriticalFK.P143
