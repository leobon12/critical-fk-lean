import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! L5.8a, analytic part: the one-side cost at total length one, as an absolutely
convergent integral. The exponent is `q = p - 2 ∈ (-1,0]`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P156

def ff (q u : ℝ) : ℝ := ((1 + u) ^ q - 1) / u ^ 2
def cc (q u : ℝ) : ℝ := u ^ q / (1 - u) ^ 2
def sig (q u : ℝ) : ℝ := ff q u + ff q (-u)

/-- The one-side cost with all cutoffs removed. -/
def side (q l : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..l, sig q u) + (∫ u in Ioi l, ff q u) - 1 / l + ∫ u in (0 : ℝ)..l, cc q u

variable {q : ℝ}

lemma bern {t a : ℝ} (ht : 0 < t) (h0 : 0 ≤ a) (h1 : a ≤ 1) : t ^ (-a) ≤ 1 + a * (t⁻¹ - 1) := by
  have h := rpow_one_add_le_one_add_mul_self (s := t⁻¹ - 1)
    (by have := inv_pos.2 ht; linarith) h0 h1
  rwa [add_sub_cancel, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at h

lemma two_le (hq : q ≤ 0) {h : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) : 2 ≤ (1 + h) ^ q + (1 - h) ^ q := by
  have a : 0 < (1 + h) ^ q := Real.rpow_pos_of_pos (by linarith) _
  have b : 0 < (1 - h) ^ q := Real.rpow_pos_of_pos (by linarith) _
  have c : 1 ≤ (1 + h) ^ q * (1 - h) ^ q := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by nlinarith) (by nlinarith) hq
  nlinarith [sq_nonneg ((1 + h) ^ q - (1 - h) ^ q)]

lemma le_two (h0 : -1 < q) (hq : q ≤ 0) {h : ℝ} (hh : 0 ≤ h) (h1 : h < 1) :
    (1 + h) ^ q + (1 - h) ^ q ≤ 2 + 2 * (-q) * h ^ 2 / (1 - h ^ 2) := by
  have a := bern (t := 1 + h) (a := -q) (by linarith) (by linarith) (by linarith)
  have b := bern (t := 1 - h) (a := -q) (by linarith) (by linarith) (by linarith)
  rw [neg_neg] at a b
  have hp : 0 < 1 + h := by linarith
  have hm : 0 < 1 - h := by linarith
  have : 1 + -q * ((1 + h)⁻¹ - 1) + (1 + -q * ((1 - h)⁻¹ - 1)) =
      2 + 2 * (-q) * h ^ 2 / (1 - h ^ 2) := by
    have : 1 - h ^ 2 = (1 + h) * (1 - h) := by ring
    rw [this]; field_simp; ring
  linarith

lemma sig_eq (q u : ℝ) : sig q u = ((1 + u) ^ q + (1 - u) ^ q - 2) / u ^ 2 := by
  unfold sig ff; rw [neg_sq, ← add_div]; congr 1; rw [← sub_eq_add_neg]; ring

lemma sig_nonneg (hq : q ≤ 0) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : 0 ≤ sig q u := by
  rw [sig_eq]; exact div_nonneg (by linarith [two_le hq h0 h1]) (sq_nonneg _)

lemma sig_le (h0 : -1 < q) (hq : q ≤ 0) {l u : ℝ} (hu : 0 ≤ u) (hl : u ≤ l) (hl1 : l < 1) :
    sig q u ≤ 2 * (-q) / (1 - l ^ 2) := by
  have hd : 0 < 1 - l ^ 2 := by nlinarith
  rcases hu.eq_or_lt with rfl | hu'
  · rw [sig_eq]; simp; exact div_nonneg (by linarith) hd.le
  · rw [sig_eq, div_le_iff₀ (by positivity)]
    have h := le_two h0 hq hu (hl.trans_lt hl1)
    have h2 : 2 * (-q) * u ^ 2 / (1 - u ^ 2) ≤ 2 * (-q) * u ^ 2 / (1 - l ^ 2) :=
      div_le_div_of_nonneg_left (by nlinarith [sq_nonneg u]) hd (by nlinarith)
    have h3 : 2 * -q / (1 - l ^ 2) * u ^ 2 = 2 * -q * u ^ 2 / (1 - l ^ 2) := by ring
    linarith

lemma measurable_ff (q : ℝ) : Measurable (ff q) := by unfold ff; fun_prop
lemma measurable_cc (q : ℝ) : Measurable (cc q) := by unfold cc; fun_prop
lemma measurable_sig (q : ℝ) : Measurable (sig q) :=
  (measurable_ff q).add ((measurable_ff q).comp measurable_neg)

lemma sig_int (h0 : -1 < q) (hq : q ≤ 0) {l : ℝ} (hl : 0 ≤ l) (hl1 : l < 1) :
    IntervalIntegrable (sig q) volume 0 l := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl]
  refine Measure.integrableOn_of_bounded (M := 2 * (-q) / (1 - l ^ 2)) (by simp)
    (measurable_sig q).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_of_nonneg (sig_nonneg hq hu.1.le (hu.2.trans_lt hl1))]
  exact sig_le h0 hq hu.1.le hu.2 hl1

lemma ff_abs (hq : q ≤ 0) {u : ℝ} (hu : 0 < u) : |ff q u| ≤ u ^ (-2 : ℝ) := by
  have h1 : (1 + u) ^ q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hq
  have h2 : 0 < (1 + u) ^ q := Real.rpow_pos_of_pos (by linarith) _
  rw [ff, abs_div, abs_of_nonneg (sq_nonneg u), Real.rpow_neg hu.le, Real.rpow_two,
    ← one_div]
  gcongr
  rw [abs_le]; constructor <;> linarith

lemma ff_int (hq : q ≤ 0) {l : ℝ} (hl : 0 < l) : IntegrableOn (ff q) (Ioi l) := by
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hl).mono'
    (measurable_ff q).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact ff_abs hq (hl.trans hu)

lemma cc_int (h0 : -1 < q) {l : ℝ} (hl : 0 ≤ l) (hl1 : l < 1) :
    IntervalIntegrable (cc q) volume 0 l := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := l) h0).mul_continuousOn
    (g := fun u => ((1 - u) ^ 2)⁻¹) (by
      apply ContinuousOn.inv₀ (by fun_prop)
      intro u hu
      rw [uIcc_of_le hl] at hu
      have : 0 < 1 - u := by linarith [hu.2]
      positivity)
  exact h.congr (by intro u _; simp [cc, div_eq_mul_inv])

lemma cutoff_eq (hq : q ≤ 0) {l ε R : ℝ} (hε : 0 < ε) (hεl : ε < l) (hl1 : l < 1)
    (hR : l ≤ R) :
    (∫ u in -l..-ε, ff q u) + (∫ u in ε..R, ff q u) =
      (∫ u in ε..l, sig q u) + ∫ u in l..R, ff q u := by
  have hc : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable (ff q) volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hu0 : 0 < u := (lt_min ha hb).trans_le hu.1
    unfold ff
    exact ContinuousAt.continuousWithinAt (by
      have : (1 + u) ≠ 0 := by linarith
      fun_prop (disch := first | assumption | positivity | (left; assumption)))
  have hn : IntervalIntegrable (fun u => ff q (-u)) volume ε l := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [uIcc_of_le hεl.le] at hu
    have hu0 : 0 < u := hε.trans_le hu.1
    have hu1 : u < 1 := hu.2.trans_lt hl1
    unfold ff
    exact ContinuousAt.continuousWithinAt (by
      have : (1 + -u) ≠ 0 := by linarith
      have h2 : (-u) ^ 2 ≠ 0 := by rw [neg_sq]; positivity
      fun_prop (disch := first | assumption | positivity | (left; assumption)))
  have h1 : (∫ u in -l..-ε, ff q u) = ∫ u in ε..l, ff q (-u) := by
    rw [intervalIntegral.integral_comp_neg]
  have hl : 0 < l := hε.trans hεl
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hc ε l hε hl)
    (hc l R hl (hl.trans_le hR))]
  unfold sig
  rw [intervalIntegral.integral_add (hc ε l hε hl) hn]
  ring

/-- Both cutoffs may be removed independently. -/
theorem side_limit (h0 : -1 < q) (hq : q ≤ 0) {l : ℝ} (hl : 0 < l) (hl1 : l < 1) :
    Tendsto (fun e : ℝ × ℝ => (∫ u in -l..-e.1, ff q u) + (∫ u in e.1..e.2, ff q u) - 1 / l +
      ∫ u in (0 : ℝ)..l, cc q u) ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 (side q l)) := by
  have hA : Tendsto (fun ε : ℝ => ∫ u in ε..l, sig q u) (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..l, sig q u)) := by
    have hz : Tendsto (fun ε : ℝ => ∫ u in (0 : ℝ)..ε, sig q u) (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hb : Tendsto (fun ε : ℝ => 2 * (-q) / (1 - l ^ 2) * |ε - 0|) (𝓝[>] 0) (𝓝 0) := by
        have : ContinuousAt (fun ε : ℝ => 2 * (-q) / (1 - l ^ 2) * |ε - 0|) 0 := by fun_prop
        simpa using this.tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hb
      filter_upwards [Ioo_mem_nhdsGT hl] with ε hε
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [uIoc_of_le hε.1.le] at hu
      have hul : u ≤ l := hu.2.trans hε.2.le
      rw [Real.norm_of_nonneg (sig_nonneg hq hu.1.le (hul.trans_lt hl1))]
      exact sig_le h0 hq hu.1.le hul hl1
    have := (tendsto_const_nhds (x := ∫ u in (0 : ℝ)..l, sig q u)).sub hz
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hl] with ε hε
    have h1 := sig_int h0 hq hl.le hl1
    have h2 := sig_int h0 hq hε.1.le (hε.2.trans hl1)
    exact intervalIntegral.integral_interval_sub_left h1 h2
  have hB : Tendsto (fun R : ℝ => ∫ u in l..R, ff q u) atTop (𝓝 (∫ u in Ioi l, ff q u)) :=
    intervalIntegral_tendsto_integral_Ioi l (ff_int hq hl) tendsto_id
  have h := (((hA.comp tendsto_fst).add (hB.comp tendsto_snd)).sub_const (1 / l)).add
    (tendsto_const_nhds (x := ∫ u in (0 : ℝ)..l, cc q u) (f := (𝓝[>] (0 : ℝ)) ×ˢ (atTop : Filter ℝ)))
  refine h.congr' ?_
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hl) (Ici_mem_atTop l)] with e he
  simp only [Function.comp]
  rw [cutoff_eq hq he.1.1 he.1.2 hl1 he.2]

end CriticalFK.P156
