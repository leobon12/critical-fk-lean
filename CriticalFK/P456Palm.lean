import CriticalFK.P456Cut
import CriticalFK.P456Mecke

/-! # P456. The formula for one excursion (Palm formula) for the pieces up to the minimum -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (IsCauchySide)
open P143 (shift back shift_val)

variable {μ : Measure SP}

/-- The measure of the pieces: `∫ ds` of the paths which end at their minimum, at time `s`. -/
def BB (μ : Measure SP) : Measure E := (pl μ).withDensity fun e => ENNReal.ofReal (Real.exp e.1.2)

lemma meas_dens : Measurable fun e : E => ENNReal.ofReal (Real.exp e.1.2) := by fun_prop

lemma pl_prob (hμ : IsCauchySide μ) : IsProbabilityMeasure (pl μ) := by
  have := hμ.prob
  exact (Measure.isProbabilityMeasure_map_iff meas_pre1.aemeasurable).2 inferInstance

lemma sf_BB (hμ : IsCauchySide μ) : SigmaFinite (BB μ) := by
  have := pl_prob hμ
  exact SigmaFinite.withDensity_ofReal fun e : E => Real.exp e.1.2

lemma leb_pos : ∀ᵐ s ∂leb, 0 < s := by
  refine (measure_eq_zero_iff_ae_notMem.1 (MoT.Pf.S02_B3.leb_singleton 0)).mono fun z hz => pos_iff_ne_zero.2 fun h0 => hz h0

/-- `F` with the weight of the two durations. -/
def Fe (F : E → E → ℝ≥0∞) (e e' : E) : ℝ≥0∞ := ENNReal.ofReal (Real.exp e.1.2) * (ENNReal.ofReal (Real.exp e'.1.2) * F e e')

section
variable {F : E → E → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
include hF

lemma meas_Fe1 : Measurable fun p : E × E => ENNReal.ofReal (Real.exp p.2.1.2) * F p.1 p.2 := (meas_dens.comp measurable_snd).mul hF
lemma meas_Fe : Measurable (Function.uncurry (Fe F)) := (meas_dens.comp measurable_fst).mul (meas_Fe1 hF)

lemma BB_pl (hμ : IsCauchySide μ) : ∫⁻ e, ∫⁻ e', F e e' ∂BB μ ∂BB μ = ∫⁻ e, ∫⁻ e', Fe F e e' ∂pl μ ∂pl μ := by
  have := pl_prob hμ
  have e2 : ∀ e, ∫⁻ e', F e e' ∂BB μ = ∫⁻ e', ENNReal.ofReal (Real.exp e'.1.2) * F e e' ∂pl μ := fun e =>
    lintegral_withDensity_eq_lintegral_mul _ meas_dens (hF.comp measurable_prodMk_left)
  simp only [e2]
  refine (lintegral_withDensity_eq_lintegral_mul _ meas_dens (meas_Fe1 hF).lintegral_prod_right').trans (lintegral_congr fun e => ?_)
  exact (lintegral_const_mul _ ((meas_Fe1 hF).comp measurable_prodMk_left)).symm

lemma Fe_fix (hμ : IsCauchySide μ) {s : ℝ≥0} (hs : 0 < s) :
    ∫⁻ w, F (pre s w) (pre s (back s w)) ∂μ = ENNReal.ofReal (Real.exp (-s)) * ∫⁻ w, Fe F (pre s w) (pre s (back s w)) ∂μ := by
  have hGs : Measurable fun w : SP => Fe F (pre s w) (pre s (back s w)) := (meas_Fe hF).comp
    ((meas_pre' measurable_const measurable_id).prodMk (meas_pre' measurable_const (meas_back' measurable_const measurable_id)))
  rw [← lintegral_const_mul _ hGs]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_fix hμ hs, (back_mp hμ s).quasiMeasurePreserving.ae (ae_fix hμ hs)] with w a1 a2
  obtain ⟨g, hg⟩ := a1.at hs
  obtain ⟨g', hg'⟩ := a2.at hs
  have e3 := (hg.back hg').1
  have e4 : (pre s w).1.2 = g := by rw [hg.pre_eq]
  have e5 : (pre s (back s w)).1.2 = s - g := by rw [hg'.pre_eq, e3]; exact NNReal.coe_sub hg.lt.le
  have key : ENNReal.ofReal (Real.exp (-s)) * (ENNReal.ofReal (Real.exp g) * ENNReal.ofReal (Real.exp (s - g))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
    simp
  rw [Fe, e4, e5, ← mul_assoc (ENNReal.ofReal (Real.exp g)), ← mul_assoc, key, one_mul]

/-- Both parts of the path on `[0,s)`, for all `s`. -/
theorem split2 (hμ : IsCauchySide μ) :
    ∫⁻ s, ∫⁻ w, F (pre s w) (pre s (back s w)) ∂μ ∂leb = ∫⁻ e, ∫⁻ e', F e e' ∂BB μ ∂BB μ := by
  have := hμ.prob
  have hG : Measurable fun p : ℝ≥0 × SP => Fe F (pre p.1 p.2) (pre p.1 (back p.1 p.2)) := (meas_Fe hF).comp (meas_pre1.prodMk meas_pre2)
  rw [BB_pl hF hμ, ← split hμ (meas_Fe hF)]
  refine Eq.trans ?_ (lintegral_prod _ hG.aemeasurable).symm
  rw [lint_ex hG.lintegral_prod_right']
  exact lintegral_congr_ae (leb_pos.mono fun s hs => Fe_fix hF hμ hs)

end

/-- `e^{-T}`. -/
def ew (e : E) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-e.1.2))
lemma meas_ew : Measurable ew := by unfold ew; fun_prop

lemma lint_ew (hμ : IsCauchySide μ) : ∫⁻ e, ew e ∂BB μ = 1 := by
  have := pl_prob hμ
  refine (lintegral_withDensity_eq_lintegral_mul _ meas_dens meas_ew).trans ?_
  have : ∀ e : E, ((fun e : E => ENNReal.ofReal (Real.exp e.1.2)) * ew) e = 1 := fun e => by
    simp only [Pi.mul_apply, ew]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  simp only [this, lintegral_one, measure_univ]

/-- The jump density. -/
def jd (l m : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / Real.pi * (l + m) ^ (-2 : ℝ))
lemma meas_jd : Measurable (Function.uncurry jd) := by unfold jd Function.uncurry; fun_prop

lemma lint_nuC (h : ℝ) (hh : 0 ≤ h) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, (if 0 < -x - h then G (-x - h) else 0) ∂nuC = ∫⁻ l in Ioi 0, jd l h * G l := by
  have hm : Measurable fun x : ℝ => if 0 < -x - h then G (-x - h) else 0 :=
    .ite (measurableSet_lt measurable_const (by fun_prop)) (hG.comp (by fun_prop)) measurable_const
  have hd : Measurable fun x : ℝ => ENNReal.ofReal (P31.levyDensity (1 / Real.pi) 1 false x) := (P31.measurable_levyDensity _ _ _).ennreal_ofReal
  rw [nuC, P31.levyMeasure, lintegral_withDensity_eq_lintegral_mul _ hd hm, ← lintegral_indicator measurableSet_Ioi]
  rw [← lintegral_sub_left_eq_self (μ := (volume : Measure ℝ)) (fun l => (Ioi (0 : ℝ)).indicator (fun l => jd l h * G l) l) (-h)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, indicator, mem_Ioi, show -h - x = -x - h by ring]
  split_ifs with h1
  · congr 2
    unfold P31.levyDensity P31.positiveWeight
    rw [abs_of_neg (by linarith), sub_add_cancel]
    norm_num
  · simp

/-- The sum over the excursions of a piece. -/
def sD (H : E → ℝ × E → E → ℝ≥0∞) (e : E) : ℝ≥0∞ := ∑' n, (en e.2 n).elim 0 fun d => H (bef d e) (exc d e.2) (aft d e)

lemma meas_sD {H : E → ℝ × E → E → ℝ≥0∞} (hH : Measurable fun p : E × (ℝ × E) × E => H p.1 p.2.1 p.2.2) : Measurable (sD H) := by
  unfold sD
  refine .tsum fun n => measurable_elim ((measurable_pi_iff.1 meas_en n).comp measurable_snd) measurable_const ?_
  exact hH.comp ((meas_bef measurable_snd measurable_fst).prodMk ((meas_exc measurable_snd (measurable_snd.comp measurable_fst)).prodMk
    (meas_aft measurable_snd measurable_fst)))

/-- Sums over the jumps below the infimum are integrals over the jumps. -/
lemma sum_D (w : SP) {F : (ℝ≥0 × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, (if z.1 ∈ D w then F z else 0) ∂jm w = ∑' d : D w, F (d, jump w.val d) := by
  have hm : Measurable fun z : ℝ≥0 × ℝ => if z.1 ∈ D w then F z else 0 := .ite (measSet_D measurable_fst measurable_const) hF measurable_const
  rw [jm, MoT.S27F2.lintegral_markMeasure _ _ hm]
  have hs : D w ⊆ {t | jump w.val t ≠ 0} := fun d hd => by
    have h1 := mn_le_left hd.1 le_rfl w
    have h2 := hd.2
    exact (sub_neg.2 (h2.trans_le h1)).ne
  rw [tsum_subtype {t | jump w.val t ≠ 0} fun t => if t ∈ D w then F (t, jump w.val t) else 0, tsum_subtype (D w) fun t => F (t, jump w.val t)]
  refine tsum_congr fun t => ?_
  by_cases ht : t ∈ D w
  · rw [indicator_of_mem (hs ht), indicator_of_mem ht, ite_eq_left ht]
  · rw [indicator_of_notMem ht]
    by_cases h' : t ∈ {t | jump w.val t ≠ 0}
    · rw [indicator_of_mem h', ite_eq_right ht]
    · rw [indicator_of_notMem h']

end CriticalFK.P456
