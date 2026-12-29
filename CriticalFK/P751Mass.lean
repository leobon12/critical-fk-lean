import CriticalFK.P751Analysis
import CriticalFK.P751Side
import CriticalFK.P469CornerScale
import Mathlib.MeasureTheory.Integral.Indicator

/-! Continuity in the start of the surviving mass at a fixed time. With `h = (x+y)⁻²`
written as a Laplace transform the mass is a product of two one-coordinate transforms;
the arithmetic-geometric inequality reduces it to equal coordinates, where scaling is exact. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P751
open F04 P143 S07

/-- The one-coordinate integrand. -/
def kern (t : ℝ≥0) (x : ℝ) (r : ℝ) (a : SP) : ℝ≥0∞ :=
  if Side t x a.val then ENNReal.ofReal (Real.exp (-(r * (x + a.val t)))) else 0

theorem measurable_kern (t : ℝ≥0) (x : ℝ) :
    Measurable fun p : ℝ × SP => kern t x p.1 p.2 := by
  refine Measurable.ite (measurable_snd (measurableSet_side t x)) ?_ measurable_const
  have : Measurable fun p : ℝ × SP => p.2.val t := (measurable_eval t).comp measurable_snd
  exact ((measurable_fst.mul (measurable_const.add this)).neg.exp).ennreal_ofReal

theorem kern_le_one (t : ℝ≥0) (x : ℝ) {r : ℝ} (hr : 0 < r) (a : SP) : kern t x r a ≤ 1 := by
  unfold kern
  split_ifs with h
  · rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
    exact neg_nonpos.2 (mul_pos hr h.1).le
  · exact zero_le

/-- The transform of one coordinate. -/
def trans (μ : Measure SP) (t : ℝ≥0) (x r : ℝ) : ℝ≥0∞ := ∫⁻ a, kern t x r a ∂μ

theorem measurable_trans (μ : Measure SP) [SFinite μ] (t : ℝ≥0) (x : ℝ) :
    Measurable (trans μ t x) := (measurable_kern t x).lintegral_prod_right'

theorem trans_tendsto {μ : Measure SP} (hμ : IsC μ) (t : ℝ≥0) {x : ℝ} (hx : 0 < x)
    {xn : ℕ → ℝ} (hlim : Tendsto xn atTop (𝓝 x)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => trans μ t (xn n) r) atTop (𝓝 (trans μ t x r)) := by
  letI := hμ.prob
  have hm (y : ℝ) : Measurable (kern t y r) :=
    (measurable_kern t y).comp (measurable_const.prodMk measurable_id)
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => hm _)
    (fun n => .of_forall (kern_le_one t _ hr)) (by simp) ?_
  filter_upwards [ae_separated hμ hx t] with a ha
  obtain ⟨e, he, h⟩ := ha
  have hiff : ∀ᶠ n in atTop, (Side t (xn n) a.val ↔ Side t x a.val) := by
    filter_upwards [Metric.tendsto_nhds.1 hlim _ (half_pos he)] with n hn
    rw [Real.dist_eq] at hn
    exact side_close he h hn.le
  by_cases hs : Side t x a.val
  · have h1 : Tendsto (fun n => ENNReal.ofReal (Real.exp (-(r * (xn n + a.val t))))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (-(r * (x + a.val t)))))) :=
      ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp
        ((hlim.add_const _).const_mul r).neg)
    simp only [kern, if_pos hs]
    refine h1.congr' ?_
    filter_upwards [hiff] with n hn
    rw [if_pos (hn.2 hs)]
  · simp only [kern, if_neg hs]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hiff] with n hn
    rw [if_neg (fun hh => hs (hn.1 hh))]

/-- The mass without its prefactor. -/
def pairing (μ : Measure SP) (t : ℝ≥0) (x y : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * (trans μ t x r * trans μ t y r)

theorem density_kern {t : ℝ≥0} (z : ℝ × ℝ) (w : CadlagPath) :
    P165.density t (z, w) = ENNReal.ofReal ((z.1 + z.2) ^ 2) *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
        (kern t z.1 r (Jumps.leftPath w) * kern t z.2 r (Jumps.rightPath w)) := by
  by_cases hs : P165.Survives t (z, w)
  · obtain ⟨h1, h2⟩ := (survives_side t z w).1 hs
    have hq : translatedPath z w t ∈ positiveQuadrant := hs.1
    have hpos : 0 < (z.1 + (w.val t).1) + (z.2 + (w.val t).2) := add_pos hq.1 hq.2
    have he : P165.density t (z, w) = ENNReal.ofReal ((z.1 + z.2) ^ 2 *
        (1 / ((z.1 + (w.val t).1) + (z.2 + (w.val t).2)) ^ 2)) := by
      simp only [P165.density, if_pos hs, cornerH, if_pos hq]
      rfl
    rw [he, ENNReal.ofReal_mul (sq_nonneg _), laplace_sq hpos]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : (0 : ℝ) ≤ r := le_of_lt hr
    simp only [kern, if_pos h1, if_pos h2]
    rw [ENNReal.ofReal_mul hr', ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    change -(r * ((z.1 + (w.val t).1) + (z.2 + (w.val t).2))) =
      -(r * (z.1 + (w.val t).1)) + -(r * (z.2 + (w.val t).2))
    ring
  · have h0 : P165.density t (z, w) = 0 := by simp only [P165.density, if_neg hs]
    have hk (r : ℝ) : kern t z.1 r (Jumps.leftPath w) * kern t z.2 r (Jumps.rightPath w) = 0 := by
      rw [survives_side, not_and_or] at hs
      rcases hs with h | h <;> simp only [kern, if_neg h, zero_mul, mul_zero]
    simp only [h0, hk, mul_zero, lintegral_zero]

theorem lintegral_density {P : Measure CadlagPath} {μ : Measure SP} [SFinite μ]
    (hpair : MeasurePreserving (fun w => (Jumps.leftPath w, Jumps.rightPath w)) P (μ.prod μ))
    (t : ℝ≥0) (z : ℝ × ℝ) : ∫⁻ w, P165.density t (z, w) ∂P =
      ENNReal.ofReal ((z.1 + z.2) ^ 2) * pairing μ t z.1 z.2 := by
  have hf : Measurable fun p : (SP × SP) × ℝ => ENNReal.ofReal p.2 *
      (kern t z.1 p.2 p.1.1 * kern t z.2 p.2 p.1.2) :=
    measurable_snd.ennreal_ofReal.mul
      (((measurable_kern t z.1).comp (measurable_snd.prodMk measurable_fst.fst)).mul
        ((measurable_kern t z.2).comp (measurable_snd.prodMk measurable_fst.snd)))
  have hg : Measurable fun p : SP × SP => ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
      (kern t z.1 r p.1 * kern t z.2 r p.2) := hf.lintegral_prod_right'
  have hg' : Measurable fun w : CadlagPath => ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
      (kern t z.1 r (Jumps.leftPath w) * kern t z.2 r (Jumps.rightPath w)) :=
    hg.comp hpair.measurable
  simp only [density_kern]
  rw [lintegral_const_mul _ hg']
  congr 1
  refine (hpair.lintegral_comp hg).trans ((lintegral_lintegral_swap
    (f := fun (p : SP × SP) (r : ℝ) => ENNReal.ofReal r *
      (kern t z.1 r p.1 * kern t z.2 r p.2)) hf.aemeasurable).trans ?_)
  refine lintegral_congr fun r => ?_
  have hm (y : ℝ) : Measurable (kern t y r) :=
    (measurable_kern t y).comp (measurable_const.prodMk measurable_id)
  have hm' : Measurable fun p : SP × SP => kern t z.1 r p.1 * kern t z.2 r p.2 :=
    ((hm z.1).comp measurable_fst).mul ((hm z.2).comp measurable_snd)
  exact (lintegral_const_mul _ hm').trans (congrArg (ENNReal.ofReal r * ·)
    (lintegral_prod_mul (hm z.1).aemeasurable (hm z.2).aemeasurable))

/-- The mass is the survival probability. -/
theorem mass_eq (t : ℝ≥0) {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    cornerLaw z {v | (t : ℝ≥0∞) < v.1} = ∫⁻ w, P165.density t (z, w) ∂rawCauchyLaw := by
  rw [corner_survival_mass (P149.L5_1_of.2 z hz).1 t]
  exact lintegral_congr_ae (P165.density_ae P149.L5_1_of.1 hz t)

theorem diagonal_mass (t a : ℝ≥0) (ha : 0 < a) :
    cornerLaw ((a : ℝ), (a : ℝ)) {v | (t : ℝ≥0∞) < v.1} =
      cornerLaw (1, 1) {v | ((a⁻¹ * t : ℝ≥0) : ℝ≥0∞) < v.1} := by
  have h := P469.cornerLaw_scale (z := (1, 1)) ⟨one_pos, one_pos⟩ a ha
  have he : (a : ℝ) • ((1 : ℝ), (1 : ℝ)) = ((a : ℝ), (a : ℝ)) := by simp
  rw [he] at h
  rw [← h, Measure.map_apply (P469.measurable_scaleCorner a ha)
    (measurableSet_lt measurable_const measurable_fst)]
  congr 1
  ext v
  have := (P469.scaleCorner_rescaled a ha v).lt_life ha (a⁻¹ * t)
  rwa [mul_inv_cancel_left₀ ha.ne'] at this

/-- A time which is not an atom of the lifetime, after rescaling to the start `(1,1)`. -/
def GoodTime (x : ℝ) (t : ℝ≥0) : Prop :=
  cornerLaw (1, 1) {v | v.1 = ((x.toNNReal⁻¹ * t : ℝ≥0) : ℝ≥0∞)} = 0

theorem diagonal_tendsto {x : ℝ} (hx : 0 < x) {t : ℝ≥0} (ht : GoodTime x t)
    {xn : ℕ → ℝ} (hxn : ∀ n, 0 < xn n) (hlim : Tendsto xn atTop (𝓝 x)) :
    Tendsto (fun n => cornerLaw (xn n, xn n) {v | (t : ℝ≥0∞) < v.1}) atTop
      (𝓝 (cornerLaw (x, x) {v | (t : ℝ≥0∞) < v.1})) := by
  have h11 := (P149.L5_1_of.2 (1, 1) ⟨one_pos, one_pos⟩).1.1
  have he {y : ℝ} (hy : 0 < y) : cornerLaw (y, y) {v | (t : ℝ≥0∞) < v.1} =
      cornerLaw (1, 1) {v | ((y.toNNReal⁻¹ * t : ℝ≥0) : ℝ≥0∞) < v.1} := by
    have := diagonal_mass t y.toNNReal (Real.toNNReal_pos.2 hy)
    rwa [Real.coe_toNNReal y hy.le] at this
  rw [he hx]
  simp only [fun n => he (hxn n)]
  have hs : Tendsto (fun n => (((xn n).toNNReal⁻¹ * t : ℝ≥0) : ℝ≥0∞)) atTop
      (𝓝 ((x.toNNReal⁻¹ * t : ℝ≥0) : ℝ≥0∞)) :=
    ENNReal.tendsto_coe.2 ((((continuous_real_toNNReal.tendsto x).comp hlim).inv₀
      (Real.toNNReal_pos.2 hx).ne').mul_const t)
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (measurableSet_lt measurable_const measurable_fst)
    (fun n => measurableSet_lt measurable_const measurable_fst) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ht] with v hv
  rcases lt_or_gt_of_ne (show v.1 ≠ _ from hv) with h | h
  · filter_upwards [hs.eventually_const_lt h] with n hn
    exact iff_of_false (not_lt.2 hn.le) (not_lt.2 h.le)
  · filter_upwards [hs.eventually_lt_const h] with n hn
    exact iff_of_true hn h

/-- The mass converges at good times. -/
theorem mass_tendsto {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) {t : ℝ≥0}
    (h1 : GoodTime z.1 t) (h2 : GoodTime z.2 t) {zn : ℕ → ℝ × ℝ}
    (hzn : ∀ n, zn n ∈ positiveQuadrant) (hlim : Tendsto zn atTop (𝓝 z)) :
    Tendsto (fun n => ∫⁻ w, P165.density t (zn n, w) ∂rawCauchyLaw) atTop
      (𝓝 (∫⁻ w, P165.density t (z, w) ∂rawCauchyLaw)) := by
  obtain ⟨μ, hμ, hpair⟩ := raw_pair P149.L5_1_of.1
  letI := hμ.prob
  have hl1 : Tendsto (fun n => (zn n).1) atTop (𝓝 z.1) := (continuous_fst.tendsto z).comp hlim
  have hl2 : Tendsto (fun n => (zn n).2) atTop (𝓝 z.2) := (continuous_snd.tendsto z).comp hlim
  have hdiag {x : ℝ} (hx : 0 < x) : pairing μ t x x = ENNReal.ofReal (1 / (x + x) ^ 2) *
      cornerLaw (x, x) {v | (t : ℝ≥0∞) < v.1} := by
    rw [mass_eq t (z := (x, x)) ⟨hx, hx⟩, lintegral_density hpair, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (by positivity),
      ENNReal.ofReal_one, one_mul]
  have hdt {x : ℝ} (hx : 0 < x) (ht : GoodTime x t) {xn : ℕ → ℝ} (hxn : ∀ n, 0 < xn n)
      (hl : Tendsto xn atTop (𝓝 x)) :
      Tendsto (fun n => pairing μ t (xn n) (xn n)) atTop (𝓝 (pairing μ t x x)) := by
    rw [hdiag hx]
    simp only [fun n => hdiag (hxn n)]
    refine ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (tendsto_const_nhds.div
      ((hl.add hl).pow 2) (by positivity))) (.inr ?_) (diagonal_tendsto hx ht hxn hl)
      (.inr ENNReal.ofReal_ne_top)
    have := (P149.L5_1_of.2 (x, x) ⟨hx, hx⟩).1.1
    exact measure_ne_top _ _
  have hfin {x : ℝ} (hx : 0 < x) : pairing μ t x x ≠ ⊤ := by
    rw [hdiag hx]
    have := (P149.L5_1_of.2 (x, x) ⟨hx, hx⟩).1.1
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hmt (x y : ℝ) : Measurable fun r => ENNReal.ofReal r * (trans μ t x r * trans μ t y r) :=
    measurable_id.ennreal_ofReal.mul ((measurable_trans μ t x).mul (measurable_trans μ t y))
  have hsum (x y : ℝ) : ∫⁻ r in Ioi (0 : ℝ), (ENNReal.ofReal r * (trans μ t x r * trans μ t x r) +
      ENNReal.ofReal r * (trans μ t y r * trans μ t y r)) / 2 =
      (pairing μ t x x + pairing μ t y y) / 2 := by
    have hadd : Measurable fun r => ENNReal.ofReal r * (trans μ t x r * trans μ t x r) +
        ENNReal.ofReal r * (trans μ t y r * trans μ t y r) := (hmt x x).add (hmt y y)
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ hadd, lintegral_add_left (hmt x x)]
    rfl
  have hte {x : ℝ} (hx : 0 < x) {xn : ℕ → ℝ} (hl : Tendsto xn atTop (𝓝 x)) :
      ∀ r ∈ Ioi (0 : ℝ), Tendsto (fun n => trans μ t (xn n) r) atTop (𝓝 (trans μ t x r)) :=
    fun r hr => trans_tendsto hμ t hx hl hr
  have hne (x : ℝ) {r : ℝ} (hr : 0 < r) : trans μ t x r ≠ ⊤ := by
    refine ((lintegral_mono (kern_le_one t x hr)).trans_lt ?_).ne
    simp
  have hprod {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {xn yn : ℕ → ℝ}
      (hl : Tendsto xn atTop (𝓝 x)) (hl' : Tendsto yn atTop (𝓝 y)) {r : ℝ} (hr : 0 < r) :
      Tendsto (fun n => ENNReal.ofReal r * (trans μ t (xn n) r * trans μ t (yn n) r)) atTop
        (𝓝 (ENNReal.ofReal r * (trans μ t x r * trans μ t y r))) :=
    ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul (hte hx hl r hr) (.inr (hne y hr))
      (hte hy hl' r hr) (.inr (hne x hr))) (.inr ENNReal.ofReal_ne_top)
  have key : Tendsto (fun n => pairing μ t (zn n).1 (zn n).2) atTop
      (𝓝 (pairing μ t z.1 z.2)) := by
    refine tendsto_lintegral_of_le
      (v := fun n r => (ENNReal.ofReal r * (trans μ t (zn n).1 r * trans μ t (zn n).1 r) +
        ENNReal.ofReal r * (trans μ t (zn n).2 r * trans μ t (zn n).2 r)) / 2)
      (v₀ := fun r => (ENNReal.ofReal r * (trans μ t z.1 r * trans μ t z.1 r) +
        ENNReal.ofReal r * (trans μ t z.2 r * trans μ t z.2 r)) / 2)
      (fun n => (hmt _ _).aemeasurable) (hmt _ _).aemeasurable
      (fun n => (((hmt _ _).add (hmt _ _)).div_const 2).aemeasurable)
      (((hmt _ _).add (hmt _ _)).div_const 2).aemeasurable ?_ ?_ ?_ ?_ ?_
    · rw [hsum]
      exact ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨hfin hz.1, hfin hz.2⟩) two_ne_zero
    · intro n r
      rw [← mul_add, mul_div_assoc]
      gcongr
      exact mul_le_half_sq _ _
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
      exact hprod hz.1 hz.2 hl1 hl2 hr
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
      exact ENNReal.Tendsto.div_const
        ((hprod hz.1 hz.1 hl1 hl1 hr).add (hprod hz.2 hz.2 hl2 hl2 hr)) (.inr two_ne_zero)
    · simp only [hsum]
      exact ENNReal.Tendsto.div_const ((hdt hz.1 h1 (fun n => (hzn n).1) hl1).add
        (hdt hz.2 h2 (fun n => (hzn n).2) hl2)) (.inr two_ne_zero)
  simp only [lintegral_density hpair]
  refine ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal ((hl1.add hl2).pow 2)) (.inr ?_) key
    (.inr ENNReal.ofReal_ne_top)
  intro htop
  have h := lintegral_density hpair t z
  rw [htop, ENNReal.mul_top (by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos (add_pos hz.1 hz.2) 2), ← mass_eq t hz] at h
  have := (P149.L5_1_of.2 z hz).1.1
  exact measure_ne_top _ _ h

/-- The positive parts of the density differences vanish in mean. -/
theorem density_tsub_tendsto {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) {t : ℝ≥0}
    (h1 : GoodTime z.1 t) (h2 : GoodTime z.2 t) {zn : ℕ → ℝ × ℝ}
    (hzn : ∀ n, zn n ∈ positiveQuadrant) (hlim : Tendsto zn atTop (𝓝 z)) :
    Tendsto (fun n => ∫⁻ w, (P165.density t (zn n, w) - P165.density t (z, w)) ∂rawCauchyLaw)
      atTop (𝓝 0) := by
  have hm (y : ℝ × ℝ) : Measurable fun w => P165.density t (y, w) :=
    (P165.measurable_density t).comp (measurable_const.prodMk measurable_id)
  refine tendsto_lintegral_tsub (fun n => (hm _).aemeasurable) (hm z).aemeasurable ?_
    (ae_density_tendsto P149.L5_1_of.1 hz hlim t) (mass_tendsto hz h1 h2 hzn hlim)
  rw [← mass_eq t hz]
  have := (P149.L5_1_of.2 z hz).1.1
  exact measure_ne_top _ _

end CriticalFK.P751
