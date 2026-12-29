import CriticalFK.S12DefsBridges
import CriticalFK.F04PairMarkov
import CriticalFK.F04RawUniqueness
import CriticalFK.F04CauchySemigroup
import CriticalFK.F04StrongMarkov
import CriticalFK.F04LevyTransfer
import CriticalFK.F05CauchyKernel
import CriticalFK.P162CauchyLaw

/-! The raw Cauchy pair: densities, the Markov property at a fixed time, restart. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
namespace CriticalFK.P442
open F04

abbrev X := F04.CadlagPath
abbrev PL : Measure X := S07.rawCauchyLaw

instance : IsProbabilityMeasure PL := P162.rawCauchy_spec.1

/-- Transition density of the pair. -/
def rho (s : ℝ) (x : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (S12.cauchyPairDensity s x)

lemma dens_pos {s : ℝ} (hs : 0 < s) (x : ℝ × ℝ) : 0 < S12.cauchyPairDensity s x :=
  mul_pos (F05.cauchyDensity_pos _ _ (by positivity)) (F05.cauchyDensity_pos _ _ (by positivity))

lemma dens_cont {s : ℝ} (hs : 0 < s) : Continuous (S12.cauchyPairDensity s) :=
  ((F05.continuous_cauchyDensity _ (by positivity)).comp continuous_fst).mul
    ((F05.continuous_cauchyDensity _ (by positivity)).comp continuous_snd)

lemma dens1_le {c : ℝ} (hc : 0 < c) (x : ℝ) : F05.cauchyDensity c x ≤ 1 / c := by
  unfold F05.cauchyDensity
  rw [div_le_div_iff₀ (by positivity) hc]
  nlinarith [Real.pi_gt_three, sq_nonneg x, sq_nonneg c, mul_nonneg Real.pi_pos.le (sq_nonneg x),
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg c)]

lemma dens_le {s : ℝ} (hs : 0 < s) (x : ℝ × ℝ) :
    S12.cauchyPairDensity s x ≤ 1 / (Real.pi * s / 2) * (1 / (Real.pi * s / 2)) :=
  mul_le_mul (dens1_le (by positivity) _) (dens1_le (by positivity) _)
    (F05.cauchyDensity_pos _ _ (by positivity)).le (by positivity)

lemma measurable_rho {s : ℝ} (hs : 0 < s) : Measurable (rho s) :=
  (dens_cont hs).measurable.ennreal_ofReal

lemma measurable_val (s : ℝ≥0) : Measurable (fun w : X => w.val s) :=
  (measurable_pi_apply s).comp measurable_subtype_coe

lemma cauchy_withDensity {b : ℝ≥0} (hb : 0 < b) : cauchyMeasure 0 (cauchyTimeScale b) =
    volume.withDensity (fun x => ENNReal.ofReal (F05.cauchyDensity (Real.pi * b / 2) x)) := by
  rw [cauchyMeasure_of_scale_ne_zero 0 (SmallBall.scale_ne_zero hb)]
  congr 1
  funext x
  change ENNReal.ofReal (cauchyPDFReal 0 (cauchyTimeScale b) x) = _
  have hb' : (0 : ℝ) < b := hb
  rw [cauchy_density]
  congr 1
  unfold F05.cauchyDensity
  have h1 : x ^ 2 + (Real.pi / 2 * b) ^ 2 ≠ 0 := by positivity
  have h2 : (Real.pi * b / 2) ^ 2 + x ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

lemma pair_withDensity {b : ℝ≥0} (hb : 0 < b) :
    (cauchyMeasure 0 (cauchyTimeScale b)).prod (cauchyMeasure 0 (cauchyTimeScale b)) =
      volume.withDensity (rho b) := by
  have hm : Measurable (fun x => ENNReal.ofReal (F05.cauchyDensity (Real.pi * b / 2) x)) :=
    (F05.continuous_cauchyDensity _ (by positivity)).measurable.ennreal_ofReal
  rw [cauchy_withDensity hb, prod_withDensity hm hm]
  congr 1
  funext x
  exact (ENNReal.ofReal_mul (F05.cauchyDensity_pos _ _ (by positivity)).le).symm

/-- Law of an increment. -/
lemma incr_law (s : ℝ≥0) {b : ℝ≥0} (hb : 0 < b) :
    PL.map (fun w => w.val (s + b) - w.val s) = volume.withDensity (rho b) := by
  have h := (raw_pair_increment P162.rawCauchy_spec (le_self_add : s ≤ s + b)).map_eq
  rwa [add_tsub_cancel_left, pair_withDensity hb] at h

def past (s : ℝ≥0) (w : X) : Iic s → ℝ × ℝ := fun r => w.val r

lemma measurable_past (s : ℝ≥0) : Measurable (past s) :=
  Measurable.of_eval fun r => measurable_val r

lemma past_self (s : ℝ≥0) (w : X) : past s w ⟨s, mem_Iic.2 le_rfl⟩ = w.val s := rfl

/-- Markov property at a fixed time, with the transition density. -/
lemma markov (s : ℝ≥0) {b : ℝ≥0} (hb : 0 < b) {H : (Iic s → ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ w, H (past s w, w.val (s + b)) ∂PL =
      ∫⁻ w, (∫⁻ x, rho b (x - w.val s) * H (past s w, x)) ∂PL := by
  have hb' : (0 : ℝ) < b := hb
  have hi : IndepFun (past s) (fun w : X => w.val (s + b) - w.val s) PL :=
    (Markov.raw_past_future P162.rawCauchy_spec s).comp measurable_id (measurable_pi_apply b)
  have hm2 : Measurable (fun w : X => w.val (s + b) - w.val s) :=
    (measurable_val _).sub (measurable_val _)
  have hl := (indepFun_iff_map_prod_eq_prod_map_map (measurable_past s).aemeasurable
    hm2.aemeasurable).1 hi
  let e : Iic s := ⟨s, mem_Iic.2 le_rfl⟩
  have hG : Measurable (fun p : (Iic s → ℝ × ℝ) × (ℝ × ℝ) => H (p.1, p.1 e + p.2)) :=
    hH.comp (measurable_fst.prodMk (((measurable_pi_apply e).comp measurable_fst).add measurable_snd))
  have h1 : ∫⁻ w, H (past s w, w.val (s + b)) ∂PL =
      ∫⁻ p, H (p.1, p.1 e + p.2) ∂(PL.map fun w => (past s w, w.val (s + b) - w.val s)) := by
    rw [lintegral_map hG ((measurable_past s).prodMk hm2)]
    refine lintegral_congr fun w => ?_
    change _ = H (past s w, w.val s + (w.val (s + b) - w.val s))
    rw [add_sub_cancel]
  have : IsProbabilityMeasure (PL.map (past s)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_past s).aemeasurable).2 inferInstance
  rw [h1, hl, incr_law s hb]
  have hd : SFinite (volume.withDensity (rho b) : Measure (ℝ × ℝ)) := inferInstance
  rw [lintegral_prod _ hG.aemeasurable, lintegral_map hG.lintegral_prod_right' (measurable_past s)]
  refine lintegral_congr fun w => ?_
  have hy : Measurable (fun y : ℝ × ℝ => H (past s w, w.val s + y)) :=
    hG.comp measurable_prodMk_left
  change ∫⁻ y, H (past s w, w.val s + y) ∂_ = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_rho hb') hy]
  rw [← lintegral_add_left_eq_self
    (fun x => rho b (x - w.val s) * H (past s w, x)) (w.val s)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, add_sub_cancel_left]

/-- Law at one time. -/
lemma marginal {b : ℝ≥0} (hb : 0 < b) {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (w.val b) ∂PL = ∫⁻ x, rho b x * F x := by
  have hb' : (0 : ℝ) < b := hb
  have h := (raw_pair_marginal P162.rawCauchy_spec b).map_eq
  rw [pair_withDensity hb] at h
  rw [← lintegral_map hF (measurable_val b), h,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_rho hb') hF]
  rfl

/-- Chapman–Kolmogorov, at every end point. -/
lemma chapman (a : ℝ≥0) {b : ℝ≥0} (hb : 0 < b) (z : ℝ × ℝ) :
    ∫⁻ w, rho b (z - w.val a) ∂PL = rho (a + b) z := by
  have hb' : (0 : ℝ) < b := hb
  have hab : (0 : ℝ) < a + b := by positivity
  let g : ℝ × ℝ → ℝ := fun z => ∫ w, S12.cauchyPairDensity b (z - w.val a) ∂PL
  have hmz : ∀ z : ℝ × ℝ, Measurable (fun w : X => S12.cauchyPairDensity b (z - w.val a)) :=
    fun z => (dens_cont hb').measurable.comp (measurable_const.sub (measurable_val a))
  have hbd : ∀ (z : ℝ × ℝ) (w : X), ‖S12.cauchyPairDensity b (z - w.val a)‖ ≤
      1 / (Real.pi * b / 2) * (1 / (Real.pi * b / 2)) := fun z w => by
    rw [Real.norm_of_nonneg (dens_pos hb' _).le]; exact dens_le hb' _
  have hg : Continuous g := continuous_of_dominated (fun z => (hmz z).aestronglyMeasurable)
    (fun z => ae_of_all _ (hbd z)) (integrable_const _)
    (ae_of_all _ fun w => (dens_cont hb').comp (continuous_id.sub continuous_const))
  have hge : ∀ z, ∫⁻ w, rho b (z - w.val a) ∂PL = ENNReal.ofReal (g z) := fun z =>
    (ofReal_integral_eq_lintegral_ofReal
      ((integrable_const _).mono' (hmz z).aestronglyMeasurable (ae_of_all _ (hbd z)))
      (ae_of_all _ fun w => (dens_pos hb' _).le)).symm
  have hae : (fun z => ENNReal.ofReal (g z)) =ᵐ[volume] rho (a + b) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hg.measurable.ennreal_ofReal
      (measurable_rho hab) fun S hS _ => ?_
    have hI : Measurable (S.indicator (1 : ℝ × ℝ → ℝ≥0∞)) := measurable_one.indicator hS
    have h1 := markov a hb (H := fun p => S.indicator 1 p.2) (hI.comp measurable_snd)
    have h2 := marginal (b := a + b) (by positivity) hI
    rw [h2, NNReal.coe_add, lintegral_lintegral_swap] at h1
    · rw [← lintegral_indicator hS, ← lintegral_indicator hS]
      refine Eq.trans (lintegral_congr fun x => ?_) (h1.symm.trans (lintegral_congr fun x => ?_))
      · by_cases hx : x ∈ S
        · simp only [indicator_of_mem hx, Pi.one_apply, mul_one]; exact (hge x).symm
        · simp [indicator_of_notMem hx]
      · by_cases hx : x ∈ S <;> simp [hx]
    · exact (((measurable_rho hb').comp (measurable_snd.sub
        ((measurable_val a).comp measurable_fst))).mul (hI.comp measurable_snd)).aemeasurable
  have hpos : ∀ z, 0 ≤ g z := fun z => integral_nonneg fun w => (dens_pos hb' _).le
  have h3 : g =ᵐ[volume] S12.cauchyPairDensity (a + b) := by
    filter_upwards [hae] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (hpos x) (dens_pos hab x).le).1 hx
  rw [hge, (Continuous.ae_eq_iff_eq volume hg (dens_cont hab)).1 h3]
  rfl

end CriticalFK.P442
