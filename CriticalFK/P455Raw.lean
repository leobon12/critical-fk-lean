import CriticalFK.P455Basic
import CriticalFK.P149CornerLaw
import CriticalFK.P165Corner

/-! # P455, part 3. The corner law in trunk time, prefix by prefix -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P455

/-! ## The clock -/

def cc : ℝ≥0 := ⟨2 / Real.pi, by positivity⟩
lemma cc_pos : 0 < cc := by
  rw [← NNReal.coe_pos]; change (0 : ℝ) < 2 / Real.pi; positivity

/-- Time of the paper as a function of the trunk time. -/
def rt (u : ℝ≥0) : ℝ≥0 := cc * u

lemma rt_coe (u : ℝ≥0) : (rt u : ℝ) = 2 / Real.pi * u := rfl

lemma scale_rt (u : ℝ≥0) : F04.cauchyTimeScale (rt u) = u := by
  apply NNReal.coe_injective
  change Real.pi / 2 * (2 / Real.pi * (u : ℝ)) = u
  field_simp

lemma rt_min (s u : ℝ≥0) : rt (min s u) = min (rt s) (rt u) := by
  unfold rt; exact mul_min_of_nonneg _ _ zero_le

lemma rt_mono {s u : ℝ≥0} (h : s ≤ u) : rt s ≤ rt u := by unfold rt; gcongr

lemma rt_surj (r : ℝ≥0) : ∃ s, rt s = r := by
  refine ⟨F04.cauchyTimeScale r, NNReal.coe_injective ?_⟩
  change 2 / Real.pi * (Real.pi / 2 * (r : ℝ)) = r
  field_simp

lemma rt_le_iff {s u : ℝ≥0} : rt s ≤ rt u ↔ s ≤ u := by
  unfold rt; exact mul_le_mul_iff_right₀ cc_pos

/-- Change of clock. -/
def tm (x : SP) : SP := ⟨fun u => x.val (rt u), P143.cadlag_time_scale x.property cc_pos⟩

lemma measurable_tm : Measurable tm :=
  Measurable.subtype_mk (Measurable.of_eval fun s => measurable_ev (rt s))

/-- The two sides of a pair of paths, in trunk time. -/
def sl (w : F04.CadlagPath) : SP :=
  tm ⟨fun s => (w.val s).1, w.property.continuous_comp continuous_fst⟩
def sr (w : F04.CadlagPath) : SP :=
  tm ⟨fun s => (w.val s).2, w.property.continuous_comp continuous_snd⟩

@[simp] lemma sl_val (w : F04.CadlagPath) (u : ℝ≥0) : (sl w).val u = (w.val (rt u)).1 := rfl
@[simp] lemma sr_val (w : F04.CadlagPath) (u : ℝ≥0) : (sr w).val u = (w.val (rt u)).2 := rfl

lemma measurable_at (s : ℝ≥0) : Measurable fun w : F04.CadlagPath => w.val s :=
  (measurable_pi_apply s).comp measurable_subtype_coe

lemma measurable_sl : Measurable sl :=
  Measurable.subtype_mk (Measurable.of_eval fun s => (measurable_at (rt s)).fst)
lemma measurable_sr : Measurable sr :=
  Measurable.subtype_mk (Measurable.of_eval fun s => (measurable_at (rt s)).snd)

lemma sl_stop (u : ℝ≥0) (w : F04.CadlagPath) : sl (P143.stop (rt u) w) = stop u (sl w) := by
  apply Subtype.ext; funext s
  change (w.val (min (rt s) (rt u))).1 = (w.val (rt (min s u))).1
  rw [rt_min]
lemma sr_stop (u : ℝ≥0) (w : F04.CadlagPath) : sr (P143.stop (rt u) w) = stop u (sr w) := by
  apply Subtype.ext; funext s
  change (w.val (min (rt s) (rt u))).2 = (w.val (rt (min s u))).2
  rw [rt_min]
lemma sl_trans (z : ℝ × ℝ) (w : F04.CadlagPath) : sl (P143.trans z w) = tr z.1 (sl w) := rfl
lemma sr_trans (z : ℝ × ℝ) (w : F04.CadlagPath) : sr (P143.trans z w) = tr z.2 (sr w) := rfl

/-- The common trunk length. -/
def len (v : S07.CornerPath) : ℝ := Real.pi / 2 * v.1.toReal

lemma measurable_len : Measurable len := (ENNReal.measurable_toReal.comp measurable_fst).const_mul _

lemma lt_len_iff {v : S07.CornerPath} (hv : v.1 < ⊤) (u : ℝ≥0) :
    (rt u : ℝ≥0∞) < v.1 ↔ (u : ℝ) < len v := by
  obtain ⟨x, y⟩ := v
  lift x to ℝ≥0 using hv.ne with τ
  unfold len
  rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, rt_coe, ENNReal.coe_toReal]
  have hp := Real.pi_pos
  constructor <;> intro h
  · have := mul_lt_mul_of_pos_left h (show 0 < Real.pi / 2 by positivity)
    calc (u : ℝ) = Real.pi / 2 * (2 / Real.pi * u) := by field_simp
      _ < _ := this
  · have := mul_lt_mul_of_pos_left h (show 0 < 2 / Real.pi by positivity)
    calc 2 / Real.pi * (u : ℝ) < 2 / Real.pi * (Real.pi / 2 * τ) := this
      _ = τ := by field_simp

/-! ## The raw pair in trunk time -/

lemma tm_preserving {μ μ' : Measure SP} (hμ : S42.IsCauchySide μ) (h' : P143.IsC μ') :
    MeasurePreserving tm μ' μ := by
  have := hμ.prob
  have := h'.prob
  refine ⟨measurable_tm, P143.measure_ext_val ?_⟩
  rw [Measure.map_map measurable_subtype_coe measurable_tm]
  refine (MoT.Pf.S27_F1.identDistrib_of_isLevy (P143.levy_time_scale h' cc_pos) hμ.levy fun t => ?_).map_eq
  refine ⟨(measurable_ev _).aemeasurable, (measurable_ev _).aemeasurable, ?_⟩
  rw [(hμ.law t).map_eq]
  have := (h'.law (rt t)).map_eq
  rw [scale_rt] at this
  exact this

lemma raw_sides {μ : Measure SP} (hμ : S42.IsCauchySide μ) :
    MeasurePreserving (fun w => (sl w, sr w)) S07.rawCauchyLaw (μ.prod μ) := by
  have := hμ.prob
  obtain ⟨μ', h', hp⟩ := P143.raw_pair P149.L5_1_of.1
  have := h'.prob
  exact ((tm_preserving hμ h').prod (tm_preserving hμ h')).comp hp

/-! ## The exit -/

lemma lt_exit_iff (x : F04.CadlagPath) (q : ℝ≥0) :
    (q : ℝ≥0∞) < F04.quadrantExit x.val ↔ ∀ s ≤ q, x.val s ∈ F04.positiveQuadrant := by
  constructor
  · exact fun h s hs => F04.mem_quadrant_before_exit ((ENNReal.coe_le_coe.2 hs).trans_lt h)
  · intro h
    have h0 := h q le_rfl
    have hc := (x.property.isRightContinuous q).tendsto
    have ho : IsOpen F04.positiveQuadrant :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
    have e1 : ∀ᶠ s in 𝓝[>] q, x.val s ∈ F04.positiveQuadrant := hc (ho.mem_nhds h0)
    obtain ⟨r, hr, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one q)).1 e1
    refine (ENNReal.coe_lt_coe.2 hr).trans_le (le_iInf fun s => ?_)
    refine ENNReal.coe_le_coe.2 (not_lt.1 fun hs => s.2 ?_)
    rcases le_or_gt s.val q with h' | h'
    · exact h _ h'
    · exact hsub ⟨h', hs⟩

lemma lt_exit_pos (z : ℝ × ℝ) (w : F04.CadlagPath) (u : ℝ≥0) :
    (rt u : ℝ≥0∞) < F04.quadrantExit (F04.translatedPath z w) ↔ Pos u (z.1, sl w) ∧ Pos u (z.2, sr w) := by
  refine (lt_exit_iff (P143.trans z w) (rt u)).trans ⟨fun h => ⟨fun s hs => (h _ (rt_mono hs)).1,
    fun s hs => (h _ (rt_mono hs)).2⟩, fun h r hr => ?_⟩
  obtain ⟨s, rfl⟩ := rt_surj r
  exact ⟨h.1 s (rt_le_iff.1 hr), h.2 s (rt_le_iff.1 hr)⟩

/-- Density of the corner transform in trunk time. -/
def dens (u : ℝ≥0) (z : ℝ × ℝ) (q : SP × SP) : ℝ≥0∞ :=
  if Srv u (z.1, q.1) ∧ Srv u (z.2, q.2) then
    ENNReal.ofReal ((z.1 + z.2) ^ 2) *
      ENNReal.ofReal (((z.1 + q.1.val u) + (z.2 + q.2.val u)) ^ (-2 : ℝ)) else 0

lemma measurable_dens (u : ℝ≥0) (z : ℝ × ℝ) : Measurable (dens u z) := by
  refine Measurable.ite (((measurable_const.prodMk measurable_fst) (measurableSet_Srv u)).inter
    ((measurable_const.prodMk measurable_snd) (measurableSet_Srv u))) ?_ measurable_const
  refine measurable_const.mul (ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ _))
  exact (measurable_const.add ((measurable_ev u).comp measurable_fst)).add
    (measurable_const.add ((measurable_ev u).comp measurable_snd))

lemma density_eq {μ : Measure SP} (hμ : S42.IsCauchySide μ) (u : ℝ≥0) :
    ∀ᵐ z : ℝ × ℝ, ∀ᵐ w ∂S07.rawCauchyLaw,
      F04.survivingDensity z (rt u) w = dens u z (sl w, sr w) := by
  have := hμ.prob
  have := P149.L5_1_of.1.1
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pos_iff (ν := S07.rawCauchyLaw) u
      (c := fun _ => 0) measurable_const measurable_sl),
    Measure.quasiMeasurePreserving_snd.ae (ae_pos_iff (ν := S07.rawCauchyLaw) u
      (c := fun _ => 0) measurable_const measurable_sr)] with z h1 h2
  filter_upwards [h1, h2] with w h1 h2
  simp only [add_zero] at h1 h2
  unfold F04.survivingDensity dens
  have he := (lt_exit_pos z w u).trans (and_congr h1 h2)
  by_cases h : Srv u (z.1, sl w) ∧ Srv u (z.2, sr w)
  rotate_left
  · rw [if_neg (mt he.1 h), if_neg h]
  · rw [if_pos (he.2 h), if_pos h]
    have p1 := h.1.pos u le_rfl
    have p2 := h.2.pos u le_rfl
    have hm : F04.translatedPath z w (rt u) ∈ F04.positiveQuadrant := ⟨p1, p2⟩
    rw [F04.cornerH, if_pos hm, ENNReal.ofReal_mul (by positivity)]
    congr 2
    change 1 / ((z.1 + (w.val (rt u)).1) + (z.2 + (w.val (rt u)).2)) ^ 2 = _
    have p3 : 0 < (z.1 + (sl w).val u) + (z.2 + (sr w).val u) := add_pos p1 p2
    rw [Real.rpow_neg p3.le, one_div]
    norm_cast

/-- **The prefix laws of the corner law in trunk time.** -/
theorem prefix_law {μ : Measure SP} (hμ : S42.IsCauchySide μ) (u : ℝ≥0) :
    ∀ᵐ z : ℝ × ℝ, z ∈ S41.quadrant → ∀ Φ : SP × SP → ℝ≥0∞, Measurable Φ →
      ∫⁻ v in {v | (u : ℝ) < len v}, Φ (stop u (sl v.2), stop u (sr v.2)) ∂S07.cornerLaw z =
        ∫⁻ q, dens u z q * Φ (stop u (tr z.1 q.1), stop u (tr z.2 q.2)) ∂μ.prod μ := by
  filter_upwards [density_eq hμ u] with z hd hz Φ hΦ
  obtain ⟨hQ, -, -⟩ := P149.L5_1_of.2 z hz
  have hm1 : Measurable fun v : F04.LifetimePath => P143.stop (rt u) v.2 :=
    (P143.measurable_stop (rt u)).comp measurable_snd
  have hm2 : Measurable fun w => P143.stop (rt u) (P143.trans z w) :=
    (P143.measurable_stop (rt u)).comp (P143.measurable_trans z)
  have e : ((S07.cornerLaw z).restrict {v | (rt u : ℝ≥0∞) < v.1}).map (fun v => P143.stop (rt u) v.2) =
      (S07.rawCauchyLaw.withDensity (F04.survivingDensity z (rt u))).map
        fun w => P143.stop (rt u) (P143.trans z w) := by
    apply P143.ext_val
    rw [Measure.map_map measurable_subtype_coe hm1, Measure.map_map measurable_subtype_coe hm2]
    exact hQ.2.2.2 (rt u)
  have hs : (S07.cornerLaw z).restrict {v | (u : ℝ) < len v} =
      (S07.cornerLaw z).restrict {v | (rt u : ℝ≥0∞) < v.1} := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [hQ.2.2.1] with v hv
    exact propext (lt_len_iff hv.2.2.1 u).symm
  have hsides : Measurable fun w => (sl w, sr w) := measurable_sl.prodMk measurable_sr
  have hdm : Measurable fun w => dens u z (sl w, sr w) := (measurable_dens u z).comp hsides
  have hΦ' : Measurable fun w => Φ (sl w, sr w) := hΦ.comp hsides
  calc _ = ∫⁻ v in {v | (rt u : ℝ≥0∞) < v.1}, Φ (sl (P143.stop (rt u) v.2), sr (P143.stop (rt u) v.2))
          ∂S07.cornerLaw z := by rw [hs]; simp only [sl_stop, sr_stop]
    _ = ∫⁻ w, Φ (sl (P143.stop (rt u) (P143.trans z w)), sr (P143.stop (rt u) (P143.trans z w)))
          ∂S07.rawCauchyLaw.withDensity (F04.survivingDensity z (rt u)) := by
        rw [← lintegral_map (f := fun w => Φ (sl w, sr w)) hΦ' hm1, e, lintegral_map hΦ' hm2]
    _ = ∫⁻ w, dens u z (sl w, sr w) * Φ (stop u (tr z.1 (sl w)), stop u (tr z.2 (sr w)))
          ∂S07.rawCauchyLaw := by
        rw [withDensity_congr_ae hd]
        refine (lintegral_withDensity_eq_lintegral_mul _ hdm (hΦ'.comp hm2)).trans ?_
        simp only [Function.comp_def]
        simp only [Pi.mul_apply, sl_stop, sr_stop, sl_trans, sr_trans]
    _ = _ := by
        refine (raw_sides hμ).lintegral_comp
          (f := fun q => dens u z q * Φ (stop u (tr z.1 q.1), stop u (tr z.2 q.2))) ?_
        refine (measurable_dens u z).mul (hΦ.comp ?_)
        exact ((measurable_stop_tr u).comp (measurable_const.prodMk measurable_fst)).prodMk
          ((measurable_stop_tr u).comp (measurable_const.prodMk measurable_snd))

end CriticalFK.P455
