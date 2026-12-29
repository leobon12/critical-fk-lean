import CriticalFK.P143Path
import MoT.S35S1E

/-! # P143, part 2. Time reversal of the Cauchy path at a fixed time -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 MoT.Lev

variable {μ : Measure SP}

lemma tendsto_leftLim_left {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (a : ℝ≥0) :
    Tendsto (Function.leftLim f) (𝓝[<] a) (𝓝 (Function.leftLim f a)) :=
  (continuousWithinAt_leftLim_Iic (hf.tendsto_nhdsLT_leftLim a)).tendsto.mono_left
    (nhdsWithin_mono _ Iio_subset_Iic_self)

lemma tendsto_leftLim_right {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (a : ℝ≥0) :
    Tendsto (Function.leftLim f) (𝓝[>] a) (𝓝 (f a)) := by
  apply (closed_nhds_basis (f a)).tendsto_right_iff.2
  rintro s ⟨hs, hc⟩
  have h : f ⁻¹' s ∈ 𝓝[>] a := hf.isRightContinuous a hs
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  filter_upwards [Ioo_mem_nhdsGT hu] with c hc'
  haveI : (𝓝[<] c).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, hc'.1⟩
  apply hc.mem_of_tendsto (hf.tendsto_nhdsLT_leftLim c)
  filter_upwards [Ioo_mem_nhdsLT hc'.1] with d hd
  exact hsub ⟨hd.1, hd.2.trans hc'.2⟩

lemma tendsto_sub_left {q a : ℝ≥0} (h : a < q) :
    Tendsto (fun s : ℝ≥0 => q - s) (𝓝[>] a) (𝓝[<] (q - a)) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨((continuous_const.sub continuous_id).tendsto a).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : a < s := hs
  rcases le_total s q with h' | h'
  · exact tsub_lt_tsub_left_of_le h' hs'
  · change q - s < q - a
    rw [tsub_eq_zero_of_le h']
    exact tsub_pos_of_lt h

lemma tendsto_sub_right {q a : ℝ≥0} (h : a ≤ q) :
    Tendsto (fun s : ℝ≥0 => q - s) (𝓝[<] a) (𝓝[>] (q - a)) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨((continuous_const.sub continuous_id).tendsto a).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact tsub_lt_tsub_left_of_le h hs

/-- Reversal at time `q`, continued after `q` by the path itself. -/
def revFun (q : ℝ≥0) (f : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ :=
  if s < q then f q - Function.leftLim f (q - s) else f s - f 0

lemma cadlag_revFun (q : ℝ≥0) {f : ℝ≥0 → ℝ} (hf : IsCadlag f) : IsCadlag (revFun q f) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rcases lt_or_ge a q with h | h
    · have h1 : Tendsto (fun s => f q - Function.leftLim f (q - s)) (𝓝[>] a)
          (𝓝 (f q - Function.leftLim f (q - a))) :=
        ((tendsto_leftLim_left hf _).comp (tendsto_sub_left h)).const_sub _
      have h2 : revFun q f a = f q - Function.leftLim f (q - a) := if_pos h
      rw [ContinuousWithinAt, h2]
      apply h1.congr'
      filter_upwards [Ioo_mem_nhdsGT h] with s hs
      exact (if_pos hs.2).symm
    · have h2 : revFun q f a = f a - f 0 := if_neg (not_lt.2 h)
      rw [ContinuousWithinAt, h2]
      apply ((hf.isRightContinuous a).tendsto.sub_const (f 0)).congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (if_neg (not_lt.2 (h.trans (le_of_lt hs)))).symm
  · rcases le_or_gt a q with h | h
    · refine ⟨f q - f (q - a), ?_⟩
      apply (((tendsto_leftLim_right hf _).comp (tendsto_sub_right h)).const_sub (f q)).congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (if_pos (lt_of_lt_of_le hs h)).symm
    · obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT a
      refine ⟨l - f 0, (hl.sub_const (f 0)).congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT h] with s hs
      exact (if_neg (not_lt.2 hs.1.le)).symm

def rev (q : ℝ≥0) (w : SP) : SP := ⟨revFun q w.val, cadlag_revFun q w.property⟩

lemma rev_lt {q s : ℝ≥0} (h : s < q) (w : SP) :
    (rev q w).val s = w.val q - Function.leftLim w.val (q - s) := if_pos h

lemma measurable_left (t : ℝ≥0) : Measurable (fun w : SP => Function.leftLim w.val t) :=
  MoT.S32L5.measurable_cadLeft.comp (measurable_id.prodMk measurable_const)

lemma measurable_rev (q : ℝ≥0) : Measurable (rev q) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro s
  by_cases h : s < q
  · have : (fun w : SP => revFun q w.val s) = fun w => w.val q - Function.leftLim w.val (q - s) :=
      funext fun w => if_pos h
    rw [this]
    exact (measurable_eval _).sub (measurable_left _)
  · have : (fun w : SP => revFun q w.val s) = fun w => w.val s - w.val 0 :=
      funext fun w => if_neg h
    rw [this]
    exact (measurable_eval _).sub (measurable_eval _)

/-- At a fixed time the reversed path is given by values, not left limits. -/
lemma rev_ae (hμ : IsC μ) (q s : ℝ≥0) :
    ∀ᵐ w ∂μ, (rev q w).val s = (w.val q - w.val (q - min s q)) + (w.val (max s q) - w.val q) := by
  haveI := hμ.prob
  filter_upwards [Jumps.no_fixed_jump hμ.levy (q - s), hμ.levy.zero] with w hw h0
  rcases lt_or_ge s q with h | h
  · have hw' : Function.leftLim w.val (q - s) = w.val (q - s) := hw
    rw [rev_lt h, hw', min_eq_left h.le, max_eq_right h.le]
    ring
  · have h1 : (rev q w).val s = w.val s - w.val 0 := if_neg (not_lt.2 h)
    rw [h1, min_eq_right h, max_eq_left h, tsub_self]
    ring

/-- Sums of independent Cauchy variables. -/
lemma cauchy_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → ℝ} {a b : ℝ≥0} (hU : HasLaw U (cauchyMeasure 0 (cauchyTimeScale a)) P)
    (hV : HasLaw V (cauchyMeasure 0 (cauchyTimeScale b)) P) (h : IndepFun U V P) :
    HasLaw (fun ω => U ω + V ω) (cauchyMeasure 0 (cauchyTimeScale (a + b))) P := by
  refine ⟨hU.aemeasurable.add hV.aemeasurable, ?_⟩
  haveI : IsProbabilityMeasure (P.map (fun ω => U ω + V ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hU.aemeasurable.add hV.aemeasurable)).mpr inferInstance
  apply Measure.ext_of_charFun
  have h1 := h.charFun_map_add_eq_mul hU.aemeasurable hV.aemeasurable
  change charFun (P.map (U + V)) = _
  rw [h1, hU.map_eq, hV.map_eq]
  funext u
  rw [Pi.mul_apply, cauchy_characteristic, cauchy_characteristic, cauchy_characteristic,
    ← Complex.exp_add]
  congr 1
  have : ((cauchyTimeScale (a + b) : ℝ≥0) : ℝ) = cauchyTimeScale a + cauchyTimeScale b := by
    change Real.pi / 2 * ((a : ℝ) + b) = Real.pi / 2 * a + Real.pi / 2 * b
    ring
  rw [this]
  push_cast
  ring

lemma incr_law (hμ : IsC μ) {s t : ℝ≥0} (h : s ≤ t) :
    HasLaw (fun w : SP => w.val t - w.val s) (cauchyMeasure 0 (cauchyTimeScale (t - s))) μ :=
  ⟨((measurable_eval _).sub (measurable_eval _)).aemeasurable,
    (hμ.levy.stat s t h).map_eq.trans (hμ.law (t - s)).map_eq⟩

/-- Functions of the past are independent of functions of the increments afterwards. -/
lemma indep_past_shift (hμ : IsC μ) {d : ℝ≥0} {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {f : SP → α} (hf : Measurable[past μ d] f) {G : SP → β} (hG : Measurable G) :
    IndepFun f (fun w => G (shift d w)) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h := past_future hμ (hf hs) (hG ht)
  have h' := (shift_preserving hμ d).measure_preimage (hG ht).nullMeasurableSet
  rw [← h'] at h
  exact h

lemma min_max_add {q s t : ℝ≥0} (h : s ≤ t) :
    (min t q - min s q) + (max t q - max s q) = t - s := by
  apply NNReal.coe_injective
  have h' : (s : ℝ) ≤ t := h
  rw [NNReal.coe_add, NNReal.coe_sub (min_le_min_right q h), NNReal.coe_sub (max_le_max_right q h),
    NNReal.coe_sub h]
  push_cast
  linarith [min_add_max (t : ℝ) q, min_add_max (s : ℝ) q]

lemma rev_incr_ae (hμ : IsC μ) (q s t : ℝ≥0) :
    (fun w => (rev q w).val t - (rev q w).val s) =ᵐ[μ]
      fun w => (w.val (q - min s q) - w.val (q - min t q)) + (w.val (max t q) - w.val (max s q)) := by
  filter_upwards [rev_ae hμ q s, rev_ae hμ q t] with w hs ht
  rw [hs, ht]
  ring

lemma rev_incr_law (hμ : IsC μ) (q : ℝ≥0) {s t : ℝ≥0} (h : s ≤ t) :
    HasLaw (fun w => (rev q w).val t - (rev q w).val s)
      (cauchyMeasure 0 (cauchyTimeScale (t - s))) μ := by
  have := hμ.prob
  have h1 : q - min t q ≤ q - min s q := tsub_le_tsub_left (min_le_min_right q h) q
  have hU := incr_law hμ h1
  have hV := incr_law hμ (max_le_max_right q h)
  have e : (q - min s q) - (q - min t q) = min t q - min s q := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub h1, NNReal.coe_sub (min_le_right _ _), NNReal.coe_sub (min_le_right _ _),
      NNReal.coe_sub (min_le_min_right q h)]
    ring
  rw [e] at hU
  have hi : IndepFun (fun w : SP => w.val (q - min s q) - w.val (q - min t q))
      (fun w => w.val (max t q) - w.val (max s q)) μ := by
    have h2 := indep_past_shift hμ (d := q)
      (f := fun w : SP => w.val (q - min s q) - w.val (q - min t q))
      (((past_eval hμ tsub_le_self)).sub (past_eval hμ tsub_le_self))
      (G := fun w : SP => w.val (max t q - q) - w.val (max s q - q))
      ((measurable_eval _).sub (measurable_eval _))
    refine h2.congr (ae_eq_refl _) (.of_forall fun w => ?_)
    simp only [shift_val, add_tsub_cancel_of_le (le_max_right _ q)]
    ring
  have h3 := cauchy_add hU hV hi
  rw [min_max_add h] at h3
  exact h3.congr (rev_incr_ae hμ q s t)

lemma rev_zero (hμ : IsC μ) (q : ℝ≥0) : ∀ᵐ w ∂μ, (rev q w).val 0 = 0 := by
  filter_upwards [rev_ae hμ q 0] with w hw
  rw [hw]
  simp

end CriticalFK.P143
