import CriticalFK.F04DisjointJumps
import CriticalFK.F04CauchyCharacteristic
import CriticalFK.F04PairMarkov
import CriticalFK.F04EntranceLaw
import CriticalFK.F04CauchySmallBall
import CriticalFK.F04LevyTransfer

/-! # P143, part 1. The scalar symmetric Cauchy path law

`SP` is the space of càdlàg paths `ℝ≥0 → ℝ`; `IsC μ` says that `μ` is the law of
one coordinate of the raw pair. Uniqueness of this law gives scaling and
reflection invariance. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 MoT.Lev

abbrev SP := MoT.Lev.CadPath ℝ

/-- The law of one coordinate of the raw pair. -/
structure IsC (μ : Measure SP) : Prop where
  prob : IsProbabilityMeasure μ
  levy : IsLevy (fun t (w : SP) => w.val t) μ
  law : ∀ t, HasLaw (fun w : SP => w.val t) (cauchyMeasure 0 (cauchyTimeScale t)) μ

lemma measurable_eval (t : ℝ≥0) : Measurable (fun w : SP => w.val t) :=
  (measurable_pi_apply t).comp measurable_subtype_coe

lemma measurable_joint : Measurable (fun p : ℝ≥0 × SP => p.2.val p.1) :=
  MoT.Lev.measurable_cadEval.comp measurable_swap

variable {μ : Measure SP}

/-- Measures on the path space are determined by their images in the product space. -/
lemma measure_ext_val {μ ν : Measure SP}
    (h : μ.map (fun w : SP => w.val) = ν.map (fun w : SP => w.val)) : μ = ν := by
  apply Measure.ext
  intro A hA
  change MeasurableSet[MeasurableSpace.comap (fun w : SP => w.val) MeasurableSpace.pi] A at hA
  obtain ⟨B, hB, rfl⟩ := hA
  rw [← Measure.map_apply measurable_subtype_coe hB,
    ← Measure.map_apply measurable_subtype_coe hB, h]

theorem law_unique (hμ : IsC μ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → SP} (hZ : Measurable Z)
    (hL : IsLevy (fun t ω => (Z ω).val t) P)
    (hm : ∀ t, HasLaw (fun ω => (Z ω).val t) (cauchyMeasure 0 (cauchyTimeScale t)) P) :
    P.map Z = μ := by
  have := hμ.prob
  apply measure_ext_val
  rw [Measure.map_map measurable_subtype_coe hZ]
  exact (MoT.Pf.S27_F1.identDistrib_of_isLevy hL hμ.levy fun t =>
    ⟨(hm t).aemeasurable, (hμ.law t).aemeasurable,
      (hm t).map_eq.trans (hμ.law t).map_eq.symm⟩).map_eq

theorem preserving_of (hμ : IsC μ) {Z : SP → SP} (hZ : Measurable Z)
    (hL : IsLevy (fun t w => (Z w).val t) μ)
    (hm : ∀ t, HasLaw (fun w => (Z w).val t) (cauchyMeasure 0 (cauchyTimeScale t)) μ) :
    MeasurePreserving Z μ μ := by
  have := hμ.prob
  exact ⟨hZ, law_unique hμ hZ hL hm⟩

/-- Cauchy laws under multiplication. -/
lemma cauchy_map_mul (r : ℝ) (γ γ' : ℝ≥0) (h : (γ' : ℝ) = |r| * γ) :
    (cauchyMeasure 0 γ).map (fun x => r * x) = cauchyMeasure 0 γ' := by
  have : IsProbabilityMeasure ((cauchyMeasure 0 γ).map (fun x => r * x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_map_mul, cauchy_characteristic, cauchy_characteristic, h, abs_mul]
  congr 2
  push_cast
  ring

/-! ## Reflection -/

def neg (w : SP) : SP :=
  ⟨fun t => (-1) * w.val t, w.property.continuous_comp (show Continuous fun x : ℝ => (-1) * x by fun_prop)⟩

@[simp] lemma neg_val (w : SP) (t : ℝ≥0) : (neg w).val t = - w.val t := by simp [neg]

lemma measurable_neg : Measurable neg :=
  Measurable.subtype_mk (Measurable.of_eval fun t => (measurable_eval t).const_mul _)

theorem neg_preserving (hμ : IsC μ) : MeasurePreserving neg μ μ := by
  refine preserving_of hμ measurable_neg (Transfer.levy_scale hμ.levy (-1)) fun t => ?_
  refine ⟨((measurable_eval t).const_mul (-1)).aemeasurable, ?_⟩
  have h : μ.map (fun w => (neg w).val t) =
      (μ.map (fun w : SP => w.val t)).map (fun x => (-1) * x) := by
    rw [Measure.map_map (by fun_prop) (measurable_eval t)]
    rfl
  rw [h, (hμ.law t).map_eq]
  exact cauchy_map_mul _ _ _ (by simp)

/-! ## Scaling -/

lemma cadlag_time_scale {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {c : ℝ≥0} (hc : 0 < c) :
    IsCadlag (fun t => f (c * t)) := by
  have hcont : Continuous fun t : ℝ≥0 => c * t := by fun_prop
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have h1 : Tendsto (fun u => c * u) (𝓝[>] a) (𝓝[>] (c * a)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hcont.tendsto a).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun u hu => mul_lt_mul_of_pos_left hu hc⟩
    exact (hf.isRightContinuous (c * a)).tendsto.comp h1
  · obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (c * a)
    have h1 : Tendsto (fun u => c * u) (𝓝[<] a) (𝓝[<] (c * a)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hcont.tendsto a).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun u hu => mul_lt_mul_of_pos_left hu hc⟩
    exact ⟨l, hl.comp h1⟩

def scale (c : ℝ≥0) (hc : 0 < c) (w : SP) : SP :=
  ⟨fun t => (c : ℝ)⁻¹ * w.val (c * t), (cadlag_time_scale w.property hc).continuous_comp
    (show Continuous fun x : ℝ => (c : ℝ)⁻¹ * x by fun_prop)⟩

lemma measurable_scale (c : ℝ≥0) (hc : 0 < c) : Measurable (scale c hc) :=
  Measurable.subtype_mk (Measurable.of_eval fun t => (measurable_eval _).const_mul _)

lemma levy_time_scale (hμ : IsC μ) {c : ℝ≥0} (hc : 0 < c) :
    IsLevy (fun t (w : SP) => w.val (c * t)) μ where
  meas t := (measurable_eval _).aemeasurable
  zero := by simpa using hμ.levy.zero
  indep n t ht := hμ.levy.indep n (fun i => c * t i) fun a b h => mul_le_mul_right (ht h) c
  stat s t hst := by
    have h := hμ.levy.stat (c * s) (c * t) (mul_le_mul_right hst c)
    rwa [← mul_tsub] at h
  cadlag := .of_forall fun w => cadlag_time_scale w.property hc

theorem scale_preserving (hμ : IsC μ) (c : ℝ≥0) (hc : 0 < c) :
    MeasurePreserving (scale c hc) μ μ := by
  refine preserving_of hμ (measurable_scale c hc)
    (Transfer.levy_scale (levy_time_scale hμ hc) (c : ℝ)⁻¹) fun t => ?_
  refine ⟨((measurable_eval _).const_mul _).aemeasurable, ?_⟩
  have h : μ.map (fun w => (scale c hc w).val t) =
      (μ.map (fun w : SP => w.val (c * t))).map (fun x => (c : ℝ)⁻¹ * x) := by
    rw [Measure.map_map (by fun_prop) (measurable_eval _)]
    rfl
  rw [h, (hμ.law _).map_eq]
  apply cauchy_map_mul
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [abs_of_nonneg (by positivity)]
  change Real.pi / 2 * (t : ℝ) = (c : ℝ)⁻¹ * (Real.pi / 2 * ((c : ℝ) * t))
  field_simp

/-! ## Restart at a fixed time -/

/-- Increments after time `d`. -/
def shift (d : ℝ≥0) (w : SP) : SP :=
  ⟨fun u => w.val (d + u) - w.val d, by
    refine ⟨fun a => ?_, fun a => ?_⟩
    · have h1 : Tendsto (fun u => d + u) (𝓝[>] a) (𝓝[>] (d + a)) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto a).mono_left
          nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun u hu => (add_lt_add_iff_left d).2 hu⟩
      exact ((w.property.isRightContinuous (d + a)).tendsto.comp h1).sub_const _
    · obtain ⟨l, hl⟩ := w.property.tendsto_nhdsLT (d + a)
      have h1 : Tendsto (fun u => d + u) (𝓝[<] a) (𝓝[<] (d + a)) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto a).mono_left
          nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun u hu => (add_lt_add_iff_left d).2 hu⟩
      exact ⟨l - w.val d, (hl.comp h1).sub_const _⟩⟩

@[simp] lemma shift_val (d u : ℝ≥0) (w : SP) : (shift d w).val u = w.val (d + u) - w.val d := rfl

lemma measurable_shift (d : ℝ≥0) : Measurable (shift d) :=
  Measurable.subtype_mk (Measurable.of_eval fun t => (measurable_eval _).sub (measurable_eval _))

theorem shift_preserving (hμ : IsC μ) (d : ℝ≥0) : MeasurePreserving (shift d) μ μ := by
  have := hμ.prob
  refine preserving_of hμ (measurable_shift d) (Markov.isLevy_after hμ.levy d) fun t => ?_
  have h := hμ.levy.stat d (d + t) le_self_add
  rw [add_tsub_cancel_left] at h
  exact ⟨h.aemeasurable_fst, h.map_eq.trans (hμ.law t).map_eq⟩

/-- The (completed) past at time `t`. -/
def past (μ : Measure SP) : Filtration ℝ≥0 (inferInstance : MeasurableSpace SP) :=
  augFilt (fun t (w : SP) => w.val t) μ

theorem past_incr (hμ : IsC μ) : IsIncrFilt (past μ) (fun t (w : SP) => w.val t) μ := by
  have := hμ.prob
  exact Markov.natural_increment_filtration hμ.levy measurable_eval

lemma past_eval (hμ : IsC μ) {s t : ℝ≥0} (h : s ≤ t) :
    Measurable[past μ t] (fun w : SP => w.val s) :=
  ((past_incr hμ).adapted s).mono ((past μ).mono h) le_rfl

lemma comap_shift (d : ℝ≥0) : MeasurableSpace.comap (shift d) inferInstance =
    MeasurableSpace.comap (fun (w : SP) (u : ℝ≥0) => w.val (d + u) - w.val d)
      MeasurableSpace.pi := by
  change MeasurableSpace.comap (shift d) (MeasurableSpace.comap Subtype.val MeasurableSpace.pi) = _
  rw [MeasurableSpace.comap_comp]
  rfl

/-- **Independence of past and future.** -/
theorem past_future (hμ : IsC μ) {d : ℝ≥0} {E B : Set SP} (hE : MeasurableSet[past μ d] E)
    (hB : MeasurableSet B) : μ (E ∩ shift d ⁻¹' B) = μ E * μ B := by
  have := hμ.prob
  have h := (Indep_iff _ _ _).1 ((past_incr hμ).indep d) E (shift d ⁻¹' B) hE
    (by rw [← comap_shift]; exact ⟨B, hB, rfl⟩)
  rw [h, (shift_preserving hμ d).measure_preimage hB.nullMeasurableSet]

end CriticalFK.P143
