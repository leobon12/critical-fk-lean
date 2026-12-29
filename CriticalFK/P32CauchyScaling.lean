import CriticalFK.P32RecordPath
import MoT.Pf.S27_F1e

/-! Cauchy self-similarity on the original sample space. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.CauchyRegularity
open MoT.Lev

lemma cadlag_rescale {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (a : ℝ) {c : ℝ≥0} (hc : 0 < c) :
    IsCadlag (fun t => a * x (c * t)) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have ht : Tendsto (fun u : ℝ≥0 => c * u) (𝓝[>] t) (𝓝[>] (c * t)) :=
      tendsto_nhdsWithin_iff.2
        ⟨((continuous_const.mul continuous_id).tendsto t).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun u hu => mul_lt_mul_of_pos_left hu hc⟩
    exact ((hx.isRightContinuous (c * t)).tendsto.comp ht).const_mul a
  · have ht : Tendsto (fun u : ℝ≥0 => c * u) (𝓝[<] t) (𝓝[<] (c * t)) :=
      tendsto_nhdsWithin_iff.2
        ⟨((continuous_const.mul continuous_id).tendsto t).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun u hu => mul_lt_mul_of_pos_left hu hc⟩
    obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT (c * t)
    exact ⟨a * l, (hl.comp ht).const_mul a⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

lemma levy_rescale (hX : IsLevy X P) (a : ℝ) {c : ℝ≥0} (hc : 0 < c) :
    IsLevy (fun t ω => a * X (c * t) ω) P := by
  refine ⟨fun t => (hX.meas _).const_mul _, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hX.zero] with ω h0
    simp only [mul_zero, h0]
  · intro n t ht
    have hh := hX.indep n (fun i => c * t i) fun i j hij => mul_le_mul_right (ht hij) c
    refine (hh.comp (fun _ x => a * x) fun _ => measurable_const_mul _).congr fun i =>
      .of_forall fun ω => ?_
    simp only [Function.comp_def, mul_sub]
  · intro s t hst
    have hh := (hX.stat _ _ (mul_le_mul_right hst c)).comp (measurable_const_mul a)
    rw [← mul_tsub] at hh
    simpa only [Function.comp_def, mul_sub] using hh
  · exact hX.cadlag.mono fun ω hx => cadlag_rescale hx a hc

lemma scale_law (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    {c : ℝ≥0} (hc : 0 < c) (t : ℝ≥0) :
    HasLaw (fun ω => (c : ℝ) * X (c⁻¹ * t) ω) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P := by
  refine ⟨(hLaw _).aemeasurable.const_mul _, Measure.ext_of_charFun (funext fun u => ?_)⟩
  rw [charFun_map_mul_comp (hLaw _).aemeasurable, (hLaw _).map_eq,
    F04.cauchy_characteristic, F04.cauchy_characteristic]
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have he : (F04.cauchyTimeScale (c⁻¹ * t) : ℝ) * |(c : ℝ) * u| =
      (F04.cauchyTimeScale t : ℝ) * |u| := by
    change (Real.pi / 2 * ((c : ℝ)⁻¹ * (t : ℝ))) * |(c : ℝ) * u| =
      (Real.pi / 2 * (t : ℝ)) * |u|
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < c from hc)]
    field_simp
  rw [he]

lemma scale_ident (hX : IsLevy X P)
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    {c : ℝ≥0} (hc : 0 < c) :
    IdentDistrib (fun ω t => (c : ℝ) * X (c⁻¹ * t) ω) (path X) P P := by
  exact MoT.Pf.S27_F1.identDistrib_of_isLevy (levy_rescale hX c (inv_pos.2 hc)) hX
    (fun t => ⟨(scale_law hLaw hc t).aemeasurable, (hLaw t).aemeasurable,
      (scale_law hLaw hc t).map_eq.trans (hLaw t).map_eq.symm⟩)

lemma scale_record_set {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {a c : ℝ≥0} (ha : 0 < a) (hc : 0 < c) :
    (fun t => c * t) '' infSet x = infSet (fun t => (a : ℝ) * x (c⁻¹ * t)) := by
  have ha' : (0 : ℝ) < a := ha
  ext t
  rw [RecordPath.mem_infSet_iff (cadlag_rescale hx a (inv_pos.2 hc))]
  constructor
  · rintro ⟨u, hu, rfl⟩ r hr
    dsimp only at hr ⊢
    rw [inv_mul_cancel_left₀ hc.ne']
    exact mul_le_mul_of_nonneg_left ((RecordPath.mem_infSet_iff hx u).1 hu _
      ((inv_mul_le_iff₀ hc).2 hr)) ha'.le
  · intro ht
    refine ⟨c⁻¹ * t, (RecordPath.mem_infSet_iff hx _).2 fun r hr => ?_,
      mul_inv_cancel_left₀ hc.ne' t⟩
    have hh := ht (c * r) (by rwa [le_inv_mul_iff₀ hc] at hr)
    rw [inv_mul_cancel_left₀ hc.ne'] at hh
    exact le_of_mul_le_mul_left hh ha'

#print axioms scale_ident
end CriticalFK.P32.CauchyRegularity
