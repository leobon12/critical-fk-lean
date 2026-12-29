import CriticalFK.F04FixedJumps
import CriticalFK.F04ExitMeasurability
import MoT.S32L5B
import MoT.S32L4H

/-! # Independent càdlàg coordinates do not jump together. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.Jumps

abbrev ScalarPath := MoT.Lev.CadPath ℝ

def commonJumps : Set (ScalarPath × ScalarPath) :=
  {p | ∃ t, Function.leftLim p.1.val t ≠ p.1.val t ∧
    Function.leftLim p.2.val t ≠ p.2.val t}

lemma nullMeasurable_commonJumps (Q : Measure (ScalarPath × ScalarPath)) [SFinite Q] :
    NullMeasurableSet commonJumps Q := by
  apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) Q
    (E := {q : (ScalarPath × ScalarPath) × ℝ≥0 |
      Function.leftLim q.1.1.val q.2 ≠ q.1.1.val q.2 ∧
      Function.leftLim q.1.2.val q.2 ≠ q.1.2.val q.2})
  have hL : Measurable (fun q : (ScalarPath × ScalarPath) × ℝ≥0 => (q.1.1, q.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hR : Measurable (fun q : (ScalarPath × ScalarPath) × ℝ≥0 => (q.1.2, q.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  exact ((measurableSet_eq_fun (MoT.S32L5.measurable_cadLeft.comp hL)
    (MoT.Lev.measurable_cadEval.comp hL)).compl).inter
      ((measurableSet_eq_fun (MoT.S32L5.measurable_cadLeft.comp hR)
        (MoT.Lev.measurable_cadEval.comp hR)).compl)

lemma product_no_common_jumps (Q R : Measure ScalarPath) [SFinite Q] [SFinite R]
    (hR : ∀ t, ∀ᵐ w ∂ R, Function.leftLim w.val t = w.val t) :
    Q.prod R commonJumps = 0 := by
  rw [Measure.prod_apply₀ (nullMeasurable_commonJumps (Q.prod R))]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply Filter.Eventually.of_forall
  intro w
  have hc := MoT.S32L4.countable_jumps w.property
  have h : ∀ᵐ v ∂ R, ∀ t ∈ {t | Function.leftLim w.val t ≠ w.val t},
      Function.leftLim v.val t = v.val t := (ae_ball_iff hc).mpr fun t _ => hR t
  have he : ∀ᵐ v ∂ R, v ∉ Prod.mk w ⁻¹' commonJumps := by
    filter_upwards [h] with v hv
    rintro ⟨t, ht, ht'⟩
    exact ht' (hv t ht)
  simpa only [not_not, setOf_mem_eq, Pi.zero_apply] using ae_iff.mp he

def leftPath (w : CadlagPath) : ScalarPath :=
  ⟨fun t => (w.val t).1, w.property.continuous_comp continuous_fst⟩

def rightPath (w : CadlagPath) : ScalarPath :=
  ⟨fun t => (w.val t).2, w.property.continuous_comp continuous_snd⟩

lemma measurable_leftPath : Measurable leftPath := by
  have hm : Measurable (fun w : CadlagPath => (leftPath w).val) :=
    Measurable.of_eval fun t => ((measurable_pi_apply t).comp measurable_subtype_coe).fst
  exact hm.subtype_mk

lemma measurable_rightPath : Measurable rightPath := by
  have hm : Measurable (fun w : CadlagPath => (rightPath w).val) :=
    Measurable.of_eval fun t => ((measurable_pi_apply t).comp measurable_subtype_coe).snd
  exact hm.subtype_mk

theorem raw_no_common_jumps {P : Measure CadlagPath} (hP : IsCauchyPairLaw P) :
    ∀ᵐ w ∂P, ∀ t,
      Function.leftLim (fun s => (w.val s).1) t = (w.val t).1 ∨
      Function.leftLim (fun s => (w.val s).2) t = (w.val t).2 := by
  letI := hP.1
  let Q := P.map leftPath
  let R := P.map rightPath
  haveI : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff measurable_leftPath.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff measurable_rightPath.aemeasurable).mpr inferInstance
  have hR : ∀ t, ∀ᵐ w ∂ R, Function.leftLim w.val t = w.val t := by
    intro t
    have hm : Measurable (fun w : ScalarPath => Function.leftLim w.val t) :=
      MoT.S32L5.measurable_cadLeft.comp (measurable_id.prodMk measurable_const)
    apply (ae_map_iff measurable_rightPath.aemeasurable
      (measurableSet_eq_fun hm ((measurable_pi_apply t).comp measurable_subtype_coe))).mpr
    exact no_fixed_jump hP.2.2.1 t
  have hi : IndepFun leftPath rightPath P := by
    change Indep (MeasurableSpace.comap leftPath
      (MeasurableSpace.comap Subtype.val MeasurableSpace.pi))
      (MeasurableSpace.comap rightPath
        (MeasurableSpace.comap Subtype.val MeasurableSpace.pi)) P
    rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    exact hP.2.2.2.1
  have hp : MeasurePreserving (fun w => (leftPath w, rightPath w)) P (Q.prod R) :=
    ⟨measurable_leftPath.prodMk measurable_rightPath,
      (indepFun_iff_map_prod_eq_prod_map_map measurable_leftPath.aemeasurable
        measurable_rightPath.aemeasurable).mp hi⟩
  have hz : ∀ᵐ p ∂Q.prod R, p ∉ commonJumps := by
    apply ae_iff.mpr
    simpa only [not_not, setOf_mem_eq] using product_no_common_jumps Q R hR
  filter_upwards [hp.quasiMeasurePreserving.ae hz] with w hw
  intro t
  by_contra h
  push Not at h
  exact hw ⟨t, h.1, h.2⟩

#print axioms product_no_common_jumps
#print axioms raw_no_common_jumps

end CriticalFK.F04.Jumps
