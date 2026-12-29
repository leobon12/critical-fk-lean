import CriticalFK.F04PathDefinitions
import MoT.FullVB
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Standard Borel structure of the actual càdlàg sample space.

Rational evaluations give a measurable encoding with a measurable inverse
on its Borel image. This is the space used for the stopped-law extension.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.PathSpace

abbrev ScalarPath := MoT.Lev.CadPath ℝ

def encode (w : ScalarPath) (q : ℚ) : ℝ := w.val (q : ℝ).toNNReal

def decode (y : ℚ → ℝ) : ScalarPath :=
  if hy : y ∈ MoT.Full.good then
    ⟨fun t => MoT.Full.fromRat y t, MoT.Full.cadlag_half (MoT.Full.fromRat_cadlag hy)⟩
  else ⟨0, IsCadlag.const⟩

lemma measurable_encode : Measurable encode :=
  Measurable.of_eval fun q => (measurable_pi_apply _).comp measurable_subtype_coe

lemma measurable_decode : Measurable decode := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro t
  change Measurable (fun y => (decode y).val t)
  have he : (fun y => (decode y).val t) =
      fun y => if y ∈ MoT.Full.good then MoT.Full.fromRat y t else 0 := by
    funext y
    simp only [decode]
    split_ifs <;> rfl
  rw [he]
  exact Measurable.ite MoT.Full.measurableSet_good
    (MoT.Full.measurable_fromRat _) measurable_const

lemma decode_encode (w : ScalarPath) : decode (encode w) = w := by
  have hc := MoT.Full.cadlag_line w.property
  have hg : encode w ∈ MoT.Full.good := MoT.Full.good_of_cadlag hc
  apply Subtype.ext
  funext t
  simp only [decode, dif_pos hg]
  have he := congrFun (MoT.Full.fromRat_eq hc) (t : ℝ)
  change MoT.Full.fromRat (fun q : ℚ => w.val (q : ℝ).toNNReal) t = w.val t
  simpa only [Real.toNNReal_coe] using he

def codes : Set (ℚ → ℝ) := {y | encode (decode y) = y}

lemma measurableSet_codes : MeasurableSet codes :=
  measurableSet_eq_fun (measurable_encode.comp measurable_decode) measurable_id

def codeEquiv : ScalarPath ≃ᵐ codes where
  toFun w := ⟨encode w, by simp only [codes, mem_setOf_eq, decode_encode]⟩
  invFun y := decode y.val
  left_inv := decode_encode
  right_inv y := Subtype.ext y.property
  measurable_toFun := by
    exact measurable_encode.subtype_mk
  measurable_invFun := measurable_decode.comp measurable_subtype_coe

lemma standardBorel_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] (e : X ≃ᵐ Y) : StandardBorelSpace X := by
  let _ := upgradeStandardBorel Y
  let _ : TopologicalSpace X := TopologicalSpace.induced e inferInstance
  have _ : PolishSpace X := e.toEquiv.polishSpace_induced
  have _ : BorelSpace X := ⟨by
    rw [borel_comap, ← (inferInstance : BorelSpace Y).measurable_eq]
    exact e.measurableEmbedding.comap_eq.symm⟩
  infer_instance

instance scalar_standardBorel : StandardBorelSpace ScalarPath := by
  letI := measurableSet_codes.standardBorel
  exact standardBorel_equiv codeEquiv

def pairEquiv : CadlagPath ≃ᵐ (ScalarPath × ScalarPath) where
  toFun w := (⟨fun t => (w.val t).1, w.property.continuous_comp continuous_fst⟩,
    ⟨fun t => (w.val t).2, w.property.continuous_comp continuous_snd⟩)
  invFun p := ⟨fun t => (p.1.val t, p.2.val t), by
    constructor
    · intro t
      exact (p.1.property.isRightContinuous t).prodMk (p.2.property.isRightContinuous t)
    · intro t
      obtain ⟨a, ha⟩ := p.1.property.tendsto_nhdsLT t
      obtain ⟨b, hb⟩ := p.2.property.tendsto_nhdsLT t
      exact ⟨(a, b), ha.prodMk_nhds hb⟩⟩
  left_inv w := Subtype.ext (funext fun t => Prod.eta (w.val t))
  right_inv p := by rfl
  measurable_toFun :=
    ((Measurable.of_eval fun t =>
      ((measurable_pi_apply t).comp measurable_subtype_coe).fst).subtype_mk).prodMk
    ((Measurable.of_eval fun t =>
      ((measurable_pi_apply t).comp measurable_subtype_coe).snd).subtype_mk)
  measurable_invFun := by
    have hm : Measurable (fun p : ScalarPath × ScalarPath =>
        fun t : ℝ≥0 => (p.1.val t, p.2.val t)) := Measurable.of_eval fun t =>
      ((measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_fst)).prodMk
      ((measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_snd))
    exact hm.subtype_mk

instance pair_standardBorel : StandardBorelSpace CadlagPath :=
  standardBorel_equiv pairEquiv

#print axioms pair_standardBorel

end CriticalFK.F04.PathSpace
