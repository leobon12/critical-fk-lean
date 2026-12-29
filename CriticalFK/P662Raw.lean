import CriticalFK.P662Scalar
import CriticalFK.P662PairEvents
import CriticalFK.F04RawUniqueness

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P662
open F04 S07

def combine (p : RawPath × RawPath) : RawPath :=
  ⟨fun t => ((p.1.val t).1, (p.2.val t).1),
    (p.1.property.continuous_comp continuous_fst).continuous_comp₂
      (p.2.property.continuous_comp continuous_fst) continuous_id⟩

lemma measurable_combine : Measurable combine :=
  (Measurable.of_eval fun t =>
    (((measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_fst)).fst.prodMk
      ((measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_snd)).fst)).subtype_mk

lemma combine_left (p : RawPath × RawPath) (t : ℝ≥0) :
    jump (combine p) .left t = jump p.1 .left t := rfl

lemma combine_right (p : RawPath × RawPath) (t : ℝ≥0) :
    jump (combine p) .right t = jump p.2 .left t := rfl

lemma combine_good {w q : RawPath} (hw : ScalarGood w ∅) (hq : ScalarGood q (sizes w)) :
    JumpDistinct (combine (w, q)) ⊤ ∧ Accum (combine (w, q)) := by
  refine ⟨?_, hw.2.2⟩
  rintro ⟨s, a⟩ hs ⟨t, b⟩ ht he
  have hcross (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t)
      (hjs : jump w .left s ≠ 0) (hjt : jump q .left t ≠ 0)
      (he : |jump w .left s| = |jump q .left t|) : False :=
    hq.1 t ht hjt ⟨s, ⟨hs, hjs⟩, he⟩
  cases a <;> cases b
  · exact Prod.ext (hw.2.1 ⟨hs.1, hs.2.2⟩ ⟨ht.1, ht.2.2⟩ he) rfl
  · exact False.elim (hcross s t hs.1 ht.1 hs.2.2 ht.2.2 he)
  · exact False.elim (hcross t s ht.1 hs.1 ht.2.2 hs.2.2 he.symm)
  · exact Prod.ext (hq.2.1 ⟨hs.1, hs.2.2⟩ ⟨ht.1, ht.2.2⟩ he) rfl

lemma raw_good_exists : ∃ P : Measure RawPath, IsRawCauchyLaw P ∧
    ∀ᵐ w ∂ P, JumpDistinct w ⊤ ∧ Accum w := by
  obtain ⟨Q, hQ, hL, hl, hg⟩ := scalar_law_exists
  letI := hQ
  have hm : ∀ t, Measurable (fun w : RawPath => (w.val t).1) := fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).fst
  have hmL : ∀ t, Measurable (fun w : RawPath => (w.val t).1) := hm
  have hmR : ∀ t, Measurable (fun w : RawPath => (w.val t).2) := fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).snd
  have h1 := Transfer.levy_pullback hL hm
    (measurePreserving_fst : MeasurePreserving Prod.fst (Q.prod Q) Q)
  have h2 := Transfer.levy_pullback hL hm
    (measurePreserving_snd : MeasurePreserving Prod.snd (Q.prod Q) Q)
  let P := (Q.prod Q).map combine
  have hP : IsRawCauchyLaw P := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Measure.isProbabilityMeasure_map_iff measurable_combine.aemeasurable).2 inferInstance
    · exact Transfer.levy_map hmL (fun w => w.property.continuous_comp continuous_fst)
        measurable_combine h1
    · exact Transfer.levy_map hmR (fun w => w.property.continuous_comp continuous_snd)
        measurable_combine h2
    · exact (Transfer.independent_pair_map_iff measurable_combine
        (Measurable.of_eval hmL) (Measurable.of_eval hmR)).2
        (indepFun_prod (Measurable.of_eval hm) (Measurable.of_eval hm))
    · intro t
      have ht := (hl t).comp
        (measurePreserving_fst : MeasurePreserving Prod.fst (Q.prod Q) Q).hasLaw
      exact CanonicalLaw.law_map measurable_combine (hmL t) ht
    · intro t
      have ht := (hl t).comp
        (measurePreserving_snd : MeasurePreserving Prod.snd (Q.prod Q) Q).hasLaw
      exact CanonicalLaw.law_map measurable_combine (hmR t) ht
  haveI : IsProbabilityMeasure P := hP.1
  have hnull : NullMeasurableSet {w | JumpDistinct w ⊤ ∧ Accum w} P :=
    (jumpDistinct_null ⊤ P).inter (accum_null P)
  refine ⟨P, hP, ae_map_of_null measurable_combine hnull ?_⟩
  apply ae_prod_of_ae_ae (hnull.preimage ⟨measurable_combine, Measure.AbsolutelyContinuous.rfl⟩)
  filter_upwards [hg ∅ countable_empty] with w hw
  exact (hg (sizes w) (sizes_countable w)).mono fun q hq => combine_good hw hq

/-- The jump properties depend only on the raw Cauchy law, not its realization. -/
theorem raw_good {P : Measure RawPath} (hP : IsRawCauchyLaw P) :
    ∀ᵐ w ∂ P, JumpDistinct w ⊤ ∧ Accum w := by
  obtain ⟨Q, hQ, hg⟩ := raw_good_exists
  simpa only [F04.raw_cauchy_unique hP hQ] using hg

end CriticalFK.P662
