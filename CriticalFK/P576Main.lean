import CriticalFK.P576Core
import CriticalFK.P576Window
import CriticalFK.P576Far

/-! U10.3-helperTangent for the actual passages, p.185. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P576
open I01 S08 P574

def HelperConclusion (x : S20.PassageObservation) : Prop :=
  x.accessible = true → S20.Protected x →
    x.helperStartPerimeter = ∞ ∧ x.helperStartOffset = 0 ∧
    (S20.SingularCore x.helper ∨
      S20.FiniteCore x.helper ∧ x.helperExecutedTime = ∞ ∧
        ((∃ a, S20.TangentPositive x.helper ⟨a, true⟩) ∨ S20.HelperTwoDips x.helper))

lemma measurableSet_conclusion : MeasurableSet {x | HelperConclusion x} := by
  have h := P575.measurable_observationTuple
  have hhm : Measurable S20.PassageObservation.helper := h.snd.fst
  have hmargin := h.snd.snd.snd.snd.snd.fst (measurableSet_singleton ∞)
  have hper := h.snd.snd.snd.snd.snd.snd.fst (measurableSet_singleton ∞)
  have hoff := h.snd.snd.snd.snd.snd.snd.snd.fst (measurableSet_singleton (0 : ℝ))
  have hex := h.snd.snd.snd.snd.snd.snd.snd.snd.fst (measurableSet_singleton ∞)
  have hav := h.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (measurableSet_singleton true)
  have hsing : MeasurableSet {w : S20.TangentRecord | S20.SingularCore w} := by
    unfold S20.SingularCore
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurable_osc j (measurableSet_singleton ∞)
  have hpos : MeasurableSet {w : S20.TangentRecord | ∃ a, S20.TangentPositive w ⟨a,true⟩} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun a => measurableSet_positive ⟨a,true⟩
  have hdip : MeasurableSet {w : S20.TangentRecord | S20.HelperTwoDips w} := by
    refine measurableSet_finite.inter (s₂ := {w | ∀ a, S20.TangentDip w ⟨a,true⟩}) ?_
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun a => measurableSet_dip ⟨a,true⟩
  exact hav.imp (hmargin.imp (hper.inter (hoff.inter ((hhm hsing).union
    ((hhm measurableSet_finite).inter (hex.inter ((hhm hpos).union (hhm hdip))))))))

theorem U10_3_helperTangent_actual_of (h1 : CriticalFK.I01.U10_3_helpers_actual)
    (h2 : CriticalFK.I01.L10_12_passages) (h3 : CriticalFK.I01.U10_3_interference_actual) :
    CriticalFK.I01.U10_3_helperTangent_actual := by
  intro c buffers s interval hbuf hs hf φ ν hν a
  obtain ⟨C,p₀,hC,h1⟩ := h1
  have hF : Fresh C p₀ := fun d p t u hp k => (h1 d p t u hp k).2.2
  have hl := liftFacts c buffers s interval hs hf
  obtain ⟨-,hst,hco⟩ := h2 c buffers s interval hbuf hs hf φ ν hν a
  have hin := h3 c buffers s interval hbuf hs hf φ ν hν a
  have hm : Measurable fun w : PassageArray c.moment => passageOf (w 0 a) :=
    measurable_passageOf.comp (P575.measurable_base 0 a)
  refine ⟨fun j M _ => window_absolutelyContinuous hs hl hC hF hν a j M, ?_⟩
  show ∀ᵐ x ∂(ν.map fun w => passageOf (w 0 a)), HelperConclusion x
  rw [ae_map_iff hm.aemeasurable measurableSet_conclusion]
  filter_upwards [ae_of_ae_map hm.aemeasurable hin, core_dichotomy hs hl hν a hst hco
    (aperture_far hbuf hs hl hf hν a),
    positive_or_dip hs hl hC hF hν a, ae_isPoint hs hl hν] with w h5 h6 h7 ⟨L,hL,hw⟩ hacc hprot
  obtain ⟨hone,hearly,k,hav,hrec,hpe,hex⟩ := accessible_spec hacc
  have hkind := (point_kind hw 0 a _ _ k hav).2
  rcases h5 hone hprot hkind with ⟨-,hoff,hper⟩ | ⟨he,-⟩
  swap
  · rw [hearly] at he; exact absurd he (by simp)
  refine ⟨hper,hoff,?_⟩
  have hR := point_record hw 0 a _ _ k hav
  rw [hrec, hex]
  rcases core_alternative _ (point_anti hw 0 a _ _ k) (limit_finite (hw.2 0) hR) (h6 k hone) with
    hsing | hfin
  · exact Or.inl hsing
  refine Or.inr ⟨hfin,point_executed hw 0 a _ _ k hav ⟨0,hfin.1 0⟩ (hpe ▸ hper),?_⟩
  obtain ⟨B,hB⟩ := limit_offsets (hw.2 0) hR ⟨0,hfin.1 0⟩
  have hat : ∀ j, helperAt a (positiveHalf (w 0 a).main).coordinate
      (!(positiveHalf (w 0 a).main).forward) k 0 w ∈ FiniteAt j := fun j => by
    refine ⟨hav,fun i => ?_⟩
    obtain ⟨h8,h9⟩ := hB j true i
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · intro h; rw [h] at h8; exact EReal.coe_ne_bot _ (le_bot_iff.mp h8)
    · intro h; rw [h] at h9; exact EReal.coe_ne_top _ (top_le_iff.mp h9)
  have hhalf := h7 _ _ k hat
  by_cases hpos : ∃ e, S20.TangentPositive ((P575.selected (w 0 a)).helper k).record ⟨e,true⟩
  · exact Or.inl hpos
  · exact Or.inr ⟨hfin,fun e => (hhalf e).resolve_left fun h => hpos ⟨e,h⟩⟩

end CriticalFK.P576
