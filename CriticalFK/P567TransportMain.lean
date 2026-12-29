import CriticalFK.P567Transport
import CriticalFK.P567Shift
import CriticalFK.P570Basic
import CriticalFK.P545Read

/-! P567: the reference measure and the transports of all shells (Gap 5 of the first plan), pp.156--168. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P567
open I01

variable {Ω : Type} [MeasurableSpace Ω]

theorem profilesIn_measurable {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (ξ : ℝ) (V : Set ℂ) :
    Measurable (profilesIn x ξ V) := by
  have h : Measurable fun ω : OrdinaryFieldSample Ω => ordinaryProfiles x ξ 0 ω.1 :=
    (P545.ordinaryProfiles_measurable hx ξ 0).comp measurable_fst
  exact (Measurable.of_eval fun q => (measurable_pi_apply _).comp h.fst).prodMk
    (Measurable.of_eval fun q => (measurable_pi_apply _).comp h.snd)

theorem supportedPair_measurable {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (ξ : ℝ) {s : S15.Shell}
    (hs : 0 < s.radius) : Measurable (supportedPair x ξ s) := by
  have hf := P513.measurable_ordinaryFields x hx.2.2.2.1 hx.2.2.2.2.1
  have hp : Measurable fun ω : OrdinaryFieldSample Ω => ordinaryProfiles x ξ 0 ω.1 :=
    (P545.ordinaryProfiles_measurable hx ξ 0).comp measurable_fst
  have h (U : Window) : Measurable (supportedRetained x ξ U s) :=
    ((P519.zoomPair_measurable U s.center hs 0).comp hf).prodMk
      ((Measurable.of_eval fun _ => (measurable_pi_apply _).comp hp.fst).prodMk
        (Measurable.of_eval fun _ => (measurable_pi_apply _).comp hp.snd))
  exact (h _).prodMk (h _)

/-- The readings of the output prescribed by a sample with its pool. -/
def target (x : OrdinaryData Ω) (ξ : ℝ) (L : Layout) (c : S15.GridCode) (a : Fin (L.count+1))
    (ω : OrdinaryProposalSample Ω) : FieldPair × ((RetainedOrdinary (innerWindow shellGeometry) ×
      RetainedOrdinary (exteriorWindow shellGeometry)) × PassageProfiles) :=
  (S16.changedFields ((L.recipe a).placed (actualShell c)) (ordinaryFields x ω.1),
    (supportedPair x ξ (actualShell c) ω.1,
      profilesIn x ξ (place (actualShell c) '' L.region a) (ω.2 (c, L.slot a, L.height a))))

/-- The same readings of one sample. -/
def reading (x : OrdinaryData Ω) (ξ : ℝ) (L : Layout) (c : S15.GridCode) (a : Fin (L.count+1))
    (ω : OrdinaryFieldSample Ω) : FieldPair × ((RetainedOrdinary (innerWindow shellGeometry) ×
      RetainedOrdinary (exteriorWindow shellGeometry)) × PassageProfiles) :=
  (ordinaryFields x ω, (supportedPair x ξ (actualShell c) ω, profilesIn x ξ (place (actualShell c) '' L.region a) ω))

theorem reading_measurable {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (ξ : ℝ) (L : Layout) (c : S15.GridCode)
    (a : Fin (L.count+1)) : Measurable (reading x ξ L c a) :=
  (P513.measurable_ordinaryFields x hx.2.2.2.1 hx.2.2.2.2.1).prodMk
    ((supportedPair_measurable hx ξ (P1450.radius_pos c)).prodMk (profilesIn_measurable hx ξ _))

theorem target_measurable {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (ξ : ℝ) (L : Layout) (c : S15.GridCode)
    (a : Fin (L.count+1)) : Measurable (target x ξ L c a) := by
  have hf := P513.measurable_ordinaryFields x hx.2.2.2.1 hx.2.2.2.2.1
  exact ((changed_measurable _).comp (hf.comp measurable_fst)).prodMk
    (((supportedPair_measurable hx ξ (P1450.radius_pos c)).comp measurable_fst).prodMk
      ((profilesIn_measurable hx ξ _).comp ((measurable_pi_apply _).comp measurable_snd)))

/-- Equality of readings is a Borel event. -/
theorem reading_eq_measurable {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (ξ : ℝ) (L : Layout) (c : S15.GridCode)
    (a : Fin (L.count+1)) :
    MeasurableSet {z : (FieldPair × ((RetainedOrdinary (innerWindow shellGeometry) ×
      RetainedOrdinary (exteriorWindow shellGeometry)) × PassageProfiles)) × OrdinaryFieldSample Ω |
        reading x ξ L c a z.2 = z.1} := by
  have i1 := P589.localPair_standardBorel (innerWindow shellGeometry)
  have i2 := P589.localPair_standardBorel (exteriorWindow shellGeometry)
  exact measurableSet_eq_fun ((reading_measurable hx ξ L c a).comp measurable_snd) measurable_fst

variable [StandardBorelSpace Ω]

/-- Resample given the target, then a fresh pool; the identity at shells which touch a mark. -/
def resample (x : OrdinaryData Ω) (hx : IsOrdinaryExtraction x) (ξ : ℝ) (L : Layout) [IsFiniteMeasure (ordinaryFieldLaw x)]
    [Nonempty (OrdinaryFieldSample Ω)] (c : S15.GridCode) (a : Fin (L.count+1)) :
    Kernel (OrdinaryProposalSample Ω) (OrdinaryProposalSample Ω) :=
  if Safe c then
    ((condDistrib id (reading x ξ L c a) (ordinaryFieldLaw x)) ⊗ₖ
      Kernel.prodMkLeft _ (P565.proposalKernel x hx.2.2.2.1 hx.2.2.2.2.1 (P513.OrdinaryGivenFields_of Ω x hx).1)).comap
        (target x ξ L c a) (target_measurable hx ξ L c a)
  else Kernel.id

end CriticalFK.P567
