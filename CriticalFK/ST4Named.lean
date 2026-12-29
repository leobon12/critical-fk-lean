import CriticalFK.ST4Continuum
import CriticalFK.ST2Named

/-! Names for the clauses of Theorem 1.1 in its long form. The decoration with
nested CLE4 (`CLESpecification`) belongs to the paragraph after the theorem and is kept apart. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.ST4

/-- Circle averages of the critical field are read correctly for almost every centre. from: S01.P2_9
(local absolute continuity away from the marks), S01.CircleVersionBridge. -/
def CriticalReadingsPcrit : Prop := CriticalCircleReadings ST2.Pcrit

/-- The two choices of the critical law agree. from: S01.P2_6, S01.P2_9, S02.P2_16, S02.U2_6_metric_input,
CriticalReadingsPcrit, SubcriticalCircleReadings. -/
def CriticalLawIsPcrit : Prop :=
  SphereSpecification criticalLaw ∧ criticalLaw = ST2.Pcrit ∧
    ∀ P : ST2.Law, SphereSpecification P → P = criticalLaw

/-- Measurable target values for every critical metric. from: CriticalLawIsPcrit, S02.P2_16, FullGraphMeasurable. -/
def TargetAll : Prop := ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D → TargetSpecification D

/-- Theorem 1.1, page 4 (the theorem in italics), in the long form: all clauses of `T1_1` except the
independent nested CLE4. -/
def T1_1_italic : Prop :=
  SphereSpecification criticalLaw ∧
  (∀ P : ST2.Law, SphereSpecification P → P = criticalLaw) ∧
  ST2.AreaRealization criticalLaw criticalArea ∧
  CriticalNormalizationsExist ∧ CommonLocalVersions ∧ TargetAll ∧ FullGraphExists ∧ FullGraphMeasurable

theorem T1_1_of_italic (h : T1_1_italic) (hc : CLESpecification) : T1_1 :=
  T1_1_of h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 hc h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

end CriticalFK.ST4
