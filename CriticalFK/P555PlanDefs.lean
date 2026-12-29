import CriticalFK.P555Laws
import CriticalFK.P341Tail
import CriticalFK.S15StatementsLocal

/-! P555: explicit interfaces for the independent remaining arguments. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P555
open I01

abbrev FieldPair := PlaneField × S10.AuxiliaryField

def rotateGauge (x : ℂ) (θ : ℝ) (g : AffineGauge) : AffineGauge :=
  ((rotationGauge x θ).1 * g.1,
    (rotationGauge x θ).1 * g.2 + (rotationGauge x θ).2)

def fieldGauge (g : AffineGauge) (F : FieldPair) : FieldPair :=
  if g.1 = 0 then F else affineFields g F

def fieldGaugedLaw (ν : Measure FieldPair) : Measure FieldPair :=
  (ν.prod affineGaugeLaw).map (fun p => fieldGauge p.2 p.1)

def unitPairLaw : Measure FieldPair :=
  ((ST2.Pcrit : Measure ST2.State).map (fun s => ST2.localField 2 s.1)).prod
    S10.auxiliaryLaw

def heightPairLaw : Measure FieldPair :=
  (unitPairLaw.prod (gaussianReal 0 1)).map (fun p => (shift p.1.1 p.2, p.1.2))

/-- A finite dominating reference containing the area-one and free-height marginals. -/
def spherePairReference : Measure FieldPair := unitPairLaw + heightPairLaw

instance finite_unitPairLaw : IsFiniteMeasure unitPairLaw := by
  unfold unitPairLaw
  infer_instance

instance finite_heightPairLaw : IsFiniteMeasure heightPairLaw := by
  unfold heightPairLaw
  infer_instance

instance finite_spherePairReference : IsFiniteMeasure spherePairReference := by
  unfold spherePairReference
  infer_instance

instance finite_fieldGaugedLaw (ν : Measure FieldPair) [IsFiniteMeasure ν] :
    IsFiniteMeasure (fieldGaugedLaw ν) := by
  unfold fieldGaugedLaw
  infer_instance

def ordinaryReference : Measure FieldPair := S15.ordinaryPairLaw ⊤ (unitTest ⊤)

def pairRestriction (x : ℂ) (n : ℕ) (F : FieldPair) : S15.LocalPair (S15.germWindow x n) :=
  (restrictField (S15.germWindow x n) F.1, S10.localField (S15.germWindow x n) F.2)

def fieldGermOn {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (F : Ω → FieldPair)
    (x : ℂ) : MeasurableSpace Ω :=
  ⨅ n, S15.completedSigma P (S15.restrictionSigma (fun ω => pairRestriction x n (F ω)))

def pairGerm (P : Measure FieldPair) (x : ℂ) : MeasurableSpace FieldPair :=
  fieldGermOn P id x

/-- Increasing submeasures exhaust the law, with comparison on shrinking neighborhoods. -/
def LocalDomination (P R : Measure FieldPair) (x : ℂ) : Prop :=
  ∃ Q : ℕ → Measure FieldPair, Monotone Q ∧ (∀ n, Q n ≤ P) ∧
    (∀ A, MeasurableSet A → P A = ⨆ n, Q n A) ∧
    ∀ n, (Q n).map (pairRestriction x n) ≪ R.map (pairRestriction x n)

theorem map_ac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P Q : Measure α} (h : P ≪ Q) {f : α → β} (hf : Measurable f) :
    P.map f ≪ Q.map f := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hQ
  rw [Measure.map_apply hf hA] at hQ ⊢
  exact h hQ

theorem measurable_fieldGauge :
    Measurable (fun p : FieldPair × AffineGauge => fieldGauge p.2 p.1) := by
  have h : Measurable (fun p : FieldPair × AffineGauge =>
      ((p.1, (fun _ : ℕ => ContinuousMap.id ST1.Sphere), (fun _ : ℕ => ())), p.2)) :=
    (measurable_fst.prodMk (measurable_const.prodMk measurable_const)).prodMk measurable_snd
  have hh := ((GaugeMeasurable_of Unit).comp h).fst
  simpa only [Function.comp_def, regauge, fieldGauge, apply_ite, Prod.fst] using hh

theorem regauge_fields {M : Type} (g : AffineGauge) (s : GermSample M) :
    (regauge g s).1 = fieldGauge g s.1 := by
  simp only [regauge, fieldGauge]
  split_ifs <;> rfl

theorem gauged_fields {M : Type} [MeasurableSpace M] (μ : Measure (GermSample M))
    [IsProbabilityMeasure μ] :
    (gaugedLaw μ).map Prod.fst = fieldGaugedLaw (μ.map Prod.fst) := by
  rw [gaugedLaw, Measure.map_map measurable_fst (GaugeMeasurable_of M)]
  unfold fieldGaugedLaw
  have hp := Measure.map_prod_map μ affineGaugeLaw
    (measurable_fst : Measurable (Prod.fst : GermSample M → FieldPair)) measurable_id
  rw [Measure.map_id] at hp
  rw [hp,
    Measure.map_map measurable_fieldGauge (measurable_fst.prodMap measurable_id)]
  congr 1
  funext p
  exact regauge_fields p.2 p.1

theorem fieldGauged_ac {P Q : Measure FieldPair} (h : P ≪ Q) :
    fieldGaugedLaw P ≪ fieldGaugedLaw Q :=
  map_ac (h.prod (Measure.AbsolutelyContinuous.refl _)) measurable_fieldGauge

end CriticalFK.P555
