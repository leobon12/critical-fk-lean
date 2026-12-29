import CriticalFK.P206FiniteProduct
import CriticalFK.P206Windows
import CriticalFK.P206Coding

/-! The full sample law and the record measurability in the repaired finite clause. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set IGBlueprint
open scoped ENNReal
namespace CriticalFK.P206
open S10

/-- Only the initial joint-record clause of the version obligation is used. -/
theorem initialRecord_aemeasurable_of (hF : S10.U6_1f_measurability)
    (p q : Bool) (B : Window) (hball : CoordinateBall B) :
    AEMeasurable initialRecord (doubleLaw p q B) :=
  (hF.2.2 p q B hball).1.fst

/-- The first two conjuncts now follow from named earlier statements alone. -/
theorem finite_sample_and_record_of (hB : S10.U6_1b)
    (hL : S10.L6_2_initial) (hF : S10.U6_1f_measurability)
    (p q : Bool) (B : Window) (hball : CoordinateBall B) :
    SigmaFinite (doubleLaw p q B) ∧ AEMeasurable initialRecord (doubleLaw p q B) :=
  ⟨doubleLaw_sigmaFinite hB hL p q B hball,
    initialRecord_aemeasurable_of hF p q B hball⟩

/-- Refining an observation preserves sigma-finiteness of its marginal.
The restriction set need not be Borel: all maps are measured against its actual restriction. -/
theorem sigmaFinite_refined_record {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (M : Measure X) (R : X → Y) (hR : AEMeasurable R M)
    (f : Y → Z) (hf : Measurable f) [SigmaFinite (M.map (f ∘ R))] :
    SigmaFinite (M.map R) := by
  apply SigmaFinite.of_map _ hf.aemeasurable
  rw [AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hR]
  infer_instance

/-- The actual level refines the shape record; it causes no additional
sigma-finiteness requirement once the valid-pair shape marginal is controlled. -/
theorem initialRecord_sigmaFinite_of_shapes
    (hF : S10.U6_1f_measurability) (p q : Bool) (B : Window)
    (hball : CoordinateBall B) (s : Side)
    [SigmaFinite (((doubleLaw p q B).restrict
      {x | ValidPair (initialRecord x) s}).map (fun x => (x.outer, x.observed)))] :
    SigmaFinite (((doubleLaw p q B).restrict
      {x | ValidPair (initialRecord x) s}).map initialRecord) := by
  letI : SigmaFinite (((doubleLaw p q B).restrict
      {x | ValidPair (initialRecord x) s}).map
      ((fun r : PairRecord => (r.1, r.2.1)) ∘ initialRecord)) := by
    change SigmaFinite (((doubleLaw p q B).restrict
      {x | ValidPair (initialRecord x) s}).map (fun x => (x.outer, x.observed)))
    infer_instance
  exact sigmaFinite_refined_record _ initialRecord
    ((initialRecord_aemeasurable_of hF p q B hball).mono_measure Measure.restrict_le_self)
    (fun r : PairRecord => (r.1, r.2.1)) (measurable_fst.prodMk measurable_snd.fst)

end CriticalFK.P206
