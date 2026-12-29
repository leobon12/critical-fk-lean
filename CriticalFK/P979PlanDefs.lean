import CriticalFK.P979Selection

/-! Two independent interfaces: geometric selection and the marked raw law. -/
noncomputable section
open Set Filter MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P979
open S07 P931

abbrev RawTuple (ι : Type) := {k : ι → ℕ // Function.Injective k}

def tupleFields {ι : Type} (c : ℝ) (k : RawTuple ι) (w : P474.FieldInput) :
    ι → Fld dWin := fun i => rawField c w.1.1.2 w.1.2 (k.1 i) w.2

def tupleNegative {ι : Type} (c : ℝ) (k : RawTuple ι) (w : P474.FieldInput) : Prop :=
  ∀ i, ∃ ch, S05.rawCut 2 (geometricMarks w.1.1.2 w.1.2)
    (S44.geo c w.1.1.2 w.1.2 w.2) (k.1 i) = some ch ∧ ch.positive = false

def geometryInput (z : ℝ × ℝ) (c : ℝ) (B : Set CutSample) : Measure P474.FieldInput :=
  (signedInputLaw z c).restrict (S44.signedSample c ⁻¹' B)

theorem measurable_sample (ht : S44.Q13_transport) (c : ℝ) :
    Measurable (S44.signedSample c) :=
  measurable_fst.prodMk ((P474.measurable_geo ht).comp
    (measurable_const.prodMk (measurable_fst.fst.snd.prodMk
      (measurable_fst.snd.prodMk measurable_snd))))

/-- All versions live on marked disk and geometry, before fields are retained.
No assertion is made on every record in the law of the branch. -/
structure SelectionData {ι : Type} {m : ℕ} (z : ℝ × ℝ) (c : ℝ)
    (pick : CornerPath → ι → ℝ≥0 × S07.Side)
    (lab : CornerPath → ι → Fin m → ℝ) (A : Set CornerPath) where
  event : Set CutSample
  event_meas : MeasurableSet event
  base : CutSample → ForkBase ι m
  base_meas : Measurable base
  index : CutSample → RawTuple ι
  index_meas : Measurable index
  input_eq : P474.forkInput z c A = geometryInput z c event
  seed_meas : AEMeasurable (forkSeed c pick lab) (P474.forkInput z c A)
  base_eq : ∀ᵐ w ∂P474.forkInput z c A,
    forkBase c pick lab w = base (S44.signedSample c w)
  fields_eq : ∀ᵐ w ∂P474.forkInput z c A,
    (forkSeed c pick lab w).2 = tupleFields c (index (S44.signedSample c w)) w
  negative : ∀ᵐ w ∂P474.forkInput z c A,
    tupleNegative c (index (S44.signedSample c w)) w

/-- A witness for the zero-mass case, including the empty index type. -/
theorem empty_selection {ι : Type} [Fintype ι] {m : ℕ} (z : ℝ × ℝ) (c : ℝ)
    (pick : CornerPath → ι → ℝ≥0 × S07.Side)
    (lab : CornerPath → ι → Fin m → ℝ) : Nonempty (SelectionData z c pick lab ∅) := by
  let k : RawTuple ι := ⟨fun i => (Fintype.equivFin ι i).val,
    Fin.val_injective.comp (Fintype.equivFin ι).injective⟩
  let b : ForkBase ι m :=
    ((0, S05.constantLengths 0), (fun _ => ((0, 0, 0), 0)), fun _ _ => 0)
  refine ⟨{
    event := ∅
    event_meas := MeasurableSet.empty
    base := fun _ => b
    base_meas := measurable_const
    index := fun _ => k
    index_meas := measurable_const
    input_eq := ?_
    seed_meas := ?_
    base_eq := ?_
    fields_eq := ?_
    negative := ?_ }⟩ <;> simp [P474.forkInput, geometryInput]

/-- A selection interface with no probability factorization in its conclusion. -/
def GeometricSelection : Prop :=
  S44.Q13_transport → S44.P5_3 →
  ∀ z ∈ F04.positiveQuadrant, ∀ c,
  ∀ (ι : Type) [Fintype ι] (m : ℕ) (pick : CornerPath → ι → ℝ≥0 × S07.Side)
    (lab : CornerPath → ι → Fin m → ℝ), Measurable pick → Measurable lab →
    (∀ v, Function.Injective (pick v)) → (∀ v i l, 0 < lab v i l ∧ lab v i l < 1) →
    ∀ A : Set CornerPath, MeasurableSet A →
      (∀ v ∈ A, ∀ i, IsJump v (pick v i) ∧ sideJump v (pick v i).2 (pick v i).1 < 0) →
      Nonempty (SelectionData z c pick lab A)

/-- Fixed injective tuples only. Joint a.e. measurability is supplied by the
caller; the obligation is integration over the independent marked parent. -/
def MarkedRawLaw : Prop :=
  S44.Q13_transport → RawNegativeLaw →
  ∀ z ∈ F04.positiveQuadrant, ∀ c,
  ∀ (ι : Type) [Fintype ι] (k : RawTuple ι) (B : Set CutSample), MeasurableSet B →
    AEMeasurable (fun w => (S44.signedSample c w, tupleFields c k w))
      (geometryInput z c B) →
    (∀ᵐ w ∂geometryInput z c B, tupleNegative c k w) →
    (geometryInput z c B).map (fun w => (S44.signedSample c w, tupleFields c k w)) =
      ((geometryInput z c B).map (S44.signedSample c)).prod (fieldsLaw c ι)

end CriticalFK.P979
