import CriticalFK.P1868Defs
import CriticalFK.P1622Defs

/-! P1899: the repaired text of `P1868.Gap7`. A coupling of the SAMPLES over a coupling of their fields need not exist when the sample
spaces are arbitrary, so they are standard Borel here. `P1899Pools`, `P1899Shell`, `P1899Main`, `P1899Use`: the repaired text is enough for `P557.Gap4`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1899
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557 CriticalFK.P701 CriticalFK.S11
open CriticalFK.P1602 hiding Full SliceAlike SharedSlices PooledShells
open K13 (Data IsExploration)
open P1868 (Full IsTidy SliceAlike SharedSlices)

/-- `P1602.ShellClause` for standard Borel sample spaces and a normal code. -/
def StandardClause {Ω₀ : Type} [MeasurableSpace Ω₀] (x₀ : RawSurfaceData Ω₀) (k : Kernel FieldInput Seeds)
    (k₀ : Kernel FieldInput Seeds) (c : S15.GridCode) (i : ℕ) : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω] [StandardBorelSpace Ω'] (x : RawSurfaceData Ω) (y : RawSurfaceData Ω')
    (T T' : CostUnits) (F F' : LocalReaders) (L : BlockLimits Ω) (N : BlockLimits Ω'),
    IsSurfaceBlocks .free x T F L → IsSurfaceBlocks .free y T' F' N → SameInput x₀ x → SameInput x₀ y →
    (∀ j, y.primary.scale j = x.primary.scale j / 2 ^ i) →
    ∃ Λ : Measure ((Pt Ω × Pt Ω') × Seeds), IsProbabilityMeasure Λ ∧
      Λ.map (fun r => r.1.1) ≪ ptLaw x ∧ Λ.map (fun r => r.1.2) ≪ ptLaw y ∧
      (fieldInputLaw .marks x₀ ⊗ₘ k) ≪ Λ.map (fun r => (ptInput x r.1.1,r.2)) ∧
      Λ.map (fun r => (ptInput y r.1.2,r.2)) ≪ fieldInputLaw .marks x₀ ⊗ₘ k₀ ∧
      ∀ᵐ r ∂Λ, S16.localFields protoWindow (ptFields y r.1.2) =
          S16.localFields protoWindow
            (zoomFields (shellShift c) ((ringAt c).radius : ℂ) (i * Real.log 2) (ptFields x r.1.1)) ∧
        (onRed (ptInput x r.1.1) → onRed (ptInput y r.1.2)) ∧
        ∃ c' b, P1629.Normal c' ∧ SamePieces x y (shellShift c) ((ringAt c).radius : ℂ) protoBand protoWindow c' b
            (ptChart r.1.1,ptChart r.1.2) ∧
          SameNames L N c' b (ptChart r.1.1,ptChart r.1.2)

/-- **`P1868.SharedSlices`, repaired**: the two sample spaces are standard Borel, and the common code is normal. -/
def StandardSlices : Prop :=
  ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (x₀ : RawSurfaceData Ω₀), IsSurface .free x₀ →
    ∀ q, IsExploration q (I01.inputLaw x₀) → IsTidy q (I01.inputLaw x₀) →
    ∀ (c : GridCode) (i : ℕ), Free c → (ringAt c).label = i →
    ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω] [StandardBorelSpace Ω'] (x : RawSurfaceData Ω) (y : RawSurfaceData Ω')
      (T T' : CostUnits) (F F' : LocalReaders) (L : BlockLimits Ω) (N : BlockLimits Ω'),
      IsSurfaceBlocks .free x T F L → IsSurfaceBlocks .free y T' F' N → SameInput x₀ x → SameInput x₀ y →
      (∀ j, y.primary.scale j = x.primary.scale j / 2 ^ i) →
      ∃ Λ : Measure ((Pt Ω × Data) × (Pt Ω' × Data)), IsProbabilityMeasure Λ ∧
        Λ.map (fun r => r.1.1) ≪ ptLaw x ∧ Λ.map (fun r => r.2.1) ≪ ptLaw y ∧
        K13.jointInput x₀ q ≪ Λ.map (fun r => (ptInput x r.1.1,r.1.2)) ∧
        Λ.map (fun r => (ptInput x r.1.1,r.1.2)) ≪ K13.jointInput x₀ q ∧
        Λ.map (fun r => (ptInput y r.2.1,r.2.2)) ≪ K13.jointInput x₀ q ∧
        ∀ᵐ r ∂Λ, SliceAlike c i (ptInput x r.1.1,r.1.2) (ptInput y r.2.1,r.2.2) ∧
          (onRed (ptInput x r.1.1) → onRed (ptInput y r.2.1)) ∧
          ∃ c' b, P1629.Normal c' ∧ SamePieces x y (shellShift c) ((ringAt c).radius : ℂ) protoBand protoWindow c' b
              (ptChart r.1.1,ptChart r.2.1) ∧ SameNames L N c' b (ptChart r.1.1,ptChart r.2.1)

/-- `P1868.PooledShells` with the clause for standard Borel sample spaces. -/
def StandardPools : Prop :=
  ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (x₀ : RawSurfaceData Ω₀), IsSurface .free x₀ → P1816.MixedPair (I01.inputLaw x₀) →
    ∀ q, IsExploration q (I01.inputLaw x₀) → IsTidy q (I01.inputLaw x₀) →
    ∃ (κ₀ : Kernel Full Seeds) (κ : (s : Finset GridCode) → Kernel FieldInput (s → Seeds)),
      K13.IsJointPools x₀ q seedsLaw κ₀ ∧ K13.Knows x₀ q protoWindow κ₀ ∧
      ∀ s : Finset GridCode, Separated s → (∀ c ∈ s, Free c) → IsMarkovKernel (κ s) ∧
        ((fieldInputLaw .marks x₀) ⊗ₘ κ s).map (fun v => (inputFields .marks v.1,v.2)) =
          ((fieldInputLaw .marks x₀).map (inputFields .marks)).prod (Measure.pi fun _ => seedsLaw) ∧
        ∀ (c : s) (i : ℕ), (ringAt c).label = i →
          StandardClause x₀ ((κ s).map fun p => p c) (K13.averaged q κ₀) c i

end CriticalFK.P1899
