import CriticalFK.P1602Frame
import CriticalFK.P701Gaps
import CriticalFK.P598Glue

/-! P1602: the inputs of the catalogue of `P557.ShellCatalogue`. `PooledShells` is cut into three pieces in `P1602Ring.lean`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1602
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557 CriticalFK.P701

/-- The ring 1/2 < |w - 10| < 3 at its place. -/
def protoWindow : Window :=
  ⟨{w : ℂ | 1/2 < ‖w - 10‖ ∧ ‖w - 10‖ < 3},
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)⟩

/-- Same law of the embedded input. -/
def SameInput {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') : Prop :=
  y.primary.law.map (surfaceInput y) = x.primary.law.map (surfaceInput x)

/-- The similarity w ↦ centre + r (w - 10) of the shell c. -/
abbrev shellShift (c : GridCode) : ℂ := (ringAt c).center - (ringAt c).radius * 10

/-- The tree of a surface with its places is an exploration of Section 6, chart `marks`. -/
def Realization : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders) (L : BlockLimits Ω),
    IsSurfaceBlocks .free x T F L → ∃ q, P598.IsRealization .marks (x.primary.law.map (surfaceInput x)) q

/-- P7.23 for shells, chart `marks`: the private pool of a shell is seen from the prototype as a pool there, up to null sets, and
the third mark stays red. -/
def PooledShells : Prop :=
  ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (x₀ : RawSurfaceData Ω₀), IsSurface .free x₀ → P1816.MixedPair (I01.inputLaw x₀) →
    ∀ q : Kernel SurfaceInput P598.Slice, P598.IsRealization .marks (x₀.primary.law.map (surfaceInput x₀)) q →
    ∃ (κ₀ : Kernel (FieldInput × P598.Slice) Seeds) (κ : (s : Finset GridCode) → Kernel FieldInput (s → Seeds)),
      P598.IsJointPools .marks x₀ q seedsLaw κ₀ ∧ P598.Knows .marks x₀ q protoWindow κ₀ ∧
      ∀ s : Finset GridCode, Separated s → (∀ c ∈ s, Free c) → IsMarkovKernel (κ s) ∧
        ((fieldInputLaw .marks x₀) ⊗ₘ κ s).map (fun v => (inputFields .marks v.1,v.2)) =
          ((fieldInputLaw .marks x₀).map (inputFields .marks)).prod (Measure.pi fun _ => seedsLaw) ∧
        ∀ (c : s) (i : ℕ), (ringAt c).label = i →
          ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω) (y : RawSurfaceData Ω')
            (T T' : CostUnits) (F F' : LocalReaders) (L : BlockLimits Ω) (N : BlockLimits Ω'),
            IsSurfaceBlocks .free x T F L → IsSurfaceBlocks .free y T' F' N → SameInput x₀ x → SameInput x₀ y →
            (∀ j, y.primary.scale j = x.primary.scale j / 2 ^ i) →
            ∃ Λ : Measure ((Pt Ω × Pt Ω') × Seeds), IsProbabilityMeasure Λ ∧
              Λ.map (fun r => r.1.1) ≪ ptLaw x ∧ Λ.map (fun r => r.1.2) ≪ ptLaw y ∧
              (fieldInputLaw .marks x₀ ⊗ₘ (κ s).map fun p => p c) ≪ Λ.map (fun r => (ptInput x r.1.1,r.2)) ∧
              Λ.map (fun r => (ptInput y r.1.2,r.2)) ≪ fieldInputLaw .marks x₀ ⊗ₘ P598.averaged q κ₀ ∧
              ∀ᵐ r ∂Λ, S16.localFields protoWindow (ptFields y r.1.2) =
                  S16.localFields protoWindow
                    (zoomFields (shellShift c) ((ringAt c).radius : ℂ) (i * Real.log 2) (ptFields x r.1.1)) ∧
                (onRed (ptInput x r.1.1) → onRed (ptInput y r.1.2)) ∧
                ∃ c' b, SamePieces x y (shellShift c) ((ringAt c).radius : ℂ) protoBand protoWindow c' b
                    (ptChart r.1.1,ptChart r.1.2) ∧
                  SameNames L N c' b (ptChart r.1.1,ptChart r.1.2)

/-- P7.23 for GIVEN pools: a pool which leaves finitely many classes of explorations gives the choice of a chart. -/
def ChoiceFromKnows : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders) (L : BlockLimits Ω),
    IsSurfaceBlocks .free x T F L →
    ∀ q, P598.IsRealization .marks (x.primary.law.map (surfaceInput x)) q →
    ∀ (K : Set ℂ) (U : Window), IsCompact K → K ⊆ (U : Set ℂ) → LeavesRoom U →
    ∀ κ, P598.IsJointPools .marks x q seedsLaw κ → P598.Knows .marks x q U κ →
      ∃ D : ChartChoice U, IsMarkovKernel D.library ∧ IsMarkovKernel D.choose ∧
        (∀ᵐ w ∂choiceLaw .marks x (P598.averaged q κ) D, ChoiceSucceeds .marks x K w) ∧
        ChoiceNeutral .marks x (P598.averaged q κ) D ∧ ChoiceFinite .marks x L (P598.averaged q κ) D

end CriticalFK.P1602
