import CriticalFK.P1868TidyLaw
import CriticalFK.K13Users
import CriticalFK.P1602Ring
import CriticalFK.P1602Moved
import CriticalFK.P1816Defs

/-! P1868: the definitions of the plans P1602 and P1759 which name the exploration, over `K13.Data` / `K13.IsExploration` in place of `P598.Slice` /
`P598.IsRealization`. What does not see sources, targets and the root point ρ stays: spots, levels, frames,
`FrameAlike`, `IsDirectionPool`, `FairDirections`, `SignedLocal`, `LocalPatterns`, `ShellCallers`, `IsNaming` (P1759), windows, `RootAlike`, `IsRootPools` (P1602).
From K13: `jointInput`, `IsJointPools`, `averaged`, `Knows`, `frameOf`, `KnowsIn`, each with ρ. `SliceAlike` and `IsEndpointPool` are those of K13 with one clause more: blue goes to blue.

NEW: every text speaks of a TIDY exploration (`P1868Tidy`, `exists_tidy`): callers of kind 1 have the constant chart at the pole. Without this the clause leaves
their charts free, and the texts on sources and lengths of all callers are false. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1868
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557 CriticalFK.P701 CriticalFK.S11 CriticalFK.P1602
open K13 (Data IsExploration)

/-! ### The two clauses which are being installed -/

/-- The clause of K13 stands in `IsSurface` (as `P1831.Installed`). After the exchange this is a projection. -/
def Installed : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → K13.HasExploration (I01.inputLaw x)

/-- The clause of P1816 stands in `IsSharedInput` (installed by K14). After the exchange this is a projection. -/
def SharedMixed : Prop := ∀ Λ : Measure SurfaceInput, I01.IsSharedInput Λ → P1816.MixedPair Λ

/-! ### Laws and pools (P1602) -/

/-- Input with added field, and its exploration with root point. -/
abbrev Full := FieldInput × Data

/-- Φ holds for the law of input and exploration, for every surface of random size and every TIDY exploration (`P1759.ForLaws`). -/
def ForLaws (Φ : Measure Full → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x →
    ∀ q, IsExploration q (I01.inputLaw x) → IsTidy q (I01.inputLaw x) → Φ (K13.jointInput x q)

/-- `P1602.RootPools` for the surfaces with the exact law (`P1816.MixedPair`). Proved: `P1817.rootPools_at`. -/
def RootPools : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → P1816.MixedPair (I01.inputLaw x) →
    ∃ ρ₀ ρ, IsRootPools x ρ₀ ρ

/-- `K13.SliceAlike`, and the blue side of the central loop is the image of the blue side. Why it is asked: ρ is uniform by the length on the BLUE side, and without it blue and red
could be exchanged between shell and prototype. Why a coupling has it: by `field` the base level of J' is fixed by the colours, and the colour is a fair coin. -/
def SliceAlike (c : GridCode) (i : ℕ) (w w' : Full) : Prop :=
  K13.SliceAlike c i w w' ∧ MovedCaller c (P598.caller w.2.1 (K13.rootCaller w.2.1 true)) (P598.caller w'.2.1 (K13.rootCaller w'.2.1 true))

/-- `P1602.IsRingPools`: pools for the whole exploration near the prototype ring and near separated shells. -/
structure IsRingPools {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (q : Kernel SurfaceInput Data)
    (κ₀ : Kernel Full Seeds) (κ : (s : Finset GridCode) → Kernel Full (s → Seeds)) : Prop where
  pool : K13.IsJointPools x q seedsLaw κ₀
  knows : K13.Knows x q protoWindow κ₀
  shells : ∀ s : Finset GridCode, Separated s → (∀ c ∈ s, Free c) →
    K13.IsJointPools x q (Measure.pi fun _ => seedsLaw) (κ s)
  moved : ∃ G : Set Full, (∀ᵐ w ∂K13.jointInput x q, w ∈ G) ∧
    ∀ s : Finset GridCode, Separated s → (∀ c ∈ s, Free c) → ∀ (c : s) (i : ℕ), (ringAt c).label = i →
      ∀ w ∈ G, ∀ w' ∈ G, SliceAlike c i w w' → (κ s w).map (fun p => p c) ≪ κ₀ w'

/-- `P1602.SamplePools`: pools for directions, sources, targets and root point, on top of ANY pools for the central loop. -/
def SamplePools : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x →
    ∀ q, IsExploration q (I01.inputLaw x) → IsTidy q (I01.inputLaw x) →
    ∀ ρ₀ ρ, IsRootPools x ρ₀ ρ → ∃ κ₀ κ, IsRingPools x q κ₀ κ

/-- `P1602.SharedSlices`: one coupling for one shell, two inputs with their explorations and one chart which serves both. -/
def SharedSlices : Prop :=
  ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (x₀ : RawSurfaceData Ω₀), IsSurface .free x₀ →
    ∀ q, IsExploration q (I01.inputLaw x₀) → IsTidy q (I01.inputLaw x₀) →
    ∀ (c : GridCode) (i : ℕ), Free c → (ringAt c).label = i →
    ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω) (y : RawSurfaceData Ω')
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
          ∃ c' b, SamePieces x y (shellShift c) ((ringAt c).radius : ℂ) protoBand protoWindow c' b
              (ptChart r.1.1,ptChart r.2.1) ∧ SameNames L N c' b (ptChart r.1.1,ptChart r.2.1)

/-- `P1602.PooledShells` for the surfaces with the exact law and the tidy explorations. -/
def PooledShells : Prop :=
  ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (x₀ : RawSurfaceData Ω₀), IsSurface .free x₀ → P1816.MixedPair (I01.inputLaw x₀) →
    ∀ q, IsExploration q (I01.inputLaw x₀) → IsTidy q (I01.inputLaw x₀) →
    ∃ (κ₀ : Kernel Full Seeds) (κ : (s : Finset GridCode) → Kernel FieldInput (s → Seeds)),
      K13.IsJointPools x₀ q seedsLaw κ₀ ∧ K13.Knows x₀ q protoWindow κ₀ ∧
      ∀ s : Finset GridCode, Separated s → (∀ c ∈ s, Free c) → IsMarkovKernel (κ s) ∧
        ((fieldInputLaw .marks x₀) ⊗ₘ κ s).map (fun v => (inputFields .marks v.1,v.2)) =
          ((fieldInputLaw .marks x₀).map (inputFields .marks)).prod (Measure.pi fun _ => seedsLaw) ∧
        ∀ (c : s) (i : ℕ), (ringAt c).label = i →
          ShellClause x₀ ((κ s).map fun p => p c) (K13.averaged q κ₀) c i

/-- `P1602.ChoiceFromKnows`: a pool which leaves finitely many classes of explorations gives the choice of a chart. -/
def ChoiceFromKnows : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders) (L : BlockLimits Ω),
    IsSurfaceBlocks .free x T F L →
    ∀ q, IsExploration q (I01.inputLaw x) →
    ∀ (K : Set ℂ) (U : Window), IsCompact K → K ⊆ (U : Set ℂ) → LeavesRoom U →
    ∀ κ, K13.IsJointPools x q seedsLaw κ → K13.Knows x q U κ →
      ∃ D : ChartChoice U, IsMarkovKernel D.library ∧ IsMarkovKernel D.choose ∧
        (∀ᵐ w ∂choiceLaw .marks x (K13.averaged q κ) D, ChoiceSucceeds .marks x K w) ∧
        ChoiceNeutral .marks x (K13.averaged q κ) D ∧ ChoiceFinite .marks x L (K13.averaged q κ) D

/-! ### Recipes for one spot (P1759) -/

/-- `K13.IsEndpointPool` with the comparison `SliceAlike` of this file: recipe for sources, targets and root point in one spot. -/
structure IsEndpointPool (Λ : Measure Full) (E : P1759.Spot → Kernel Full Seeds) [∀ a, IsMarkovKernel (E a)] : Prop where
  fresh : ∀ (I : Type) [Fintype I] (p : I → P1759.Spot), P1759.Apart p →
    (Λ ⊗ₘ P1759.piKernel fun i => E (p i)).map (fun r => (K13.frameOf r.1,r.2)) = (Λ.map K13.frameOf).prod (Measure.pi fun _ => seedsLaw)
  moved : ∃ G : Set Full, (∀ᵐ w ∂Λ, w ∈ G) ∧ ∀ (c : GridCode) (i : ℕ), Free c → (ringAt c).label = i →
    ∀ w ∈ G, ∀ w' ∈ G, SliceAlike c i w w' → E (.shell c) w ≪ E .proto w'
  shows : ∀ a : P1759.Spot, LeavesRoom a.win → ∀ (P : Type) [MeasurableSpace P] [StandardBorelSpace P] (κ : Kernel P1759.Frame P)
    [IsMarkovKernel κ], P1759.FrameKnown (Λ.map K13.frameOf) a.win κ →
      K13.KnowsIn Λ a.win ((κ.comap K13.frameOf K13.frameOf_measurable) ×ₖ E a)

/-- `P1759.EndpointPoolExists`: sources, targets and root point. -/
def EndpointPoolExists (Λ : Measure Full) : Prop :=
  ∃ (E : P1759.Spot → Kernel Full Seeds) (_ : ∀ a, IsMarkovKernel (E a)), IsEndpointPool Λ E

/-! ### What tidiness gives -/

section Tidy
variable {D : Data} (h : TidyBase D.1.1) {n : ℕ} (hn : Half n)
include h hn

theorem embed_half (z : ℂ) : (K13.quantum D.1 n).embed z = pole := by
  have e : (K13.quantum D.1 n).chart = blank := (h n hn).1
  unfold S11.QuantumChart.embed; rw [e]; rfl

/-- Sources and targets of a caller of kind 1 are the pole. -/
theorem source_half : S11.sourcePoint (P598.alone D.1) 0 n = pole := embed_half h hn _
theorem target_half (i : ℕ) : S11.targetPoint (P598.alone D.1) 0 n i = pole := embed_half h hn _

/-- They have no boundary length. -/
theorem rim_half (V : Window) : P1759.rimLength D.1.1 n V = 0 := by
  have e : ((P598.alone (P1759.idle D.1.1)).1.quantum 0 n).disk.2.2 = 0 := (h n hn).2
  unfold P1759.rimLength S11.localBoundaryMeasure
  rw [e]; simp

end Tidy

theorem pole_outside (V : Window) : pole ∉ onSphere V := by
  rintro ⟨z,-,hz⟩
  exact OnePoint.coe_ne_infty z hz

theorem shell_pole (c : GridCode) : shellSphere c pole = pole := rfl

/-- The exploration of almost every sample is tidy. -/
theorem joint_tidy_ae {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {q : Kernel SurfaceInput Data} [IsMarkovKernel q]
    [IsProbabilityMeasure (fieldInputLaw .marks x)] (hx : (fieldInputLaw .marks x).map Prod.fst = I01.inputLaw x)
    (h : IsTidy q (I01.inputLaw x)) : ∀ᵐ w ∂K13.jointInput x q, TidyBase w.2.1.1 := by
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable
    (ae_of_all _ fun u => rfl)
  unfold IsTidy at h
  rw [← hx, ← e] at h
  exact ae_of_ae_map (f := fun s : Full => (s.1.1,s.2)) (p := fun r => TidyBase r.2.1.1) (by fun_prop) h

end CriticalFK.P1868
