import CriticalFK.P1098Outline

/-! Interfaces separating one ordinary chord, composition with the complete
random record, and transport to a deterministic parent chart. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1098
open P1020 S10

/-- The ordinary `(0,2λ)` field, with its discarded side revealed. The
mean is a distribution on the WHOLE half-plane. Its restriction to the
surviving side is the constant `2λ`. All geometry is on the carrier. -/
structure OrdinarySide where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  standard : StandardBorelSpace Ω
  P : Measure Ω
  probability : IsProbabilityMeasure P
  h : Ω → HField
  law_h : P.map h = gffLaw hWin (P25.two 0 (2 * heightGap))
  record : MeasurableSpace Ω
  W : Ω → Window
  g : Ω → HField
  full : P801.FullRecord (mΩ := mΩ) record P hWin h g W
  sub : ∀ ω, W ω ≤ hWin
  connected : ∀ᵐ ω ∂P, IsConnected (points (W ω))
  simply_connected : ∀ᵐ ω ∂P, IsSimplyConnected (points (W ω))
  mean : ∀ᵐ ω ∂P, ∀ φ : HTest, tsupport φ ⊆ points (W ω) →
    g ω φ = ∫ z, (2 * heightGap) * φ z
  ray : ∀ᵐ ω ∂P,
    {z : ℂ | z.im = 0 ∧ 0 < z.re} ⊆ closure (points (W ω))

attribute [instance] OrdinarySide.mΩ OrdinarySide.standard OrdinarySide.probability

/-- An extension preserves the original sample and its unconditioned law.
It need not make the original, possibly nonstandard, carrier standard. -/
structure Extension (D : DiskSample) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  P : Measure Ω
  probability : IsProbabilityMeasure P
  π : Ω → D.Ω
  measurable_π : Measurable π
  law_π : P.map π = D.P

attribute [instance] Extension.mΩ Extension.probability

def Extension.disk {D : DiskSample} (E : Extension D) : DiskSample where
  Ω := E.Ω
  P := E.P
  probability := E.probability
  U := D.U
  bounded := D.bounded
  c := D.c
  h := fun ω => D.h (E.π ω)
  measurable_h := D.measurable_h.comp E.measurable_π
  law_h := by
    calc
      E.P.map (fun ω => D.h (E.π ω)) = (E.P.map E.π).map D.h :=
        (Measure.map_map D.measurable_h E.measurable_π).symm
      _ = gffLaw D.U (fun _ => D.c) := by rw [E.law_π, D.law_h]

/-- The identity extension is a compiled witness on every original carrier. -/
def Extension.id (D : DiskSample) : Extension D where
  Ω := D.Ω
  P := D.P
  probability := D.probability
  π := fun ω => ω
  measurable_π := measurable_id
  law_π := Measure.map_id

/-- The physical surviving domain before choosing a fixed parent chart.
The full Gaussian identity applies on failure too; there the entire field
is revealed and `W` is empty. -/
structure PlanarSide (D : DiskSample) where
  record : MeasurableSpace D.Ω
  G : Set D.Ω
  W : D.Ω → Window
  g : D.Ω → Fld D.U
  v : D.Ω → ℂ → ℝ
  σ : ℝ
  sign : σ = 1 ∨ σ = -1
  full : P801.FullRecord (mΩ := D.mΩ) record D.P D.U D.h g W
  success : MeasurableSet[record] G
  sub : ∀ ω, W ω ≤ D.U
  dead : ∀ ω, ω ∉ G → W ω = ⊥
  mean : ∀ᵐ ω ∂D.P,
    Harmonic (points (W ω)) (v ω) ∧
    ∀ φ : Test D.U, tsupport φ ⊆ points (W ω) →
      g ω φ = ∫ z, v ω z * φ z
  cells : ∀ᵐ ω ∂D.P, ∀ y ∈ points (W ω),
    IsSimplyConnected (connectedComponentIn (points (W ω)) y)
  connected : ∀ᵐ ω ∂D.P, ω ∈ G → IsConnected (points (W ω))
  bound : ∀ᵐ ω ∂D.P, ω ∈ G → ∀ y ∈ points (W ω),
    2 * heightGap ≤ σ * (v ω y - D.c)
  endpoint : ∀ᵐ ω ∂D.P, ω ∈ G →
    (closure (pt '' points (W ω)) ∩ frontier (onSphere D.U)).Nonempty

theorem Extension.positive_success {D : DiskSample} (E : Extension D)
    (S : StepRecord D) (N : PlanarSide E.disk)
    (hN : N.G = E.π ⁻¹' S.G) (hS : 0 < D.P S.G) : 0 < E.disk.P N.G := by
  change 0 < E.P N.G
  rw [hN, ← Measure.map_apply E.measurable_π (S.full.le _ S.full.success), E.law_π]
  exact hS

#print axioms Extension.disk
#print axioms Extension.positive_success
end CriticalFK.P1098
