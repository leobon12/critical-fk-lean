import CriticalFK.H23Defs
import CriticalFK.K13Tests
import CriticalFK.P1854Facts

/-! `UnitRealizedSome`: the repaired text.
`Scene.unit`: the scene of P1854 with the common length for which the total area is one. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1979
open I01 S08 S48 P1637

/-- The input law of the pair of area one: the marked sphere is drawn by the kernel of P1699. -/
def unitBuilt {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} (Φ : FanSpace T Z) (h : IsFan Φ) (h0 : Φ.start = none)
    (κ : Kernel (LoopDisk × LoopDisk) (S08.CutRecord × ℝ)) : Measure SurfaceInput :=
  (H23.unitFans Φ ⊗ₘ P1699.embedK κ h h0).map fun s => (coreTree Φ s.1,s.2)

/-- OPEN STATEMENT (the companion of `H18.RealizedExists` for total area one; same construction, plan P1854). There is a pair of fans for which the sphere of area one, welded from the two root disks by
the kernel of P1699, has the exploration of K13. `unitFans Φ` is `coreLaw Φ` conditioned on total area one (density `H23.unitWeight` for the two disks, the height is then a function of them), so
for the construction of P1854, where field, loops and fans are read from one sample, the four clauses go over by disintegration of the height. -/
def UnitRealizedExists : Prop :=
  ∃ (Ω Z : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (T : TreeSpace Ω)
    (Φ : FanSpace T Z) (h : IsFan Φ) (h0 : Φ.start = none), IsDiskTree T ∧ ∀ κ, H23.IsRecordKernel κ → K13.HasExploration (unitBuilt Φ h h0 κ)

/-! ### The repaired text -/

/-- κ is the kernel of the records J. All conclusions of `P1699.records` for J, and the equation for κ: what `P1906.side_bare` uses. -/
structure IsKernelOf (κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)) (J : Measure CutRecord) : Prop where
  markov : IsMarkovKernel κ
  sigma : SigmaFinite J
  palm : J.map Prod.fst = criticalDecoratedPalm
  pairs : J.map P495.recordPair = P1699.pairsLaw
  good : ∀ᵐ r ∂J, P1699.PalmGood r.1 ∧ P495.RecordGood r
  moved : (J ⊗ₘ P1699.freeMarks).map (fun x => P623.movedPalm x.1.1 x.2) = criticalDecoratedPalm
  good' : ∀ᵐ x ∂J ⊗ₘ P1699.freeMarks, P495.RecordGood (P782.moveRecord x)
  draw : P1699.twoDisks ⊗ₘ κ = ((J.prod P494.unif).withDensity P1816.dens).map fun x => (P1699.diskPair x, x)

theorem IsKernelOf.record {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} {J : Measure CutRecord} (h : IsKernelOf κ J) : H23.IsRecordKernel κ :=
  ⟨h.markov, J, h.sigma, h.palm, h.pairs, h.good, h.moved, h.draw⟩

/-- **The repaired text**: the pair of fans comes together with ONE kernel for which the sphere of area one has the exploration. -/
def UnitRealizedSome : Prop :=
  ∃ (Ω Z : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (T : TreeSpace Ω)
    (Φ : FanSpace T Z) (h : IsFan Φ) (h0 : Φ.start = none) (κ : Kernel (LoopDisk × LoopDisk) (S08.CutRecord × ℝ)) (J : Measure CutRecord),
    IsDiskTree T ∧ IsKernelOf κ J ∧ K13.HasExploration (unitBuilt Φ h h0 κ)

/-- The embedding of `P1854.Gap3` is the kernel of P1699 for some records: `P1854.Gap3` with this link (`P1942.Gap3_plan` constructs K in this way). -/
def SidesRecord : Prop := ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z)
  (ζ : Z → P1854.Seed) (w : P1854.IsWorld Φ ζ), ∃ (κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)) (J : Measure CutRecord), IsKernelOf κ J ∧
    ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (μ : Measure Y) (q : Y → Core Z) (E : Y → EmbeddedPart) (S : Y → P1854.Scene),
      P1854.IsReading Φ ζ (P1699.embedK κ w.fan w.start) μ q E S

/-! ### The scene of area one -/

open P1854 (Scene)

/-- The scene with the common length s: only the height moves with it. -/
def resize (s : ℝ) (S : Scene) : Scene := (((S.face.1,S.face.2 + (Real.log s - Real.log S.len)),S.field,S.wall),(s,S.germ,S.side))
/-- The length for which the two root disks have total area one. -/
def unitLen (S : Scene) : ℝ := 1 / Real.sqrt (((S.germ false).1.1.2.1 univ : ℝ) + ((S.germ true).1.1.2.1 univ : ℝ))
def unit (S : Scene) : Scene := resize (unitLen S) S
/-- `H23.unitWeight`, read from the scene. -/
def weight (S : Scene) : ℝ≥0∞ := ENNReal.ofReal (unitLen S * Real.exp (-unitLen S - 1 / unitLen S))

/-- The pair of fans with the length for total area one. -/
def unitCore {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} (Φ : FanSpace T Z) (q : Core Z) : Core Z :=
  (q.1,P494.scaleOf (P1699.rootsOf Φ q),q.2.2)
/-- The embedded part with the height moved by c. -/
def lift (c : ℝ) (E : EmbeddedPart) : EmbeddedPart := ((E.1.1,E.1.2 + c),E.2)

end CriticalFK.P1979
