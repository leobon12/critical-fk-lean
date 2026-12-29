import CriticalFK.H23Defs
import CriticalFK.K15Clause

/-! K15: **the exploration of the pair of area one.** A surface of exact size is not built from the input law of `H18.RealizedExists`: its pair of fans has the law `H23.unitFans Φ`, of total area one,
which is singular to `P1637.coreLaw Φ`. So the clause of K13 for exact sizes is a second statement about the same construction. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.K15
open I01 S08 S48 P1637

/-- The input law of the pair of area one: the marked sphere is drawn by the kernel of P1699. -/
def unitBuilt {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} (Φ : FanSpace T Z) (h : IsFan Φ) (h0 : Φ.start = none)
    (κ : Kernel (LoopDisk × LoopDisk) (S08.CutRecord × ℝ)) : Measure SurfaceInput :=
  (H23.unitFans Φ ⊗ₘ P1699.embedK κ h h0).map fun s => (coreTree Φ s.1,s.2)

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

/-- OPEN STATEMENT, proved in `P1979.lean` from named steps of P1942 (the companion of `H18.RealizedExists` for total area one). The pair of fans comes together with ONE kernel for which the sphere of
area one has the exploration of K13. The older text `UnitRealizedExists` asked it for ALL record kernels, more than a construction gives. -/
def UnitRealizedSome : Prop :=
  ∃ (Ω Z : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (T : TreeSpace Ω)
    (Φ : FanSpace T Z) (h : IsFan Φ) (h0 : Φ.start = none) (κ : Kernel (LoopDisk × LoopDisk) (S08.CutRecord × ℝ)) (J : Measure CutRecord),
    IsDiskTree T ∧ IsKernelOf κ J ∧ K13.HasExploration (unitBuilt Φ h h0 κ)

end CriticalFK.K15
