import CriticalFK.S09StatementsAssembly
import CriticalFK.S09StatementsBoundary
import CriticalFK.S09Checks

/-! S09 statement ledger and logical assemblies. Every numbered result has
a glue theorem. None proves an analytic, stochastic or topological obligation
by an admission; all premises are the named proposition-valued steps. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S09

theorem L5_12_of (fresh : L5_12_fresh) (transfer : U5_12b) : L5_12 :=
  ⟨fresh, transfer⟩

theorem C5_13_of (cover : FiniteContactCover) : C5_13 := by
  intro D b hb hp t post z ht ht0
  obtain ⟨K, hK⟩ := cover D b hb hp t post z ht ht0
  exact K.finite_toSet.subset hK

theorem L5_14_of (spatial : L5_14_spatial) (terminal : U5_14c) : L5_14 :=
  ⟨spatial, terminal⟩

theorem L5_15_of (recover : SphereRecovery) (select : HomeomorphismSelection) : L5_15 := by
  intro X _ Y _ hY hX G hG hdense hlift
  apply select X Y G
  · intro n
    obtain ⟨e⟩ := hX n
    obtain ⟨f⟩ := hY
    exact ⟨e.trans f.symm⟩
  · exact recover X Y hY hX G hG hdense hlift

theorem P5_16_of (maps : U5_16b) (joins : E5_3) (uniform : LiftEquivalence)
    (nearby : L5_15) (promote : PlacementPromotion) (sphere : TargetSphereTopology)
    (loops : U5_16c) : P5_16 := by
  intro x p hp
  obtain ⟨hcont, _, hdense, _, _⟩ := maps x p hp
  have hX : ∀ n, F06.IsTopSphere (Source (x n)) := by
    intro n
    obtain ⟨e, _, _⟩ := hp.2.2.2.2.1 n
    exact ⟨e.trans (Classical.choice sphere)⟩
  have hlift : F06.UniformLifts (comparisonMaps p) :=
    (uniform (fun n => Source (x n)) ST3.Sphere (comparisonMaps p)).mp (joins x p hp)
  obtain ⟨H, hH⟩ := nearby (fun n => Source (x n)) ST3.Sphere sphere hX
    (comparisonMaps p) hcont hdense hlift
  obtain ⟨K, hpos, hnear, hmesh, hspatial⟩ := promote x p hp H hH
  refine ⟨K, hpos, hnear, hmesh, hspatial, ?_⟩
  intro y G hG r hr
  obtain ⟨htour, hinj, hfixed, hsmall, hnonneg, herr, hcontain, hcapture⟩ := hr
  have hraw := loops.1 x y G r.tour r.matchLoop r.cell r.address r.error
    htour hinj hfixed hsmall hnonneg herr hcontain hcapture
  apply loops.2 x y G K hraw
  have heq : (fun n a => G n a) = comparisonMaps p :=
    funext (fun n => funext (hG n))
  simpa only [heq] using hnear

theorem P5_17_of (masses : U5_17a) (area : WeakAreaTransfer)
    (joint : JointAreaConvergence) : P5_17 := ⟨masses, area, joint⟩

theorem P5_18_of (kernels : ExactVolumeKernelTransfer)
    (geometry : FixedSizeMarkedComparison) (allTests : CountableObservationTransfer) :
    P5_18 := ⟨kernels, geometry, allTests⟩

theorem C5_19_of (marked : P5_18) (unmark : CountingExhaustion) : C5_19 :=
  unmark marked.2.1

#print axioms boundaryLabel_constant
#print axioms reservoir_dirac
#print axioms firstAccept_sound
#print axioms L5_12_of
#print axioms C5_13_of
#print axioms L5_14_of
#print axioms L5_15_of
#print axioms P5_16_of
#print axioms P5_17_of
#print axioms P5_18_of
#print axioms C5_19_of

end CriticalFK.S09
