import CriticalFK.I01DefsActualUnits
import CriticalFK.I01DefsSharedInput
import CriticalFK.S14StatementsVectorRepaired

/-! Closed statements for Sections 7.5 and 7.6 on the actual maps (pp. 128--137):
Proposition 7.23, Theorem 7.24, Lemmas 7.26 and 7.27. "Full input" is the tree with
its embedding, the height and the auxiliary field; the local data are both fields on
an open window U around the compact set K, with their actual height. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- The law of the two fields on the window (or on the whole plane) is that of the
sphere in the chart g, p.128; the full input with the added field is a random variable.
from: SurfaceInputMeasurable, FieldCompanionExtension, ST2 (measurability of the
resampled state), S09.P5_18. -/
def FieldInputMeasurable : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
    ∀ g, g ≠ ReadChart.finite → IsProbabilityMeasure (surfaceLaw g x) ∧
      (surfaceLaw g x).map Prod.fst = x.primary.law ∧
      AEMeasurable (fieldInput x) (surfaceLaw g x) ∧
      AEMeasurable (inputFields g) (fieldInputLaw g x) ∧
      ∀ U : Window, StandardBorelSpace (S15.LocalPair U) ∧
        AEMeasurable (S16.localFields U ∘ inputFields g) (fieldInputLaw g x)

/-- P7.23, pp.129--134, with the pools of L7.22 (S14.P7_23, S14.L7_22), for finitely many
disjoint patches at once. There are private source pools, independent of each other and of
the fields on the whole plane, and for each patch a library such that almost every full
input has a successful chart around K whose local signature lies in ONE finite list; the
list is a Borel function of the local fields, the pool of the patch and the library. The marks of the chart
have a density with respect to neutral marks. The signature holds the type of block
(hence lattice and residue class), its values S_b with the gluing shifts, the entry
modes, the actual continuations and the places of all refined pieces; not the code of the
whole chart, whose exterior addresses are unbounded given the local data. No cost, unit or
payload occurs in the conclusion. Only in the chart `marks`: the frame of the chart `sphere` may look at the sources of the
tree, then no pool is uniform given the fields. The word "finitely many over countably many copies" is
the finite list: conditionally independent copies can be put into the library.
The steps (a), (b), (c), (e), (f) of the proof are the patterns P7_23a_repaired to
P7_23f_repaired of S14StatementsMatchingRepaired, for this choice of a chart.
from: S11.P6_11, S11.P6_14, S11.C6_15, S11.U6_sourcePools_geometric, S09.C5_13, S07.P5_3,
S14.P7_23d, S14.PositiveJumpClock, S14.FiniteExactOffsets, S14.SourcePoolMarginals,
L7_6_retention_actual, L7_11, L7_12, FiniteChartCompilation, ChartsFromInput,
FieldInputMeasurable.
`IsSurface` fixes it only up to null sets. -/
def P7_23_actual : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders)
    (L : BlockLimits Ω), IsSurfaceBlocks .free x T F L → P1816.MixedPair (inputLaw x) →
    ∀ (n : ℕ) (K : Fin n → Set ℂ) (U : Fin n → Window), IsPatches K U →
      ∃ κ : Kernel FieldInput (Fin n → Seeds), IsSourcePools .marks x κ ∧ ∀ i,
      ∃ D : ChartChoice (U i), IsMarkovKernel D.library ∧ IsMarkovKernel D.choose ∧
        (∀ᵐ w ∂choiceLaw .marks x (patchPool κ i) D, ChoiceSucceeds .marks x (K i) w) ∧
        ChoiceNeutral .marks x (patchPool κ i) D ∧ ChoiceFinite .marks x L (patchPool κ i) D

/-- T7.24, pp.134--135 (S14.T7_24_repaired), with common pools for disjoint patches. Given
the local fields and the pool of a patch, the vector of the conditional profile laws given
the full input, over all cost units a at once, has finite support; one measurable tag names
the atom. Only in the chart `marks`, as P7.23. from: P7_23_actual,
L7_20_kernels_actual, L7_20_readout_actual, SurfaceBlockExtractionExists,
FieldInputMeasurable, S14.KernelVectorBorel, S14.MeasurableFiniteAtoms.
`IsSurface` fixes it only up to null sets. -/
def T7_24_actual : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits),
    IsSurface .free x → T.Positive → HasSurfaceLimits x T → P1816.MixedPair (inputLaw x) →
    ∀ (n : ℕ) (K : Fin n → Set ℂ) (U : Fin n → Window), IsPatches K U →
      ∃ κ : Kernel FieldInput (Fin n → Seeds), IsSourcePools .marks x κ ∧ ∀ i,
        S14.T7_24_repaired (pooledExperiment .marks x T (K i) (U i) (patchPool κ i))

/-- L7.26, pp.136--137 (S14.L7_26_transport, S14.L7_26_kernels). Two surfaces, each of
random size or with exactly n edges, on scales of ratio r and with the same cost units.
Every coupling P of their fields, with equal auxiliary fields and with real fields that
differ by a smooth change which is the constant −log r on U, lifts to a coupling of the
full inputs under which the profile laws in K agree. Loops and marks are shared where
possible and the sources outside the retained blocks are chosen with a density, hence
only absolute continuity of the two inputs; r=1 is the case of equal fields on U. Every input over the fields of P is
reached. Only in the chart `marks`: the marked sphere alone does not fix the law of the colours.
from: E7_2_embedded_actual, L7_20_kernels_actual, L7_21_kernels_actual, S14.L7_26a,
S14.BoundaryRemeasure, S14.WeightedJumpClock, S08.P5_9, S09.P5_18, P7_23_actual (choice
of finitely many sources), L7_11, SurfaceBlockExtractionExists. -/
def L7_26_actual : Prop :=
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (T : CostUnits) (r : ℝ),
    IsSurface κ x → IsSurface κ' y → T.Positive → HasSurfaceLimits x T → HasSurfaceLimits y T →
    0 < r → Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 r) →
    ∀ (K : Set ℂ) (U : Window), IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ P : Measure ((PlaneField × S10.AuxiliaryField) × (PlaneField × S10.AuxiliaryField)),
      IsProbabilityMeasure P →
      P.map Prod.fst ≪ (fieldInputLaw .marks x).map (inputFields .marks) →
      P.map Prod.snd ≪ (fieldInputLaw .marks y).map (inputFields .marks) →
      (∀ᵐ p ∂P, p.1.2 = p.2.2 ∧
        ∃ f, IsWeylChange U (-Real.log r) f ∧ p.2.1 = p.1.1 + regular ⊤ f) →
      ∃ Q : Measure (FieldInput × FieldInput),
        Q.map (fun q => (inputFields .marks q.1,inputFields .marks q.2)) = P ∧
        Q.map Prod.fst ≪ fieldInputLaw .marks x ∧ Q.map Prod.snd ≪ fieldInputLaw .marks y ∧
        ((fieldInputLaw .marks x).map (inputFields .marks) ≪ P.map Prod.fst → fieldInputLaw .marks x ≪ Q.map Prod.fst) ∧
        ((fieldInputLaw .marks y).map (inputFields .marks) ≪ P.map Prod.snd → fieldInputLaw .marks y ≪ Q.map Prod.snd) ∧
        ∀ᵐ q ∂Q, ∀ a, (profileExperiment .marks x T K U).fullKernel a q.1 =
          (profileExperiment .marks y T K U).fullKernel a q.2

/-- L7.27, p.137 (S14.L7_27_local; for the chart `marks` also S14.L7_27_marked). An
almost sure statement on the local fields and the vector of profile laws in K passes
from the maps of random size to the maps with exactly n edges on the same scales, when
U leaves room for a change of the field. The event {area = 1} is not used. Only in the
chart `marks`, with the three typical points at 0, 1, ∞. from: L7_26_actual with r = 1,
S14.L7_27a, S14.L7_27b, S14.L7_27_refresh, ST2 (field of the area-one sphere), S09.P5_18. -/
def L7_27_actual : Prop :=
  ∀ (n : ℕ → ℕ) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (T : CostUnits), IsSurface .free x → IsSurface (.unit n) y →
    T.Positive → HasSurfaceLimits x T → HasSurfaceLimits y T → x.primary.scale = y.primary.scale →
    ∀ (K : Set ℂ) (U : Window), IsCompact K → K ⊆ (U : Set ℂ) →
      LeavesRoom U →
      let D := profileExperiment .marks x T K U
      let D' := profileExperiment .marks y T K U
      ∀ E : Set (S15.LocalPair U × S14.KernelVector ℕ (fun _ => LocalProfiles)), MeasurableSet E →
        (∀ᵐ v ∂D.inputLaw, (D.localData v,D.vector v) ∈ E) →
        ∀ᵐ v ∂D'.inputLaw, (D'.localData v,D'.vector v) ∈ E

/-- T7.24 for the maps with exactly n edges, pp.135--137. Given the local fields and a
pool the kernel vector of the exactly sized map is one of finitely many. The atoms are
those of the maps of random size, so one catalogue serves both. Only in the chart `marks`, as L7.27. from: T7_24_actual,
L7_27_actual with L7_26_actual for the inputs with pools.
`IsSurface` fixes it only up to null sets. It is asked for x, the maps of random size. -/
def T7_24_unit_actual : Prop :=
  ∀ (n : ℕ → ℕ) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (T : CostUnits), IsSurface .free x → IsSurface (.unit n) y →
    T.Positive → HasSurfaceLimits x T → HasSurfaceLimits y T → x.primary.scale = y.primary.scale →
    P1816.MixedPair (inputLaw x) →
    ∀ (m : ℕ) (K : Fin m → Set ℂ) (U : Fin m → Window), IsPatches K U →
      ∃ κ κ' : Kernel FieldInput (Fin m → Seeds), IsSourcePools .marks x κ ∧ IsSourcePools .marks y κ' ∧ ∀ i,
      let E := pooledExperiment .marks x T (K i) (U i) (patchPool κ i)
      let E' := pooledExperiment .marks y T (K i) (U i) (patchPool κ' i)
      ∃ C : S14.AtomCatalogue (S15.LocalPair (U i) × Seeds)
          (S14.KernelVector ℕ (fun _ => LocalProfiles)), C.IsMeasurable ∧
        (∀ᵐ v ∂E.inputLaw, ∃ i < C.count (E.localData v),
          E.vector v = C.value (E.localData v) i) ∧
        ∀ᵐ v ∂E'.inputLaw, ∃ i < C.count (E'.localData v),
          E'.vector v = C.value (E'.localData v) i

end CriticalFK.I01
