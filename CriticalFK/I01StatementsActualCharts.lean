import CriticalFK.I01DefsActualCharts
import CriticalFK.I01DefsSurface
import CriticalFK.S13

/-! Closed statements 7.15 to 7.17 on the actual charts of a common extraction.
The records of S13 are `chartExperiment`; no law or reader is a parameter. The
family F of local readings is arbitrary, so the product rule holds for passage
costs and extremal lengths too. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- L7.15 volumes, pp.122--123 (S13.L7_15_volume). The area of a caller is the sum
over its fresh pieces, for all callers on one event. from: S09.P5_17,
S12.L7_2_mesh_exact, FiniteFanRealization, PrimaryLabels (its node limits). -/
def L7_15_volume_actual : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsPrimaryExtraction p →
    S13.L7_15_volume p.law (fun ω a => (p.limit ω).area (addressAt a))
      (fun ω a k => (p.limit ω).area (childAddress (addressAt a) k))
      (fun ω a => (p.limit ω).area (addressAt a) -
        ∑' k, (p.limit ω).area (childAddress (addressAt a) k))

/-- L7.15 birth keys, p.122 (S13.L7_15_birth_keys), a finite statement. Whether a
complete caller starts at an address, and with which key, is decided before its
seeds are read; two different births never share a key. from:
FiniteFanRealization, EmbeddedDisk.key, structural recursion in descendCaller. -/
def L7_15_birth_keys_actual : Prop :=
  ∀ P : ℝ, 1 < P → S13.L7_15_birth_keys (pairLaw P) tapeWithout birthKeyAt freshAt
    sameBirthAt conflictingAt

/-- L7.15 stabilization, pp.121--122. When the limiting route of a query shares more than
the prefix t with the actual continuation, the two finite peelings make the same steps up
to t. "In a convergence coupling of true compatible data" (p. 122): said here for the laws,
since the payloads do not converge at a fixed sample (P559, 2; H11, 5): up to mass ε the
limit joint lies in an open set G, and a finite joint in G has the prefix. This is the same
as S13.L7_15_stabilization_by_test in one (or every) almost surely convergent coupling of
`finiteChartJoint` with `limitChartJoint` (inner compact sets and a thin neighbourhood).
from: S08.P5_11, S12.L7_2_joint_repaired, L7_15_birth_keys_actual,
FiniteFanRealization, target invariance S08. -/
def L7_15_stabilization_actual : Prop :=
  OnBlockCharts fun p F L c => ∀ (b : Fin c.blocks) (bound n : ℕ) (ε : ℝ≥0∞), 0 < ε →
    ∃ G : Set (BlockJoint c), IsOpen G ∧
      limitChartMeasure p c bound {z | compatibleTest L c b z n ∧ strictPrefix L c b z n ∧
        limitJointAt p L c z ∉ G} ≤ ε ∧
      ∀ᶠ j in atTop, finiteChartMeasure p c bound j
        {z | finiteJointAt p F c j z ∈ G ∧ finitePrefix p F c b j n z = false} ≤ ε

/-- L7.15 dense tests, pp.121--122. Every prefix of an actual continuation which is
not fresh is shared by one of the countably many queries with source zero; a fresh continuation is
the fresh tree of the payload below its root. (The colour and the direction of the
root are outside data.) from: S08.P5_11, S09.P5_17, S12.L7_2_joint_repaired,
L7_15_birth_keys_actual, density of the target labels in every open interval. -/
def L7_15_dense_actual : Prop :=
  OnBlockCharts fun p _ L c => ∀ b, ∀ᵐ z ∂allChartMeasure p c, ∀ i,
    let mode := (L.cut c z).2.1 (some b) i
    let T := (L.cut c z).2.2 (some b) i
    (mode.1 = false → ∀ t : ℚ, ENNReal.ofReal t < rootDuration T →
      ∃ j, (diskEntryQuery j).1 = 0 ∧
        strictPrefix L c b z (Encodable.encode ((i,j+1,t) : PrefixTest))) ∧
    (mode.1 = true → ∀ a, a ≠ [] → payloadTree (L.actual c b z).2 i 0 a = T a)

/-- L7.15 projector, pp.121--123 (S13.L7_15_projector_exists). One Borel map g_{b,i}
recovers the actual continuation number i of block b, with all volumes, from the
payload of b and its entry modes only. One map serves all mark bounds. from:
L7_15_stabilization_actual, L7_15_dense_actual, L7_15_volume_actual,
S09.P5_17. -/
def L7_15_projector_exists_actual : Prop :=
  OnBlockCharts fun p _ L c => ∀ b i,
    S13.L7_15_projector_exists (allChartMeasure p c) (fun z => (L.actual c b z).2)
      (fun z => (L.cut c z).2.1 (some b)) (fun z => (L.cut c z).2.2 (some b) i)

/-- S_b is a Borel function of the axes, p.122. from: E7_1_matrix (exact rows),
rawDiscrepancy tightness, ActualBlockLimits; blockParameter and scaleParameter list
the same rows, durations and chunk sizes in the same order. -/
def ScaleParameterActual : Prop :=
  OnBlockCharts fun p _ L c => (∀ b, Measurable (scaleParameter c b)) ∧
    ∀ᵐ z ∂allChartMeasure p c, ∀ b, (L.actual c b z).1 = scaleParameter c b (L.cut c z).1

/-- L7.15 converse, pp.122--123. Axes, entry modes and the actual continuations of
all pieces, local and nuisance, determine the whole measured tree: the pieces of a
chart cover the sphere. from: D7_5, finiteMosaicAdmissible (cover clause),
L7_15_volume_actual, S08.P5_11, S09.P5_17. -/
def TreeChartReconstruct : Prop :=
  OnBlockCharts fun p _ L c => ∃ g, Measurable g ∧ ∀ᵐ z ∂allChartMeasure p c,
    g (outsideOf c (L.cut c z), fun b => (L.cut c z).2.2 (some b)) =
      ((p.limit z.1).tree, (L.cut c z).1)

/-- L7.15 reading, p.122. "Given chart data this projected tree is read from T as
well": the axes select the entries inside the tree. from: S08.P5_11, S09.P5_17,
S12.L7_2_joint_repaired, S12.D7_1, open-prefix determinacy. -/
def TreeChartRead : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) →
    HasMosaicLimits p → F.Borel → HasMeasurableCharts p →
    ReferenceBlockLimits p F L → ActualBlockLimits p F L →
    ∀ c : FiniteChartCode, c.Separable → ∃ g, Measurable g ∧ ∀ᵐ z ∂allChartMeasure p c,
      g ((p.limit z.1).tree, (L.cut c z).1) =
        (outsideOf c (L.cut c z), fun b => (L.cut c z).2.2 (some b))

/-- L7.15, all Borel maps at once, pp.121--123. from: ScaleParameterActual,
L7_15_projector_exists_actual, TreeChartReconstruct, TreeChartRead (glue proved in
I01TopActual7). -/
def L7_15_readers : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω), IsBlockExtraction p F L → ∃ R : ChartReaders, IsChartReaders p L R

/-- U7.4 data, pp.119--120 (S13.U7_4_data). from: IsChartReaders (proved). -/
def U7_4_data_actual : Prop :=
  OnCharts fun p _ L R c n => S13.U7_4_data (chartExperiment p L R c n)

/-- L7.15 reconstruction, pp.122--123. from: IsChartReaders (proved). -/
def L7_15_reconstruction_actual : Prop :=
  OnCharts fun p _ L R c n => S13.L7_15_reconstruction (chartExperiment p L R c n)

/-- L7.15, pp.121--123 (S13.L7_15). from: U7_4_data_actual,
L7_15_reconstruction_actual (proved). -/
def L7_15_actual : Prop :=
  OnCharts fun p _ L R c n => S13.L7_15 (chartExperiment p L R c n)

/-- U7.4 projection sigma, pp.122--125: the tree with its chart and the separate
readings generate the same completed sigma algebra. from: IsChartReaders (proved). -/
def U7_4_projection_sigma_actual : Prop :=
  OnCharts fun p _ L R c n => S13.U7_4_projection_sigma (chartExperiment p L R c n)

/-- U7.4 factorization, p.125: before the actual continuations of the blocks are
revealed, the payloads are independent given the outside data, with the reference
laws given S_b. from: L7_16_actual, U7_4_nuisance_actual, S13.U7_4_weighted,
S13.U7_4_weighted_integrate, L7_12, ScaleParameterActual. -/
def U7_4_factorization_actual : Prop :=
  OnCharts fun p _ L R c n => S13.U7_4_factorization (chartExperiment p L R c n)

/-- The record speaks about the actual tree: its joint law is the law of (T, chart)
with all payloads. from: IsChartReaders (proved). -/
def ChartExperimentActual : Prop :=
  OnCharts fun p _ L R c n => (chartExperiment p L R c n).joint = treeChartLaw p L c n

/-- T7.17, p.125 (S13.T7_17). from: U7_4_data_actual, L7_15_actual,
U7_4_projection_sigma_actual, U7_4_factorization_actual, S13.L7_13 (proved). -/
def T7_17_actual : Prop :=
  OnCharts fun p _ L R c n => S13.T7_17 (chartExperiment p L R c n)

/-- E7.2, p.125 (S13.E7_2), for the actual law of (T, chart) and the payloads.
from: T7_17_actual, ChartExperimentActual (proved). -/
def E7_2_actual : Prop :=
  OnCharts fun p _ L R c n => S13.E7_2 (chartExperiment p L R c n) ∧
    ∀ A : Set ChartInput, MeasurableSet A → ∀ V : Fin c.blocks → Set BlockPayload,
      (∀ b, MeasurableSet (V b)) → treeChartLaw p L c n (A ×ˢ Set.univ.pi V) =
        ∫⁻ y in A, (chartExperiment p L R c n).productKernel y (Set.univ.pi V)
          ∂(treeChartLaw p L c n).fst

/-- U7.4 common versions, pp.122--125. One family of reference laws and of
projectors, indexed by the countable local types (chart code, block). from:
ReferenceBlocksOnExtraction, IsChartReaders (proved). -/
def U7_4_common_versions_actual : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω), IsBlockExtraction p F L → ∀ R, IsChartReaders p L R →
      S13.U7_4_common_versions (fun k : ChartIndex => k.1.val.blocks)
        (chartLibrary p L R) chartLocalType

/-- T7.17 for all charts of one extraction, p.125. from:
U7_4_common_versions_actual, T7_17_actual (proved). -/
def T7_17_common_actual : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω), IsBlockExtraction p F L → ∀ R, IsChartReaders p L R →
      S13.T7_17_common (fun k : ChartIndex => k.1.val.blocks)
        (chartLibrary p L R) chartLocalType

end CriticalFK.I01
