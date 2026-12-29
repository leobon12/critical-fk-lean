import CriticalFK.P538PlanDefs
import CriticalFK.P1599Exists

/-! Eight independent obligations for the three unfinished P538 targets.
The ordinary decorated diagonal is not strengthened to a false generic
fixed-environment theorem. Gap5 is expressly an FK finite-coupling problem. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P538
open I01

/-- Areas of stopped disks and swept pieces on the GIVEN primary sample.
Use P1153.node_parts/matched_ev/stabilize below their marked-primary wrappers,
P874Reserve.node_area, and finite disjoint flag additivity. Truncate large
jumps and bound the remaining mass by node areas; rings have vanishing area.
No resampling or additional subsequence. -/
def Gap1 : Prop := S08.P5_11 → MosaicAreaLimits

/-- Perimeters on the same fixed input. Use P1153.node_parts, blue_cutoff,
and its deterministic cut matching, with P874Reserve.node_length.
At ordinary marked times evaluate the matched J1 path; use RingBalance for
inner versus outer ring lengths. Absent/nonterminal pieces read zero. -/
def Gap2 : Prop := S08.P5_11 → MosaicPerimeterLimits

/-- Identify the common pair's limiting marked sphere and height, before
neutralizing its embedding or extracting EL. Reuse P191Glue/P191Couple,
P661Data.Raw.data, S09.P5_16/P5_17/P5_18 and marked Palm unbiasing.
The comparison must use primary.placement, including all three area marks.
The scalar mosaic theorem is an explicit earlier input. -/
def Gap3 : Prop :=
  S09.P5_16 → S09.P5_17 → S09.P5_18 → S12.U7_5a.{0,0,0} →
  PrimaryExtractionExists → MosaicLimitsExist →
  ∀ P : ℕ → ℝ, (∀ j, 0 < P j) → Tendsto P atTop atTop →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (x : RawSurfaceData Ω) (r : ℕ → ℕ),
      StrictMono r ∧ x.primary.scale = P ∘ r ∧ IsRawSurfaceExtraction x

/-- Draw E given the tree with fresh uniform noise, then draw the three area
marks. Use P191.noise (Kernel.exists_measurable_map_eq_unitInterval), the
mark-erasure lemmas in P538NeutralContract, and S09.P5_16/P5_17/P5_18
to choose measurable whole-sphere charts on a further subsequence.
This step has no EL observation or retained old chart law. -/
def Gap4 : Prop :=
  S09.P5_16 → S09.P5_17 → S09.P5_18 → S12.U7_5a.{0,0,0} →
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawSurfaceExtraction x →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (r : ℕ → ℕ),
      StrictMono r ∧ y.primary.scale = x.primary.scale ∘ r ∧ IsRawChartExtraction y

/-- FK-specific FINITE couplings with summable adjacent-row errors. Retain
the joint (T,E,stage) laws and ONE conditional kernel for E given T.
Localize the finite fan/contour codes, then use the conditional finite-cell
readers and DecoratedDiagonal; the missing conditional regularity must be
proved, not inferred from tightness (P538FixedEnvironment disproves that).
No infinite coupling or geometric reconstruction is asked. -/
def Gap5 : Prop :=
  DecoratedDiagonal → FiniteFanRealization → MosaicMeasurability → SphereAnnulusAPI →
  S09.P5_16 → S09.P5_17 → S09.P5_18 →
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → ∀ unit : ℕ → ℝ, (∀ j, 0 < unit j) →
    ∃ q : Kernel S12.PrimaryInput EmbeddedPart, NeutralKernelFor x q ∧
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ N,
      ∃ Q : Measure (PrefixSpace N), FiniteCoupling x q r N Q ∧ FiniteBounds N unit r Q

/-- Extend a prescribed finite joint law by a tail from the original raw
experiment, conditionally on its limit input. P191.noise supplies the prefix;
conditional product identities retain the SAME neutral kernel for the whole
unmarked array. Reconstruct placements from the finite maps and both charts.
Finite changes preserve all asymptotic primary/mosaic clauses. -/
def Gap6 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → ∀ unit : ℕ → ℝ, (∀ j, 0 < unit j) →
    ∀ (q : Kernel S12.PrimaryInput EmbeddedPart), NeutralKernelFor x q →
    ∀ r : ℕ → ℕ, StrictMono r → ∀ N (Q : Measure (PrefixSpace N)),
      FiniteCoupling x q r N Q → FiniteBounds N unit r Q →
      ∃ μ : Measure ELArray, IsProbabilityMeasure μ ∧
        Realizes x unit q r μ ∧ PrefixBounds μ N

/-- Transfer a convergent decoration-array limit back to actual finite stages.
Use Polish Section 5 surface/contour codes, P191.noise/couple_sequence,
and S09.P5_16/P5_17/P5_18 for geometric comparison on a further subsequence.
The input array limit converges; its exact full array law need NOT be realized:
finite modifications can destroy closedness of raw realization laws. Preserve
only the required SameRawStages law and transfer convergence by buffered
comparison. This is an FK lifting obligation. -/
def Gap7 : Prop :=
  S09.P5_16 → S09.P5_17 → S09.P5_18 → FiniteFanRealization → MosaicLimitsExist →
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → ∀ unit : ℕ → ℝ, (∀ j, 0 < unit j) →
    ∀ (q : Kernel S12.PrimaryInput EmbeddedPart), NeutralKernelFor x q →
    ∀ r : ℕ → ℕ, StrictMono r →
    ∀ (μ : ℕ → Measure ELArray) (ν : Measure ELArray),
      (∀ n, IsProbabilityMeasure (μ n)) → IsProbabilityMeasure ν →
      (∀ n, Realizes x unit q r (μ n)) → S03.WeakLimit μ ν →
      (∀ᵐ v ∂ν, ArrayConverges v) →
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (s : ℕ → ℕ),
        StrictMono s ∧ IsRawChartExtraction y ∧ SameRawStages x y (r ∘ s) ∧
          (∀ᵐ ω ∂y.primary.law, ArrayConverges (arrayRead y (unit ∘ (r ∘ s)) ω))

/-- Compactness and Borel--Cantelli on the countable compact array alone.
Use InteractingSLE.Prokhorov.exists_subseq_tendsto_of_isTightMeasureSet
(as in P500Diagonal), Portmanteau for the open badIncrement sets, and
measure_limsup_atTop_eq_zero. Summable adjacent increments make each
compactValue column Cauchy; its continuous inverse gives ENNReal limits.
Includes zero/infinity and has no field or chart hypotheses. -/
def Gap8 : Prop :=
  ∀ μ : ℕ → Measure ELArray, (∀ n, IsProbabilityMeasure (μ n)) →
    (∀ n, PrefixBounds (μ n) n) →
    ∃ (s : ℕ → ℕ) (ν : Measure ELArray), StrictMono s ∧ IsProbabilityMeasure ν ∧
      S03.WeakLimit (μ ∘ s) ν ∧ ∀ᵐ v ∂ν, ArrayConverges v

theorem MosaicLimitsExist_plan (h1 : Gap1) (h2 : Gap2) (h : S08.P5_11) :
    MosaicLimitsExist := mosaicLimits_assemble (h1 h) (h2 h)

/-! `I01.RawDecoratedRecoupling` has a corrected text: its plan is `P1382Plan.lean`, and
`Gap5` to `Gap8` above are not used any more. -/

/-- `Gap3` and `Gap4` above are not used any more: they start from an arbitrary primary extraction and cannot give
the shared law. `Gap1`, `Gap2` are used only for `MosaicLimitsExist`. -/
theorem RawSurfaceExtractionExists_plan
    (h1 : CriticalFK.P1599.WholeSupply) (h4 : CriticalFK.P1599.AllSizes) (hR : RawDecoratedRecoupling) :
    RawSurfaceExtractionExists := P1599.rawSurfaceExtractionExists_of h1 h4 hR

#print axioms MosaicLimitsExist_plan
#print axioms RawSurfaceExtractionExists_plan
end CriticalFK.P538
