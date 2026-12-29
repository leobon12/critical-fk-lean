import CriticalFK.P1768Read
import CriticalFK.P1587Close
import CriticalFK.K13Users
import CriticalFK.P1586Plan

/-! P1768: `P545.Gap1` (locality inside a whole wall, Lemma 8.8) WITHOUT `K13.LocalTouch`. This plan does not prove `K13.LocalTouch`; it shows that its
only user does not need it. The point where the route of the parent touched the rim is never drawn: the profiles do not see it (p. 144, "reroot the
slots at the source"). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1768
open I01 P701 P1432 P1621

/-- `DiskReadout` (`P1768Disk.lean`): Lemma 7.20 for a block which is ONE disk. Idea: let Ψ list the minimal cost and the extremal length between finite unions
of cells of callers below the disk (by address), inside a third union. Addresses, cells and costs are intrinsic once the source is fixed, so Ψ is `Rootless`: a
rerooting changes only the names of the independent seeds. The places in the content say which unions are discrete copies of a spatial test in K; the limit step is
the one of `P595.IsScheme.moving` (`P595Scheme`, `P595Stable`, `P595Squeeze`). Finite cells and places: `P1587.limitCells`, `core_fill`, `caller_ringed`. The hard part of the plan;
no Lean test of its truth. -/
def Gap1 : Prop := DiskReadout

/-- `DiskLaw` (`P1768Disk.lean`): the costs of the disk do not see the touching point. Idea: by `I01.E7_2_embedded_actual` the costs given the input have the law N(entry);
under the finite reference law of one terminal (`P1587.diskRecipe`: Boltzmann disk, independent tape) the slot of the source is uniform and, by `Rootless` and
the invariance of the Boltzmann law under `I01.IsReroot`, independent of `diskView`. Independence passes to the weak limit (`ReferenceBlockLimits`); the finite labels
counted from the source slot differ from those counted from the seed by at most 1/p. So N(entry) is a function M of the turned tree for almost every entry;
absolute continuity of the actual entries as in `P593`. Tools: `P596.kernel_of_payload`, `P967.diskTree_measurable`, `P911Turn`. -/
def Gap2 : Prop := DiskLaw

/-- The fields in U show the colour of a disk. -/
def Gap3 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → ColourOf (fieldInputLaw .marks x)

theorem disksShown_all (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hE : CriticalFK.I01.PrimaryExtractionExists)
    (hM : CriticalFK.I01.MosaicLimitsExist) (hS : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9)
    (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders) (L : BlockLimits Ω)
    (hb : IsSurfaceBlocks .free x T F L) (K : Set ℂ) (U : Window) (hK : IsCompact K) : P1587.DisksShown x L K U :=
  P1587.disksShown (P1587.limitCells hT hF) (P1587.outsideStaysOut hT hF hS h9) (P964.Gap3_of hT hF) (P965.Gap4_of hT hF)
    (P1539.Gap2_of hT hF) (P1540.Gap3_of hT hF hE hM) (P1468.Gap1_of hT hF) (P1469.Gap2_of hT hF)
    P967.cut_borel P967.readout_borel hb hK U

theorem SharedWall_plan (h1 : CriticalFK.P1768.Gap1) (h2 : CriticalFK.P1768.Gap2) (h3 : CriticalFK.P1768.Gap3)
    (hI : CriticalFK.P1586.Gap1) (hB : CriticalFK.I01.SurfaceBlockExtractionExists) (hC : CriticalFK.I01.ChartsFromInput)
    (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem)
    (hE : CriticalFK.I01.PrimaryExtractionExists) (hM : CriticalFK.I01.MosaicLimitsExist) (hS : CriticalFK.S02.T1_1)
    (h9 : CriticalFK.S08.P5_9) : CriticalFK.P545.Gap1 :=
  sharedWall_of hi hI h3 (turnFree_of h1 h2 hB hC (disksShown_all hT hF hE hM hS h9))

theorem SharedWall_clause (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (hI : K13.InteriorContents)
    (hX : ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → K13.HasExploration (inputLaw x))
    (hB : SurfaceBlockExtractionExists) (hC : ChartsFromInput) (hi : FieldInputMeasurable) (hT : S48.TreeExists) (hF : S48.FanTheorem)
    (hE : PrimaryExtractionExists) (hM : MosaicLimitsExist) (hS : S02.T1_1) (h9 : S08.P5_9) : P545.Gap1 :=
  SharedWall_plan h1 h2 h3 (fun Ω m x hx => @hI Ω m x hx (@hX Ω m x hx)) hB hC hi hT hF hE hM hS h9

end CriticalFK.P1768
#print axioms CriticalFK.P1768.SharedWall_plan
#print axioms CriticalFK.P1768.SharedWall_clause
