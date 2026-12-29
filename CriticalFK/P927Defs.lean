import CriticalFK.P474Plan
import CriticalFK.P474TameGeometry
import CriticalFK.P474TameRemaining
import CriticalFK.P474TameRecords
import CriticalFK.P474AELengths

noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P927
open S05 S07 P474

def closedState (c : Component S05.D) : Component S05.D :=
  { c with chart := fun z => if ‖z‖ ≤ 1 then c.chart z else 0 }

def closedRecord (c : PinchDisk S05.D) : PinchDisk S05.D :=
  { c with chart := fun z => if ‖z‖ ≤ 1 then c.chart z else 0 }

def rawRecord (γ : ℝ) (d : MarkedD) (g : Geometry) (q : ℂ) (side : Bool) :
    PinchDisk S05.D := closedRecord (P474.rawRecord γ d g q side)

def rawCut (γ : ℝ) (d : MarkedD) (g : Geometry) (n : ℕ) : Option (PinchDisk S05.D) :=
  if P100.Cuts d g (rationalPoint n) ∧
      n = firstProbe (bornRegion d g (rationalPoint n)) then
    some (rawRecord γ d g (rationalPoint n) (P474.birthSide d g (rationalPoint n)))
  else none

def run (γ : ℝ) (d : MarkedD) (g : Geometry) : E :=
  { S05.run γ d g with
    lengths := P475.pathReadout γ d g
    remaining := fun t => ((S05.run γ d g).remaining t).map closedState
    offspring := fun n => (rawCut γ d g n).map (pinchChild γ d g) }

def seedReadout (p : BranchSeed) : CriticalBranch :=
  ⟨parentComponent p.1,
    run 2 p.1 (S44.geo p.2.1 p.1.1.2 p.1.2 p.2.2)⟩

def Gap1_repaired : Prop :=
  ∀ μ : Measure BranchSeed, IsFiniteMeasure μ → AEMeasurable seedReadout μ

theorem measurable_parentComponent : Measurable parentComponent := by
  have hb : Measurable fun d : MarkedD => d.1.1.2.2 := measurable_fst.fst.snd.snd
  have hl := (P91.measurable_mass.comp hb).ennreal_toReal
  have hp : Measurable fun d : MarkedD => (parentComponent d).prime := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun q => ?_
    exact P91.measurable_label.comp (hb.prodMk (measurable_snd.prodMk
      (measurable_const.div hl)))
  exact measurable_comap_iff.2 (measurable_fst.prodMk (measurable_const.prodMk
    (measurable_fst.snd.prodMk (measurable_snd.prodMk
      (hp.prodMk (measurable_subtype_coe.comp hb))))))

theorem branch_assembly {X : Type} [MeasurableSpace X] {μ : Measure X}
    {d : X → MarkedD} {e : X → E} (hd : Measurable d) (he : AEMeasurable e μ) :
    AEMeasurable (fun x => (⟨parentComponent (d x), e x⟩ : CriticalBranch)) μ := by
  have hm : Measurable (fun p : Component S05.D × E =>
      (⟨p.1, p.2⟩ : CriticalBranch)) := measurable_comap_iff.2 measurable_id
  exact hm.comp_aemeasurable ((measurable_parentComponent.comp hd).aemeasurable.prodMk he)

theorem run_assembly {X : Type} [MeasurableSpace X] (P : TameSamples X)
    (hc : ∀ x, S44.Steady (P.geo x)) (γ : ℝ) (μ : Measure X) [SFinite μ]
    (hr : AEMeasurable (fun x => (run γ (P.disk x) (P.geo x)).remaining) μ)
    (ho : AEMeasurable (fun x => (run γ (P.disk x) (P.geo x)).offspring) μ) :
    AEMeasurable (fun x => run γ (P.disk x) (P.geo x)) μ := by
  have hm : Measurable (fun p : Geometry × LengthPath × ℝ≥0∞ ×
      (ℝ≥0 → Option (Component S05.D)) × Offspring S05.D =>
      (⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩ : E)) :=
    measurable_comap_iff.2 measurable_id
  exact hm.comp_aemeasurable ((P.run_geometry_aemeasurable hc γ μ).prodMk
    ((P.pathReadout_aemeasurable (fun x => (hc x).2.2.1) γ μ).prodMk
      ((P.duration_aemeasurable γ μ).prodMk (hr.prodMk ho))))

end CriticalFK.P927
