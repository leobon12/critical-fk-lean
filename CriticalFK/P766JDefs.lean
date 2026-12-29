import CriticalFK.P766Read
import CriticalFK.P470Two
import CriticalFK.P470Typ
import CriticalFK.S44StatementsTexts

/-! P766: the exploration with the path `jumpReadout` (read from the cut disks) in place of `S05.lengthReadout`. Inside the namespace
`CriticalFK.P766.J` the names `lengthReadout`, `pinchRun`, `cutReadout`, `bR` mean the readouts with this path, so the proofs of P470 can be copied. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.J
open S07 S44
open S05 (MarkedD Geometry LengthPath E)

abbrev lengthReadout (γ : ℝ) (d : MarkedD) (g : Geometry) : LengthPath := jumpReadout γ d g
/-- The exploration with the path of the jumps. -/
def pinchRun (γ : ℝ) (d : MarkedD) (g : Geometry) : E := { S05.pinchRun γ d g with lengths := jumpReadout γ d g }
def cutReadout (γ : ℝ) (p : CutSample) : CriticalBranch := ⟨parentComponent p.1, pinchRun γ p.1 p.2⟩
/-- The branch of a sample. -/
def bR (w : MarkedD × Fld dWin) : CriticalBranch := cutReadout 2 (S44.signedSample 0 w)

/-! ## Another path in a branch -/

def setPath (b : CriticalBranch) (v : LengthPath) : CriticalBranch := { b with exploration := { b.exploration with lengths := v } }

theorem cut_eq (γ : ℝ) (p : CutSample) : cutReadout γ p = setPath (S07.cutReadout γ p) (jumpReadout γ p.1 p.2) := rfl

theorem measurable_setPath : Measurable fun q : CriticalBranch × LengthPath => setPath q.1 q.2 := by
  refine measurable_comap_iff.2 ?_
  have hB : Measurable (fun b : CriticalBranch => (b.parent, b.exploration)) := comap_measurable _
  have hE : Measurable (fun e : E => (e.geometry, e.lengths, e.lifetime, e.remaining, e.offspring)) := comap_measurable _
  have h1 : Measurable fun q : CriticalBranch × LengthPath => q.1 := measurable_fst
  have h2 : Measurable fun q : CriticalBranch × LengthPath => q.2 := measurable_snd
  have h3 := hB.comp h1
  have h := hE.comp h3.snd
  exact h3.fst.prodMk (measurable_comap_iff.2 (h.fst.prodMk (h2.prodMk h.snd.snd)))

theorem aem_cut {μ : Measure CutSample} (h1 : AEMeasurable (S07.cutReadout 2) μ)
    (h2 : AEMeasurable (fun p : CutSample => jumpReadout 2 p.1 p.2) μ) : AEMeasurable (cutReadout 2) μ :=
  measurable_setPath.comp_aemeasurable (h1.prodMk h2)

/-! ## The statements of Q15 for this path -/

/-- `S44.Q15_path` for the path of the jumps, with its measurability. -/
def JumpPath : Prop := ForSplits fun z =>
  AEMeasurable (fun w => bR w) (signedInputLaw z 0) ∧ (signedInputLaw z 0).map (fun w => branchPath (bR w)) = cornerLaw z ∧
    ∀ᵐ w ∂signedInputLaw z 0, CornerRegular (branchPath (bR w)) ∧ Polarity (branchPath (bR w)) ∧ MatchedJumps (bR w) ∧ IntrinsicClock (branchPath (bR w))

/-- `S44.Q15_marked` for the path of the jumps. -/
def JumpMarked : Prop := ForSplits fun z => FullMarkedLaw (signedInputLaw z 0) bR

end CriticalFK.P766.J
