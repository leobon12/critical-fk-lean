import CriticalFK.P1205Side
import CriticalFK.P1065Plan

/-! Plan for P1065.Gap1. Everything is said on the BOUNDED side `P1167.inner W` of the counted
wall, for the lift normalized there (`sphereLift`, P1205Defs). `inn χ D φ h` is the part in `D` of
the field `h`, also on tests which cross the boundary of `D`. The cutoffs, the conditional means as
measurable distributions, the countably generated records and the trace are done in P1205*.lean. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1205
open S10 P38 P203 P1065

/-- One cell of the tree of a disk, no walls. Given all generation layers up to the depth of the
parent, `P1165.weighted_fresh` (P1165Weights) is the character of the whole field and
`P1165.layerChar_split` (P1165Split) splits it at the cell `D`, which is open and closed off the
layer. Limit: given these layers the variance of `h (cutT φ χ_k) - h (cutT φ χ_{k+1})` is at most
`C * sup|φ|^2 * 8^(-k)` (`P201.gv_le_l2`, field `volume` of `IsCut`, `P201.second_moment`), so the
sequence converges almost surely (Borel-Cantelli). Characters of finitely many exterior variables
`h φ - inn χ D φ h` together with `inn` factor at the cell; a pi-system argument gives all events
of `nodeRecord`. Third clause: the field in `D` is `gffLaw D c'` given `nodeRecord`, apply the
layer of `D` (`P203.generationLayer_reveals`, P203Generations; P203SignedConditional). -/
def Gap1 : Prop := S43.U6_1a → ∀ χ : ℕ → Window → PlaneTest, IsCut χ → NodeFresh χ

/-- One slot of a signed disk system, from one cell of the tree. The slot is an address `i : t`
(`P203.signedDiskSystem_slot`), its wall and shift are functions of the generations up to the depth
of `t` (`P1165.node_read`, `measurable_wallOf`, P1165Record), the bounded side is the cell and the
datum its raised height (`P1167.inner_nodeWall`, `innerDatum_nodeWall`, P1167Inner). So the
normalized lift is `h` plus the shift: `Level` is unique by `trace_datum` (P1205Lift) and
`P1167.ae_level`. The walls outside are, up to null sets, functions of `nodeRecord`: they are walls
of depth at most that of `t`, or descendants of other cells, read there from the field off the
closure of the cell. The layer of the raised field is the raised layer
(`P38.ae_all_node_properties_null`). Windows: the measure is finite. -/
def Gap2 : Prop := S43.U6_1a → ∀ χ : ℕ → Window → PlaneTest, IsCut χ → NodeFresh χ → DiskFresh χ

/-- From disks to the sphere by total variation. Window `(n, q, k)`: the counted wall has trace in
`S43.disk (n+1)`, its bounded side contains the rational point `q`, and exactly `k` walls of the
OUTSIDE record have both properties. There is at most one such wall per sample, so the mass is at
most one and no moment is needed. Events which look only at tests and walls in one ball are read by
`P1167.LocalRecord`; the normalized lift is the same for all lifts of the field modulo the period
(`P1167.Reads`, `periods_eq`, P1167Reader). Pass both characters and the event of convergence
through `P203.LocalDiskLimit` (`P1167.tendsto_integral_complex`, P1167Limit;
`IGBlueprint.Lib.N25_2.tendsto_tv_map`, N22_1MeasureCore; `P1139.transfer`), then take the pi-system of all balls. -/
def Gap3 : Prop := S43.U6_1a → ∀ χ : ℕ → Window → PlaneTest, IsCut χ → DiskFresh χ →
  ∀ Q : ProbabilityMeasure WallSample, P203.SphereGeometry false (Q : Measure WallSample) →
    P203.LocalDiskLimit false (Q : Measure WallSample) → SphereFresh χ (Q : Measure WallSample)

/-- Almost sure geometry at every counted wall of the sphere. In a disk the cells of the first layer
in the bounded side are the inner sides of the direct children, the carpet has no area, and the
label of the cell is the datum plus or minus `2λ` (`P1139.ae_good`, P1139Good; P1139Heights,
P1139Fibre, P1139Layer; `P203.GenerationCells`, P203CellEnumeration); `Level` by `P1167.ae_level`
and `P1167.innerDatum_nodeWall`. Pass to the sphere by `P1139.transfer`, `P1139.child_congr`,
`P208.ae_wallCampbell_iff`. Heights: `κ x n` is `layerMean` of the layer at the first rational
point of the bounded side of slot `n`; measurable by `P201.meas_lm` and `measurable_lay`
(P1205Means). -/
def Gap4 : Prop := S43.U6_1a → ∀ Q : ProbabilityMeasure WallSample,
  P203.SphereGeometry false (Q : Measure WallSample) →
    P203.LocalDiskLimit false (Q : Measure WallSample) →
    ∃ κ : PalmSample → ℕ → ℝ,
      @Measurable PalmSample (ℕ → ℝ) Prod.instMeasurableSpace inferInstance κ ∧
      ∀ᵐ x ∂wallCampbell (Q : Measure WallSample), PalmFacts x (κ x)

/-- The exact target. -/
theorem Gap1_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) : CriticalFK.P1065.Gap1 := by
  intro hF Q hg hl
  obtain ⟨κ, hκ, hP⟩ := h4 hF Q hg hl
  have hS := h3 hF cut isCut_cut (h2 hF cut isCut_cut (h1 hF cut isCut_cut)) Q hg hl
  exact ⟨hg.probability, hg.field, hg.valid, hg.avoids_pole,
    fun s => sideFresh hF isCut_cut hg hS hκ hP s⟩

#print axioms Gap1_plan

end CriticalFK.P1205
