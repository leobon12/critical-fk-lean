import CriticalFK.S44DefsTour
import CriticalFK.S41StatementsFirst

/-! S44, statements 1: packet Q13 of H05 in the half-plane: trunk, loops, full path; `crit` exists and is unique.
`h` has the law `gffLaw hWin 0`. "from:" names the inputs; a statement which is named there may be taken as a hypothesis. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S44

abbrev zeroLaw : Measure HField := gffLaw hWin (fun _ => 0)

/-- **Q13, the trunk** (p. 63): a Borel function of the field, law `SLE_4(-1;-1)`, a simple chord which touches both rays, in a closed set of
times without inner points.
from: S41.Q5_line, S41.Q5_geometry; `graphPath` (IGBlueprint, `FieldGraph`); `Curve.run` is Borel at each time. -/
def Q13_trunk : Prop :=
  Measurable line ∧ Measurable trunkAt ∧ zeroLaw.map line = S41.trunkLaw 2 ∧
  ∀ᵐ h ∂zeroLaw, S41.GoodShape (line h) ∧ S12G.ChordGeom 4 (fun _ => -1) (line h) ∧
    Continuous (trunkAt h) ∧ Function.Injective (trunkAt h) ∧ trunkAt h 0 = 0 ∧ (∀ u, 0 ≤ (trunkAt h u).im) ∧
    Tendsto (fun u => pt (trunkAt h u)) atTop (𝓝 pole) ∧ interior {u | (trunkAt h u).im = 0} = ∅

/-- **Q13, the loops** (p. 63, p. 86): the cells of the layer with heights `±2λ` are Jordan domains with disjoint closures inside the open disk,
only finitely many are larger than `ε`.
from: S43.U6_1a (TwoValuedCoupling, LayerIsLoops); `P212.rimAvoidance_of` (closures in the open disk). -/
def Q13_loops : Prop :=
  Measurable loopLayer ∧ ∀ᵐ h ∂zeroLaw, let A := loopLayer h
    S10.ValidLayer dWin A ∧
    (∀ n, S10.CellIndex dWin A n → (A.label n = 2 * S10.heightGap ∨ A.label n = -(2 * S10.heightGap)) ∧
      S10.IsJordanWindow (S10.cell dWin A n) ∧ closure (points (S10.cell dWin A n)) ⊆ IGBlueprint.D) ∧
    (∀ n m, S10.CellIndex dWin A n → S10.CellIndex dWin A m → n ≠ m →
      Disjoint (closure (points (S10.cell dWin A n))) (closure (points (S10.cell dWin A m)))) ∧
    ∀ ε : ℝ, 0 < ε → {n | S10.CellIndex dWin A n ∧ ε < Metric.diam (points (S10.cell dWin A n))}.Finite

/-- **Q13, trunk and loops**: the trunk does not enter a filling; a loop which it meets has the label `-2λ` if it lies on the left of the trunk
and `2λ` on the right; the trunk is on a loop at a set of times without inner points.
from: Q13_trunk, Q13_loops; S10 / P25 `monotone` (the trunk is in the two-valued set); S41.Q5_line with force -1 on the trunk side of a piece
(old side 0, trunk side ∓λ: on the left every loop which touches the trunk side is `-2λ`; the fillings are the even cells of
`S44DefsNest`); S41.Q5_geometry for the last clause. -/
def Q13_meet : Prop := ∀ᵐ h ∂zeroLaw,
  (∀ n, S10.CellIndex dWin (loopLayer h) n → ∀ u, trunkAt h u ∉ filling h n) ∧
  (∀ n, Met h n → ∀ (s : Side) (p : Piece), IsPiece half (walls (sideOf s) fun _ => line h) p →
    pt '' filling h n ⊆ p.U → (turn h n : ℝ) = s.sign) ∧
  ∀ n, S10.CellIndex dWin (loopLayer h) n → interior {u | trunkAt h u ∈ ring h n} = ∅

/-- **Q13, the full path in slow time** is continuous from 0 to ∞, and it runs around each loop once, in the right direction.
from: Q13_trunk, Q13_loops, Q13_meet; Carathéodory (boundary values of `loopChart`: a homeomorphism of the closed disk onto the closed Jordan
domain), winding number ±1 of a Jordan curve run by its Riemann map. -/
def Q13_slow : Prop := ∀ᵐ h ∂zeroLaw,
  Continuous (slow h) ∧ slow h 0 = 0 ∧ (∀ r, 0 ≤ (slow h r).im) ∧ Tendsto (fun r => pt (slow h r)) atTop (𝓝 pole) ∧
  Continuous (slowTrunk h) ∧ ∀ n, Met h n → 0 < contact h n ∧ trunkAt h (contact h n) ∈ ring h n ∧
    loopRun h n 0 = trunkAt h (contact h n) ∧ loopRun h n 1 = loopRun h n 0 ∧ InjOn (loopRun h n) (Ico 0 1) ∧
    loopRun h n '' Icc 0 1 = ring h n ∧ ∀ z ∈ filling h n, Winds (fun q : ℝ≥0 => loopRun h n q) 0 1 z (turn h n)

/-- **Q13, capacity and driver.** The filled hulls of the slow path grow strictly and continuously, their capacity tends to ∞, and they have
the local growth property, so that there is a continuous driver. Here the direction of the loops is used: a loop on the left is run
clockwise and ends at its first contact from the side of the tip.
from: Q13_slow, Q13_meet; `InteractingSLE.YuanCharacterisation.exists_loewner_of_localGrowth` (or `.._of_tendstoUniformlyOn` for the path with
finitely many loops), `IGBlueprint.Lib.ExtYu.isLoewnerTrace_trR`. -/
def Q13_driver : Prop := ∀ᵐ h ∂zeroLaw, ∃ θ W, IsCapacity h θ W

/-- **Q13, the geometry**: `tourOf` satisfies all clauses of the specification.
from: Q13_slow, Q13_meet; elementary (time changes, `backTime`). -/
def Q13_tour : Prop := ∀ᵐ h ∂zeroLaw, ∀ θ W, IsCapacity h θ W → IsTour h (tourOf h θ W) ∧ Steady (tourOf h θ W)

/-- **Q13, uniqueness**: the specification determines the exploration.
from: Q13_trunk, Q13_meet, Q13_slow; `MoT.S29N0`, `IGBlueprint.Zip.Drives.unique` (a trace determines its driver; capacity time). Steps: the
order of the loops is the order of the contacts; each tour is `loopRun` up to a change of time (`once`, `onto`, `winds`); so both
paths are `slow h` up to a change of time, and capacity time removes it; then `names`, `all` fix the numbers of the excursions. -/
def TourUnique : Prop := ∀ᵐ h ∂zeroLaw, ∀ g g' : S05.Geometry, IsTour h g → IsTour h g' → g = g'

/-- **Q13, measurability**, coordinate by coordinate: `line`, `loopLayer`, `trunkAt` (Q13_trunk, Q13_loops); then `Met`, `contact`
(infima over rational times, on the event of Q13_slow); `loopChart` (kernel convergence, `P101`, `P212` for component charts);
`slow`; the time change `θ` and the driver `W` (`MoT.S29N0.measurable_cut`, hulls of a Borel curve); all coordinates of `tourOf`. All
this off a null set, which `critMap_of` replaces by the empty geometry.
from: Q13_trunk, Q13_loops, Q13_slow, Q13_driver, Q13_tour. -/
def Q13_measurable : Prop := ∃ (θ : HField → ℝ≥0 → ℝ≥0) (W : HField → ℝ≥0 → ℝ),
  (∀ᵐ h ∂zeroLaw, IsCapacity h (θ h) (W h)) ∧ AEMeasurable (fun h => tourOf h (θ h) (W h)) zeroLaw

/-- **`crit` exists.** from: Q13_tour, Q13_measurable (`critMap_of`, proved in `S44Glue.lean`). -/
def CritMap_exists : Prop := ∃ G, IsCritMap G

/-- **The loops are met in a dense set of trunk times**, so the trunk clock is determined by the full path. from: Q13_meet, S41.Q5_geometry
(every odd piece contains even pieces), or Q15_lengths and S42.Q12_pair (`Shrinks`). -/
def Q13_dense : Prop := ∀ᵐ h ∂zeroLaw, ∀ u v : ℝ≥0, u < v → ∃ n, Met h n ∧ contact h n ∈ Ioo u v

example (H : CritMap_exists) : ∀ᵐ h ∂zeroLaw, IsTour h (crit h) := (crit_spec H).2.2

end CriticalFK.S44
