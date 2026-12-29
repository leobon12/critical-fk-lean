import CriticalFK.S44DefsSigned
import CriticalFK.S10StatementsCapture
import CriticalFK.P212Tame

/-! S44, statements 4: the trunk is the level line of Section 6 (`S10.branch`); new text of `S10.P5_7_line` with the corrections P228 R4 and
P212 point 4. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.S44

/-- New text of `S10.fullFanBranch`. -/
def fullFanBranch (d : S04.DiskState) (c : ℝ) (x y : ℂ) (h : Fld dWin) : S07.CriticalBranch :=
  branchInField ((d, x), y) (c * S10.heightGap) h

/-- New text of `S10.TrunkIdentity`: **the full trace is the trunk with the loops which it meets**, up to the circle. -/
def TrunkIdentity (c : ℝ) (x y : ℂ) (J : Fld dWin) : Prop :=
  let g := (signedExploration (c * S10.heightGap) x y J).geometry
  let p := S10.branch dWin c (pt x) (pt y) J
  let A := S10.fullLayer dWin c J
  pt '' range (S05.parentTrace (S07.geometricMarks x y) g) ∪ frontier (onSphere dWin) =
    p.trace ∪ (⋃ n ∈ S10.metLoops dWin A p.trace, pt '' frontier (points (S10.cell dWin A n))) ∪
      frontier (onSphere dWin)

/-- The times strictly inside an excursion (`P212.inExcursion`). -/
def inExcursion (g : S05.Geometry) : Set ℝ≥0 := {t | InTour g t}

/-- **The exploration draws the line and tours its loops**:
the path ends at `y`; off its excursions it draws the level line; each excursion runs once around ONE loop of the signed CLE4 which the
line meets, away from the past; each loop which is met is drawn. -/
def LoopTours (c : ℝ) (x y : ℂ) (J : Fld dWin) : Prop :=
  let g := (signedExploration (c * S10.heightGap) x y J).geometry
  let β := S05.parentTrace (S07.geometricMarks x y) g
  let p := S10.branch dWin c (pt x) (pt y) J
  let A := S10.fullLayer dWin c J
  Tendsto β atTop (𝓝 y) ∧
  p.trace = insert (pt y) (pt '' (β '' (inExcursion g)ᶜ)) ∧
  (∀ n a b, g.excursion n = some (a, b) →
    S05.IsLoopTour β a b ∧ Disjoint (β '' Ioo a b) (β '' Icc 0 a) ∧
    ∃ k ∈ S10.metLoops dWin A p.trace, frontier (points (S10.cell dWin A k)) = β '' Icc a b) ∧
  ∀ k ∈ S10.metLoops dWin A p.trace, ∃ n a b, g.excursion n = some (a, b) ∧
    frontier (points (S10.cell dWin A k)) = β '' Icc a b

/-- The set identity follows (proof of P212, `trunkIdentity_of_tours`). -/
theorem LoopTours.identity {c : ℝ} {x y : ℂ} {J : Fld dWin} (hy : y ∈ S04.boundaryCircle)
    (H : LoopTours c x y J) : TrunkIdentity c x y J := by
  obtain ⟨-, h1, h2, h3⟩ := H
  have hyf : pt y ∈ frontier (onSphere dWin) := by
    rw [P212.frontier_onSphere]; exact ⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩
  unfold TrunkIdentity
  dsimp only at h1 h2 h3 ⊢
  apply Subset.antisymm
  · rintro z (⟨_, ⟨t, rfl⟩, rfl⟩ | hz)
    · by_cases ht : t ∈ inExcursion (signedExploration (c * S10.heightGap) x y J).geometry
      · obtain ⟨n, a, b, hn, hab⟩ := ht
        obtain ⟨-, -, k, hk, e⟩ := h2 n a b hn
        exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨k, hk, mem_image_of_mem _ (e ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hab))⟩))
      · exact Or.inl (Or.inl (h1 ▸ Or.inr (mem_image_of_mem _ (mem_image_of_mem _ ht))))
    · exact Or.inr hz
  · rintro z ((hz | hz) | hz)
    · rw [h1] at hz
      rcases hz with rfl | ⟨_, ⟨t, -, rfl⟩, rfl⟩
      · exact Or.inr hyf
      · exact Or.inl ⟨_, mem_range_self t, rfl⟩
    · obtain ⟨k, hk, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨n, a, b, -, e⟩ := h3 k hk
      rw [e] at hz
      exact Or.inl (image_mono (image_subset_range _ _) hz)
    · exact Or.inr hz

/-- **The trace** (first clause of `S10.P5_7_line`), for marks with any law independent of the field.
from: CritMap_exists (`IsTour`: `far`, `off`, `tours`, `all`; disjoint from the past because the tour starts at the FIRST contact and the loops are
disjoint), Q13_chart (line and loops are those of the disk), Q13_trunk, Q13_loops, `geometry_eq`. -/
def Line_trace : Prop := ∀ c : ℝ, ∀ ν : Measure (ℂ × ℂ), IsProbabilityMeasure ν →
  (∀ᵐ e ∂ν, e.1 ∈ S04.boundaryCircle ∧ e.2 ∈ S04.boundaryCircle ∧ e.1 ≠ e.2) →
    ∀ᵐ w ∂ν.prod (gffLaw dWin (fun _ => c * S10.heightGap)), LoopTours c w.1.1 w.1.2 w.2

/-- **The trunk** (second clause; `P228.TrunkIsLevelLine`): the trunk of the full branch, in its length clock, is the directed line `S10.branch`.
from: CritMap_exists, Q13_chart; `CompletedSimpleTrunk` and the clock of P5_3_mixed, which holds for the disk with each pair of marks by
`ReadableMarks` (the quantum clock is a continuous strictly increasing function of the trunk time). -/
def Line_trunk : Prop := ∀ P : Measure S10.MarkSample, S10.OrdinaryMarks P → S10.ReadableMarks P → ∀ c : ℝ,
  ∀ᵐ w ∂P.prod (gffLaw dWin (fun _ => c * S10.heightGap)), ∀ j,
    let b := fullFanBranch w.1.1 c w.1.2.1 (w.1.2.2 j) w.2
    S10.branch dWin c (pt w.1.2.1) (pt (w.1.2.2 j)) w.2 = Curve.ofFun fun u =>
      pt (S07.completedTrunk b (u.toNNReal * b.exploration.lifetime.toNNReal))

/-- **New `S10.P5_7_line`.** from: Line_trace, Line_trunk. -/
def P5_7_line : Prop := Line_trace ∧ Line_trunk

end CriticalFK.S44
