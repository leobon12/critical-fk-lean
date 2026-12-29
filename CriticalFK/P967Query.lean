import CriticalFK.P967Actual
import CriticalFK.P962
import CriticalFK.P661Caller
import CriticalFK.S48DefsFan
import CriticalFK.P1162Scale

/-! P967: the path of one node of a query in a critical disk. Three statements (the walk alone,
domination of the word of a node, size of the node) give compact containment, uniformly in
the perimeter of the disk. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P967
open I01

/-- The caller at which the tree with number `k` of a disk starts. -/
def queryStart {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) (u : Seeds) (k : ℕ) :
    FanCaller (ST1.representative J.sample.1) :=
  match k with
  | 0 => freshCaller (J.sample,u) J.interior true
  | j+1 => diskQueryCaller J u (diskEntryQuery j)

/-- Is there a target; split; word of the node `a` of the tree `k`. -/
def nodeRecord (x : S48.FanInput) (k : ℕ) (a : S12.Address) :
    Option (Bool × S08.SideLengths × List F14.Step) :=
  match joinedDisk x.1.2 with
  | none => none
  | some J => (descendCaller (J.sample,x.2) (queryStart J x.2 k) a).map fun c =>
      ((c.target (J.sample,x.2)).isSome,S48.callerSplit (J.sample,x.2) c,
        S48.callerSteps (J.sample,x.2) c)

/-- On the way to `a` the tree enters the survivor of a finished route, and this survivor has
perimeter above `M`. Its disk is not critical: it is conditioned to have no admissible step. -/
def SurvivorAbove (x : S48.FanInput) (k : ℕ) (a : S12.Address) (M : ℕ) : Prop :=
  ∃ J, joinedDisk x.1.2 = some J ∧ ∃ (a' : S12.Address) (i : ℕ) (r : S12.Address),
    a = a' ++ i :: r ∧ ∃ d e, descendCaller (J.sample,x.2) (queryStart J x.2 k) a' = some d ∧
      terminalCaller (J.sample,x.2) d = some e ∧
      (callerChildren (J.sample,x.2) d)[i]? = some e ∧ M < e.disk.filling.1

/-- The path of side lengths of a word. -/
def routePath (P : ℝ) (r : S08.SideLengths × List F14.Step) : S12.SidePath :=
  P661.sidesPath P fun i => (S08.runLengths r.1 (r.2.take i)).getD r.1

theorem callerPath_route {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) (P : ℝ) :
    callerPath x c P = routePath P (S48.callerSplit x c,S48.callerSteps x c) := by
  rw [P661.callerPath_eq]
  unfold routePath
  simp only [P661.callerSides_run, Option.getD_some]

theorem diskTree_path (x : S48.FanInput) (P unit : ℝ) (k : ℕ) (a : S12.Address) :
    nodePath (diskTree x.1 x.2 P unit k a) =
      ((nodeRecord x k a).map fun r => routePath P r.2).getD restPath := by
  unfold nodeRecord diskTree
  cases k with
  | zero =>
    simp only [diskFreshTree]
    cases h : joinedDisk x.1.2 with
    | none => rfl
    | some J =>
      simp only [queryStart]
      cases h2 : descendCaller (J.sample,x.2) (freshCaller (J.sample,x.2) J.interior true) a with
      | none => rfl
      | some c => exact callerPath_route _ c P
  | succ j =>
    simp only [diskQueryTree]
    cases h : joinedDisk x.1.2 with
    | none => rfl
    | some J =>
      simp only [queryStart]
      cases h2 : descendCaller (J.sample,x.2) (diskQueryCaller J x.2 (diskEntryQuery j)) a with
      | none => rfl
      | some c => exact callerPath_route _ c P

theorem record_no_target {x : S48.FanInput} {k : ℕ} {a : S12.Address} {r}
    (h : nodeRecord x k a = some (false,r)) : r.2 = [] := by
  unfold nodeRecord at h
  cases h1 : joinedDisk x.1.2 with
  | none => simp [h1] at h
  | some J =>
    simp only [h1, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨c, -, h2, h3⟩ := h
    rw [← h3]
    have h4 : c.target (J.sample,x.2) = none := by simpa using h2
    simp [S48.callerSteps, callerTrace, h4]

/-- The constant paths in a box. -/
def boxPaths (R : ℝ) : Set S12.SidePath :=
  (fun v : EuclideanSpace ℝ (Fin 2) => GMCTilings.stepPath (d := 2) 0 fun _ => v) '' Metric.closedBall 0 R

/-- The walk alone, uniformly over all splits which are not pinched. (Without this condition the statement is false:
from the sides (P,0) the conditioned walk ends at once; found and refuted by P1661.) -/
def RoutesTight : Prop :=
  ∀ P : ℕ → ℝ, (∀ j, 0 < P j) → Tendsto P atTop atTop → ∀ (K : ℝ) (L : ℕ) (η : ℝ≥0∞), 0 < η →
    ∃ S : Set S12.SidePath, IsCompact S ∧ ∀ᶠ j in atTop,
      ∀ b : S08.SideLengths, (b.perimeter:ℝ) ≤ K * P j → (∀ s, b.perimeter ≤ L * (b.get s + 1)) →
        S08.peelingSequenceLaw b {s | routePath (P j) (b,S48.stopWord s) ∉ S} ≤ η

/-- Given its split the word of a node is a peeling word, up to a constant for small survivors. -/
def WordsDominated : Prop :=
  ∀ (k : ℕ) (a : S12.Address) (M : ℕ), ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ (n : ℕ) (A : Set (S08.SideLengths × List F14.Step)) (t : ℝ≥0∞),
      (∀ b, S08.peelingSequenceLaw b {s | (b,S48.stopWord s) ∈ A} ≤ t) →
      S48.fanLaw n {x | ¬ SurvivorAbove x k a M ∧ ∃ r ∈ A, nodeRecord x k a = some (true,r)} ≤ C * t

/-- Nodes are not much larger than the disk, the splits of nodes with a target are not pinched, and survivors on the
way to them are small. -/
def SizesGood : Prop :=
  ∀ (k : ℕ) (a : S12.Address) (η : ℝ≥0∞), 0 < η → ∃ M L : ℕ, ∀ n : ℕ,
    S48.fanLaw n {x | SurvivorAbove x k a M ∨ ∃ t r, nodeRecord x k a = some (t,r) ∧
      (L * (n+1) < r.1.perimeter ∨ t = true ∧ ∃ s, L * (r.1.get s + 1) < r.1.perimeter)} ≤ η

/-- Compact containment for one node, uniformly in the perimeter. -/
def QueryPaths : Prop :=
  ∀ P : ℕ → ℝ, (∀ j, 0 < P j) → Tendsto P atTop atTop → ∀ (K : ℝ) (k : ℕ) (a : S12.Address)
    (η : ℝ≥0∞), 0 < η → ∃ S : Set S12.SidePath, IsCompact S ∧ ∀ᶠ j in atTop, ∀ n : ℕ,
      (n:ℝ) ≤ K * P j → S48.fanLaw n {x | nodePath
        (diskTree x.1 x.2 (P j) (pairAreaUnit (P j)) k a) ∉ S} ≤ η

end CriticalFK.P967
