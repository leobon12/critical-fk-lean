import CriticalFK.P1946Sides
import CriticalFK.P1854Cells
import CriticalFK.P652Rim

/-! P1946: **the invariant of the induction** (`Track`): the branches to ALL targets which are left follow the rays of the address. It gives `P1854.State`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Side
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1946
open S07 P1854
open K13 (depth arc)
open S48 (Rim lowest)

/-- **The clause which is missing in `P1854.RayFacts`**: the ray to a target which is left starts with the two arcs
between source and target. -/
def Starts (S : Scene) (τ : Tapes) : Prop := ∀ A j, (giftAt S τ A).Left (τ A.1).1 j →
  sidePath (branchPath (ray ((giftAt S τ A).start (τ A.1).1 A.2) (giftAt S τ A).field ((giftAt S τ A).place (τ A.1).1 j))) .left 0 =
      (giftAt S τ A).place (τ A.1).1 j ∧
    sidePath (branchPath (ray ((giftAt S τ A).start (τ A.1).1 A.2) (giftAt S τ A).field ((giftAt S τ A).place (τ A.1).1 j))) .right 0 =
      1 - (giftAt S τ A).place (τ A.1).1 j

/-- Position of the target i on the rim of the birth. -/
def pos (S : Scene) (τ : Tapes) (A : Adr) (i : ℕ) : ℝ := (τ A.1).1 (giftAt S τ A).rim.birth (i+1)
/-- Length of the whole rim of the birth. -/
def whole (S : Scene) (τ : Tapes) (A : Adr) : ℝ := lenAt S τ A * (giftAt S τ A).rim.rate

structure Track (S : Scene) (τ : Tapes) (D : K13.Data) (A : Adr) (V : K13.Visit) : Prop where
  len : 0 < lenAt S τ A
  rate : 0 < (giftAt S τ A).rim.rate
  caller : Named S τ (A.1,(giftAt S τ A).rim.birth) V.caller
  goal : V.goal = (giftAt S τ A).first (τ A.1).1
  fresh : V.fresh = true ↔ BornAt S τ A
  positive : V.positive = (giftAt S τ A).plus
  up : V.up = upAt S τ A
  inside : V.part ⊆ Metric.ball 0 1
  part : (K13.quantum D.1 V.caller).embed '' V.part = emb S τ A '' Metric.ball 0 1
  area : ∀ B, MeasurableSet B → B ⊆ Metric.ball 0 1 → ∀ B' ⊆ Metric.ball (0 : ℂ) 1, emb S τ A '' B = (K13.quantum D.1 V.caller).embed '' B' →
    ((K13.quantum D.1 V.caller).disk.2.1 : Measure ℂ) B' = ENNReal.ofReal (lenAt S τ A ^ 2) * ((giftAt S τ A).disk.1.2.1 : Measure ℂ) B
  follows : ∀ i, (giftAt S τ A).Left (τ A.1).1 i → Follows (lenAt S τ A) (emb S τ A) (K13.quantum D.1 V.caller).embed V.start
    (ray ((giftAt S τ A).start (τ A.1).1 A.2) (giftAt S τ A).field ((giftAt S τ A).place (τ A.1).1 i)) (K13.branchOf D.1 V.caller i)
  arcs : ∀ i k, arc (K13.rim D.1 V.caller) (K13.target D.1 V.caller i) (K13.target D.1 V.caller k) =
    whole S τ A * Int.fract (pos S τ A k - pos S τ A i)
  sides : Sides (fun i => branchPath (K13.branchOf D.1 V.caller i)) (pos S τ A) (whole S τ A) (giftAt S τ A).rim V.start
  source : V.sourceNumber D.1 = if BornAt S τ A then (τ A.1).1 A.2 0 else 0

/-- Windows are not empty. -/
theorem gift_window (z : Germ) (τ : Tape) (a : List ℕ) : P652.Window (gift z τ a).rim := by
  induction a using List.reverseRecOn with
  | nil => exact P652.window_whole []
  | append_singleton a i ih => rw [gift_snoc]; exact P652.window_child ih _ _ _

variable {S : Scene} {τ : Tapes} {D : K13.Data} {A : Adr} {V : K13.Visit}

theorem exists_left (hN : NodesAt S τ) (A : Adr) : ∃ j, (giftAt S τ A).Left (τ A.1).1 j := by
  obtain ⟨h1, h2, h3⟩ := gift_window (S.germ A.1) (τ A.1) A.2
  exact hN.dense A.1 _ _ _ h1 h2 h3

theorem first_left (hN : NodesAt S τ) (A : Adr) : (giftAt S τ A).Left (τ A.1).1 ((giftAt S τ A).first (τ A.1).1) := by
  have h : ∃ j, (τ A.1).1 (giftAt S τ A).rim.birth (j+1) ∈ Ioo (giftAt S τ A).rim.lo (giftAt S τ A).rim.hi := exists_left hN A
  have e : (giftAt S τ A).first (τ A.1).1 = Nat.find h := dite_eq_left h
  unfold Gift.Left
  rw [e]; exact Nat.find_spec h

theorem whole_pos (T : Track S τ D A V) : 0 < whole S τ A := mul_pos T.len T.rate

/-- The branch towards the goal. -/
theorem Track.main (T : Track S τ D A V) (hN : NodesAt S τ) : Follows (lenAt S τ A) (emb S τ A) (K13.quantum D.1 V.caller).embed V.start
    (P650.br (smpAt S τ A)) (V.branch D.1) := by
  have h := T.follows _ (first_left hN A)
  rw [← T.goal] at h
  have e : P650.br (smpAt S τ A) = ray ((giftAt S τ A).start (τ A.1).1 A.2) (giftAt S τ A).field ((giftAt S τ A).place (τ A.1).1 V.goal) := by
    rw [T.goal]; exact ray_smp _ _ _
  rw [e]; exact h

theorem Track.goal_left (T : Track S τ D A V) (hN : NodesAt S τ) : pos S τ A V.goal ∈ Ioo (giftAt S τ A).rim.lo (giftAt S τ A).rim.hi := by
  rw [T.goal]; exact first_left hN A

theorem main_start (T : Track S τ D A V) (hN : NodesAt S τ) : sidePath (P650.path (smpAt S τ A)) .left 0 = (giftAt S τ A).rim.own (pos S τ A V.goal) := by
  rw [T.goal]; exact (hN.step A).target

theorem height_right (T : Track S τ D A V) (i : ℕ) : V.height D.1 .right i = whole S τ A * Int.fract (pos S τ A i - pos S τ A V.goal) := T.arcs V.goal i
theorem height_left (T : Track S τ D A V) (i : ℕ) : V.height D.1 .left i = whole S τ A * Int.fract (pos S τ A V.goal - pos S τ A i) := T.arcs i V.goal

theorem Track.spot (T : Track S τ D A V) (hN : NodesAt S τ) (i : ℕ) : V.spot D.1 i =
    if (giftAt S τ A).Left (τ A.1).1 i then some (lenAt S τ A * (giftAt S τ A).place (τ A.1).1 i) else none := by
  obtain ⟨w1, w2, w3⟩ := gift_window (S.germ A.1) (τ A.1) A.2
  have hg := T.goal_left hN
  have e1 : sInf (V.len D.1 .right '' Iic V.start) = whole S τ A * ((giftAt S τ A).rim.hi - pos S τ A V.goal) :=
    (T.sides.right V.goal hg).csInf_eq ⟨_, 0, mem_Iic.2 zero_le, rfl⟩
  have e2 : sInf (V.len D.1 .left '' Iic V.start) = whole S τ A * (pos S τ A V.goal - (giftAt S τ A).rim.lo) :=
    (T.sides.left V.goal hg).csInf_eq ⟨_, 0, mem_Iic.2 zero_le, rfl⟩
  have e3 : V.len D.1 .left V.start = whole S τ A * (pos S τ A V.goal - (giftAt S τ A).rim.origin) := by
    have h := side (T.main hN) .left 0
    rw [clk_zero] at h
    refine h.trans ?_
    show _ * sidePath (P650.path (smpAt S τ A)) .left 0 = _
    rw [main_start T hN, own_mul (L := whole S τ A) rfl]; ring
  unfold K13.Visit.spot
  rw [height_right T, height_left T, e1, e2]
  refine (spot_rule (whole_pos T) w1 w3 hg (hN.unit _ _ _) e3).trans ?_
  have e4 : lenAt S τ A * (giftAt S τ A).place (τ A.1).1 i = whole S τ A * (pos S τ A i - (giftAt S τ A).rim.origin) := by
    rw [mul_sub]; exact own_mul (L := whole S τ A) rfl _
  rw [e4]
  by_cases h : (giftAt S τ A).Left (τ A.1).1 i
  · rw [ite_eq_left h]; exact ite_eq_left h
  · rw [ite_eq_right h]; exact ite_eq_right h

/-- **The invariant gives the state.** -/
theorem Track.state (T : Track S τ D A V) (hN : NodesAt S τ) : State S τ D A V :=
  ⟨T.caller, T.goal, T.fresh, T.positive, T.up, T.inside, T.part, T.area _ Metric.isOpen_ball.measurableSet subset_rfl _ T.inside T.part.symm,
    T.main hN, T.spot hN, T.source⟩

end CriticalFK.P1946
