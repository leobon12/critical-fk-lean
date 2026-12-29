import CriticalFK.P1140Plan
import CriticalFK.P1139Bdry
import CriticalFK.P1138
import CriticalFK.P1017Geometry
import CriticalFK.P1202Green

/-! P1202: one good sample. The carpet, the labels, the mean and the variance on the side of a wall
which contains the pole, read at the direct parent. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1202
open S10 P202 P209 P801 P1086 P1140

/-- The deterministic facts about one sample. -/
structure Good (p : Bool) (ω : WallSample) : Prop where
  valid : ValidSystem p ω.2
  noPole : ∀ W, Occurs ω.2 W → pole ∉ W.loop.trace
  lift : ∀ W, Occurs ω.2 W → LiftAtWall ω.1 W (liftAtWall ω.1 W)
  inner : ∀ W, Occurs ω.2 W → ∀ t, pole ∉ W.side t → InnerGood (ω, W) t
  root : RootExhaustion pole ω.2

/-- The other pieces beside `W` on the side `t` of the parent `P`. -/
def sib (S : WallSystem) (P : Wall) (t : Side) (W : Wall) : Set Sph :=
  {z | ∃ V u, DirectChild S P t V ∧ V.side u ⊆ P.side t ∧ V.loop ≠ W.loop ∧ z ∈ V.side u}

namespace Good
variable {p : Bool} {ω : WallSample} (H : Good p ω)
include H

theorem val {W : Wall} (hW : Occurs ω.2 W) : W.Valid := valid_of H.valid hW

theorem not_both {W : Wall} (hW : Occurs ω.2 W) {s : Side} (hs : pole ∈ W.side s) :
    pole ∉ W.side s.opp := fun h => (sides (H.val hW) s).disj.le_bot ⟨hs, h⟩

theorem trace {W : Wall} (hW : Occurs ω.2 W) (s : Side) :
    (carpetLayer (ω, W) s).trace = pt ⁻¹' sideCarpet ω.2 W s :=
  carpetLayer_trace (x := (ω, W)) H.valid hW s

theorem image {W : Wall} (hW : Occurs ω.2 W) (s : Side) :
    sideCarpet ω.2 W s \ {pole} = pt '' (carpetLayer (ω, W) s).trace :=
  (carpetLayer_image (x := (ω, W)) H.valid hW s).symm

theorem label {W : Wall} (hW : Occurs ω.2 W) (s : Side) (n : ℕ) :
    (carpetLayer (ω, W) s).label n = carpetLabel (ω, W) s n := by
  have hc := (P208.sideCarpet_closed H.valid hW (t := s)).preimage OnePoint.continuous_coe
  unfold carpetLayer
  split_ifs with h
  · rfl
  · exact (h hc).elim

theorem label_child {W : Wall} (hW : Occurs ω.2 W) {s : Side} {n : ℕ} {q : Wall × Side}
    (hq : ChildAt (ω, W) s n q) :
    (carpetLayer (ω, W) s).label n = realSideMean (liftAtWall ω.1 W) q.1 q.2 := by
  have hex : ∃ q, ChildAt (ω, W) s n q := ⟨q, hq⟩
  rw [H.label hW, carpetLabel, ite_eq_left hex, carpetChild, dite_eq_left hex,
    P1138.childAt_unique (x := (ω, W)) H.valid hW (Classical.choose_spec hex) hq]

theorem label_none {W : Wall} (hW : Occurs ω.2 W) {s : Side} {n : ℕ}
    (hq : ¬ ∃ q, ChildAt (ω, W) s n q) : (carpetLayer (ω, W) s).label n = 0 := by
  rw [H.label hW, carpetLabel, ite_eq_right hq]

/-- The mean on a piece is the height of the piece. -/
theorem mean_child {W : Wall} (hW : Occurs ω.2 W) {s : Side} {V : Wall} {u : Side}
    (hV : DirectChild ω.2 W s V) (hu : V.side u ⊆ W.side s) {z : ℂ} (hz : pt z ∈ V.side u) :
    layerMean (sideWindow W s) (carpetLayer (ω, W) s) z =
      realSideMean (liftAtWall ω.1 W) V u := by
  obtain ⟨i, hi, he, hzi⟩ := P208.cell_of_child H.valid hW (H.image hW s) hV hu hz
  rw [layerMean_of_mem hzi]
  refine H.label_child hW (q := (V, u)) ⟨hV, hu, ?_⟩
  have h1 : rationalPoint i ∈ points (cell (sideWindow W s) (carpetLayer (ω, W) s) i) := by
    rw [P202.points_cell hi]; exact mem_connectedComponentIn hi.1
  rw [he, points_sideWindow (H.val hV.1)] at h1
  exact h1

theorem self_mean {W : Wall} (hW : Occurs ω.2 W) (s : Side) :
    realSideMean (liftAtWall ω.1 W) W s = W.datum s := by
  obtain ⟨φ, hφ⟩ := P205.exists_unit
  have h1 := (P205.actualLevel_eq (H.val hW) (H.lift W hW).1 (H.lift W hW) hφ).2
  unfold realSideMean Wall.datum
  rw [h1, sub_self, add_zero]

/-- One constant between the lifts at two walls. -/
theorem lift_gap {W P : Wall} (hW : Occurs ω.2 W) (hP : Occurs ω.2 P) :
    ∃ e : ℝ, (∀ φ : PlaneTest, liftAtWall ω.1 W φ = liftAtWall ω.1 P φ - e * mass φ) ∧
      ∀ V, Occurs ω.2 V → ∀ u, realSideMean (liftAtWall ω.1 W) V u =
        realSideMean (liftAtWall ω.1 P) V u - e := by
  obtain ⟨a, ha⟩ := P205.lift_eq (H.lift W hW).1
  obtain ⟨b, hb⟩ := P205.lift_eq (H.lift P hP).1
  have h1 : ∀ φ : PlaneTest, liftAtWall ω.1 W φ = liftAtWall ω.1 P φ -
      ((b : ℝ) * commonPeriod - a * commonPeriod) * mass φ := by
    intro φ
    rw [ha, hb, Lib.N25_2Pin.shift_apply, Lib.N25_2Pin.shift_apply]; ring
  refine ⟨_, h1, fun V hV u => ?_⟩
  obtain ⟨φ, hφ⟩ := P205.exists_unit
  have h2 := P1017.actualLevel_change_lift (H.lift P hP).1 (H.lift W hW).1 (H.val hV)
    (H.lift V hV) hφ
  rw [h1, hφ] at h2
  unfold realSideMean sideHeight
  rw [h2]; ring

section par
variable {W P : Wall} {s t : Side} (h : Par ω.2 W s P t)
include h

omit H in
theorem q_side {q : Wall × Side} (hq1 : q.1 = W) (hq : q.1.side q.2 ⊆ P.side t) : q.2 = s.opp := by
  rcases side_cases s q.2 with h1 | h1
  · exact absurd (hq (by rw [hq1, h1]; exact h.out)) h.inn
  · exact h1

/-- The cell of `W` in the carpet of its parent. -/
theorem exists_index : ∃ i, CellIndex (sideWindow P t) (carpetLayer (ω, P) t) i ∧
    cell (sideWindow P t) (carpetLayer (ω, P) t) i = sideWindow W s.opp ∧
    W = cellWall (P.datum t) (sideWindow P t) (carpetLayer (ω, P) t) i ∧
    realSideMean (liftAtWall ω.1 P) W s = P.datum t := by
  have hW := h.child.1
  obtain ⟨n, hn⟩ := exists_rp (side_open (H.val hW) s.opp) (sides (H.val hW) s).connB.nonempty
  obtain ⟨i, hi, he, -⟩ := P208.cell_of_child H.valid h.occ (H.image h.occ t) h.child
    (h.inner_sub H.valid H.noPole) hn
  obtain ⟨q, hq, h1, h2⟩ := (H.inner P h.occ t h.inn).child i hi
  have h3 : rationalPoint i ∈ points (cell (sideWindow P t) (carpetLayer (ω, P) t) i) := by
    rw [P202.points_cell hi]; exact mem_connectedComponentIn hi.1
  rw [he, points_sideWindow (H.val hW)] at h3
  have h4 : q = (W, s.opp) := P1138.childAt_unique (x := (ω, P)) H.valid h.occ hq
    ⟨h.child, h.inner_sub H.valid H.noPole, h3⟩
  subst h4
  rw [opp_opp] at h2
  exact ⟨i, hi, he, h1, h2⟩

/-- The two lifts and all heights differ by `P.datum t - W.datum s`. -/
theorem gap : (∀ φ : PlaneTest, liftAtWall ω.1 W φ =
      liftAtWall ω.1 P φ - (P.datum t - W.datum s) * mass φ) ∧
    ∀ V, Occurs ω.2 V → ∀ u, realSideMean (liftAtWall ω.1 W) V u =
      realSideMean (liftAtWall ω.1 P) V u - (P.datum t - W.datum s) := by
  obtain ⟨e, h1, h2⟩ := H.lift_gap h.child.1 h.occ
  obtain ⟨i, -, -, -, h3⟩ := H.exists_index h
  have h4 := h2 W h.child.1 s
  rw [H.self_mean h.child.1, h3] at h4
  have h5 : e = P.datum t - W.datum s := by linarith
  rw [← h5]
  exact ⟨h1, h2⟩

theorem hol_outer : hol ω.2 W s = P.side t.opp ∪ sib ω.2 P t W := by
  have hW := h.child.1
  ext z
  constructor
  · rintro ⟨V, u, hV, hz⟩
    obtain ⟨X, v, hX, hXc, hs⟩ := exists_child H.valid hW hV
    rcases h.child_cases H.valid H.noPole hXc hX.2.2 with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl (hs hz)
    · exact Or.inr ⟨X, v, h1, h2, h3, hs hz⟩
  · rintro (hz | ⟨V, u, h1, h2, h3, hz⟩)
    · exact ⟨P, t.opp, inn_of_child H.valid hW (h.parent_child H.valid H.noPole)
        (subset_union_left.trans (h.parent_sub H.valid H.noPole)), hz⟩
    · obtain ⟨h4, h5⟩ := h.sibling_child H.valid H.noPole h1 h2 h3
      exact ⟨V, u, inn_of_child H.valid hW h4 h5, hz⟩

theorem hol_inner : hol ω.2 P t = sib ω.2 P t W ∪ W.side s.opp := by
  have hin := h.inner_sub H.valid H.noPole
  ext z
  constructor
  · rintro ⟨V, u, hV, hz⟩
    obtain ⟨X, v, hX, hXc, hs⟩ := exists_child H.valid h.occ hV
    by_cases he : X.loop = W.loop
    · obtain rfl := P208.occurs_eq_of_loop_eq H.valid hXc.1 h.child.1 he
      rw [P208.inner_side_unique (H.val h.occ) (H.val hX.1) hX.2.2 hin] at hs
      exact Or.inr (hs hz)
    · exact Or.inl ⟨X, v, hXc, hX.2.2, he, hs hz⟩
  · rintro (⟨V, u, h1, h2, h3, hz⟩ | hz)
    · exact ⟨V, u, inn_of_child H.valid h.occ h1 h2, hz⟩
    · exact ⟨W, s.opp, inn_of_child H.valid h.occ h.child hin, hz⟩

omit H h in
theorem sib_sub : sib ω.2 P t W ⊆ P.side t := by
  rintro z ⟨V, u, -, h2, -, hz⟩; exact h2 hz

theorem sib_inner : Disjoint (sib ω.2 P t W) (W.side s.opp) := by
  rw [disjoint_left]
  rintro z ⟨V, u, h1, h2, h3, hz⟩ hz'
  exact (P208.child_sides_disjoint H.valid h.occ h1 h.child h2
    (h.inner_sub H.valid H.noPole) h3).le_bot ⟨hz, hz'⟩

omit h in
theorem sib_open : IsOpen (sib ω.2 P t W) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro z ⟨V, u, h1, h2, h3, hz⟩
  exact ⟨V.side u, fun w hw => ⟨V, u, h1, h2, h3, hw⟩, side_open (H.val h1.1) u, hz⟩

/-- **The carpet layer on the side with the pole.** -/
theorem outer_label (n : ℕ) : (carpetLayer (ω, W) s).label n =
    if pt (rationalPoint n) ∈ P.side t.opp then P.datum t.opp - (P.datum t - W.datum s)
    else if pt (rationalPoint n) ∈ W.side s.opp then 0
    else if pt (rationalPoint n) ∈ hol ω.2 P t then
      (carpetLayer (ω, P) t).label n - (P.datum t - W.datum s) else 0 := by
  have hW := h.child.1
  split_ifs with h1 h2 h3
  · rw [H.label_child hW (q := (P, t.opp)) ⟨h.parent_child H.valid H.noPole,
      subset_union_left.trans (h.parent_sub H.valid H.noPole), h1⟩, (H.gap h).2 P h.occ,
      H.self_mean h.occ]
  · refine H.label_none hW ?_
    rintro ⟨q, hq⟩
    exact (sides (H.val hW) s).disj.le_bot ⟨hq.2.1 hq.2.2, h2⟩
  · rw [H.hol_inner h] at h3
    obtain ⟨V, u, h4, h5, h6, hz⟩ := h3.resolve_right h2
    obtain ⟨h7, h8⟩ := h.sibling_child H.valid H.noPole h4 h5 h6
    rw [H.label_child hW (q := (V, u)) ⟨h7, h8, hz⟩, (H.gap h).2 V h4.1,
      H.label_child h.occ (q := (V, u)) ⟨h4, h5, hz⟩]
  · refine H.label_none hW ?_
    rintro ⟨q, hq⟩
    have h4 : pt (rationalPoint n) ∈ hol ω.2 W s :=
      ⟨q.1, q.2, inn_of_child H.valid hW hq.1 hq.2.1, hq.2.2⟩
    rw [H.hol_outer h] at h4
    refine h3 ?_
    rw [H.hol_inner h]
    exact Or.inl (h4.resolve_left h1)

theorem outer_trace : (carpetLayer (ω, W) s).closed = (carpetLayer (ω, P) t).closed := by
  refine TopologicalSpace.Closeds.ext ?_
  show (carpetLayer (ω, W) s).trace = (carpetLayer (ω, P) t).trace
  rw [H.trace h.child.1, H.trace h.occ, h.carpet_eq H.valid H.noPole]

end par

theorem off_eq {W : Wall} (hW : Occurs ω.2 W) (s : Side) :
    points (sideWindow W s) \ (carpetLayer (ω, W) s).trace = pt ⁻¹' hol ω.2 W s := by
  rw [← points_offL]; exact P208.carpet_off_eq H.valid hW (H.image hW s)

end Good
end CriticalFK.P1202
