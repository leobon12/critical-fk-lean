import CriticalFK.P1140Plan
import CriticalFK.P1139Bdry
import CriticalFK.P1138
import CriticalFK.P212Layer

/-! P1202: the wall around a cell and the carpet layer seen from it are Borel functions of the
parent wall and its layer. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1202
open S10 P202 P209 P1140

/-- A window which is replaced by the empty one if it is unbounded. -/
def bw (V : Window) : Window := if ∃ n : ℕ, points V ⊆ Metric.closedBall 0 n then V else ⊥

theorem bw_bounded (V : Window) : Bornology.IsBounded (points (bw V)) := by
  unfold bw
  split_ifs with h
  · obtain ⟨n, hn⟩ := h; exact Metric.isBounded_closedBall.subset hn
  · exact Bornology.isBounded_empty

theorem bw_eq {V : Window} (h : Bornology.IsBounded (points V)) : bw V = V := by
  obtain ⟨r, hr⟩ := h.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_ge r
  exact ite_eq_left ⟨n, hr.trans (Metric.closedBall_subset_closedBall hn)⟩

theorem measurable_bw : Measurable bw := by
  refine Measurable.ite ?_ measurable_id measurable_const
  have e : {V : Window | ∃ n : ℕ, points V ⊆ Metric.closedBall 0 n} =
      ⋃ n : ℕ, {V : Window | ((Metric.closedBall (0 : ℂ) n)ᶜ ∩ points V).Nonempty}ᶜ := by
    ext V
    simp only [mem_ofPred_eq, mem_iUnion, mem_compl_iff, not_nonempty_iff_eq_empty]
    refine exists_congr fun n => ?_
    rw [← disjoint_iff_inter_eq_empty, disjoint_compl_left_iff_subset]
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (meas_hit_window Metric.isClosed_closedBall.isOpen_compl).compl

theorem measurable_wall {X : Type*} [MeasurableSpace X] {a : X → ST3.Loop} {b : X → Sph} {c : X → ℤ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable fun x => (⟨a x, b x, c x⟩ : Wall) :=
  measurable_comap_iff.2 (ha.prodMk (hb.prodMk hc))

/-- The wall around cell `i` on the side `t`. -/
def childWall (t : Side) (i : ℕ) (y : Wall × Layer) : Wall :=
  cellWall (y.1.datum t) (bw (sideWindow y.1 t)) y.2 i

theorem measurable_bwSide (t : Side) : Measurable fun W : Wall => bw (sideWindow W t) :=
  Measurable.comp (g := bw) (f := fun W : Wall => sideWindow W t) measurable_bw
    (P1138.measurable_sideWindow t)

theorem measurable_cellOf (i : ℕ) {f : Wall × Layer → Window} (hf : Measurable f) :
    Measurable fun y : Wall × Layer => cell (f y) y.2 i :=
  Measurable.comp (g := fun p : Window × Layer => cell p.1 p.2 i) (f := fun y => (f y, y.2))
    (measurable_cell i) (hf.prodMk measurable_snd)

attribute [local irreducible] bw

theorem measurable_cellAt (t : Side) (i : ℕ) :
    Measurable fun y : Wall × Layer => cell (bw (sideWindow y.1 t)) y.2 i :=
  measurable_cellOf i ((measurable_bwSide t).comp measurable_fst)

theorem measurable_cellLoop (t : Side) (i : ℕ) : Measurable fun y : Wall × Layer =>
    P38.compactJordanReader (P38.windowBoundary (cell (bw (sideWindow y.1 t)) y.2 i)) :=
  P38.measurable_windowBoundaryLoop (measurable_cellAt t i) fun y =>
    (bw_bounded (sideWindow y.1 t)).subset (cell_le' _ _ _)

theorem measurable_low (t : Side) : Measurable fun y : Wall × Layer => y.1.datum t :=
  (measurable_datum t).comp measurable_fst

theorem measurable_lab (i : ℕ) : Measurable fun y : Wall × Layer => y.2.label i :=
  (measurable_label_apply i).comp measurable_snd

theorem measurable_cellPoint (t : Side) (i : ℕ) : Measurable fun y : Wall × Layer =>
    if y.1.datum t < y.2.label i then (pole : Sph) else pt (rationalPoint i) :=
  Measurable.ite (measurableSet_lt (measurable_low t) (measurable_lab i))
    measurable_const measurable_const

theorem measurable_cellLevel (t : Side) (i : ℕ) : Measurable fun y : Wall × Layer =>
    P203.midpointResidue (y.1.datum t) (y.2.label i) := by
  have h1 : Measurable fun y : Wall × Layer => ⌊(y.1.datum t + y.2.label i) / (2 * heightGap)⌋ :=
    (((measurable_low t).add (measurable_lab i)).div_const _).floor
  exact (measurable_of_countable fun k : ℤ => k % 4).comp h1

theorem measurable_childWall (t : Side) (i : ℕ) : Measurable (childWall t i) :=
  measurable_wall (measurable_cellLoop t i) (measurable_cellPoint t i) (measurable_cellLevel t i)

/-- The layer on the side `s` of the wall around cell `i`, if the heights are lowered by `d`. -/
def outerLayer (t s : Side) (i : ℕ) (d : ℝ) (y : Wall × Layer) : Layer :=
  ⟨y.2.closed, fun n =>
    if pt (rationalPoint n) ∈ y.1.side t.opp then y.1.datum t.opp - d
    else if pt (rationalPoint n) ∈ (childWall t i y).side s.opp then 0
    else if rationalPoint n ∈ points (offL (sideWindow y.1 t) y.2) then y.2.label n - d else 0⟩

theorem measurable_offSide (t : Side) :
    Measurable fun y : Wall × Layer => offL (sideWindow y.1 t) y.2 :=
  measurable_offL.comp (((P1138.measurable_sideWindow t).comp measurable_fst).prodMk measurable_snd)

theorem measurable_outerLayer (t s : Side) (i : ℕ) (d : ℝ) : Measurable (outerLayer t s i d) := by
  refine P212.measurable_layer_of (fun O hO => measurable_snd (measurable_layer_hit hO)) fun n => ?_
  refine Measurable.ite (measurable_fst (measurableSet_side _ _))
    (((measurable_datum _).comp measurable_fst).sub_const d) ?_
  refine Measurable.ite (measurable_childWall t i (measurableSet_side _ _)) measurable_const ?_
  exact Measurable.ite ((measurable_offSide t) (P201.meas_mem _))
    (((measurable_label_apply n).comp measurable_snd).sub_const d) measurable_const

/-- The records of the parent which lead to the record `C` of a child, for the side `t`, the cell
`i` and the shift `k`. -/
def parentSet (φ : PlaneTest) (C : Set (Wall × Layer)) (s t : Side) (i : ℕ) (k : ℤ) :
    Set (Wall × Layer) :=
  {y | pole ∉ y.1.side t ∧ CellIndex (sideWindow y.1 t) y.2 i ∧ pole ∈ (childWall t i y).side s ∧
    y.1.datum t - (childWall t i y).datum s = k * heightGap ∧
    (childWall t i y, outerLayer t s i (k * heightGap) y) ∈ C ∧
    tsupport φ ⊆ points (offL (sideWindow y.1 t) y.2 ⊔ sideWindow y.1 t.opp)}

theorem measurableSet_parentSet (φ : PlaneTest) {C : Set (Wall × Layer)} (hC : MeasurableSet C)
    (s t : Side) (i : ℕ) (k : ℤ) : MeasurableSet (parentSet φ C s t i k) := by
  have hw := measurable_childWall t i
  have hs : ∀ u, Measurable fun y : Wall × Layer => sideWindow y.1 u := fun u =>
    (P1138.measurable_sideWindow u).comp measurable_fst
  have hsup : Measurable fun y : Wall × Layer =>
      offL (sideWindow y.1 t) y.2 ⊔ sideWindow y.1 t.opp := by
    have h1 := P1138.measurable_iSup_window (U := fun (b : Bool) (y : Wall × Layer) =>
      if b then offL (sideWindow y.1 t) y.2 else sideWindow y.1 t.opp) fun b => by
        cases b
        · simpa using hs t.opp
        · simpa using measurable_offSide t
    convert h1 using 1
    funext y
    rw [iSup_bool_eq]; simp
  refine (measurable_fst (P1139.measurableSet_pole_side t)).compl.inter ?_
  refine (((hs t).prodMk measurable_snd) (measurableSet_cellIndex i)).inter ?_
  refine (hw (P1139.measurableSet_pole_side s)).inter ?_
  refine (measurableSet_eq_fun (((measurable_datum t).comp measurable_fst).sub
    ((measurable_datum s).comp hw)) measurable_const).inter ?_
  exact ((hw.prodMk (measurable_outerLayer t s i _)) hC).inter
    (hsup (MoT.S05M2.meas_sub φ.hasCompactSupport.isCompact))

end CriticalFK.P1202
