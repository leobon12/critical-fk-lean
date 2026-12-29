import CriticalFK.P357Two
import CriticalFK.P357Joint
import CriticalFK.P209Nice
import CriticalFK.P220Nest
import CriticalFK.P02Restriction

/-! The two facts on the first layer hold on the sides of all walls. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P357
open S10 P202 P209

/-- Both labels occur. -/
def BothL (U : Window) (c : ℝ) (k : PlaneField) : Prop :=
  (∃ i, CellIndex U (firstLayer ⊤ (U, c, k)) i ∧ (firstLayer ⊤ (U, c, k)).label i = c - g2) ∧
    ∃ i, CellIndex U (firstLayer ⊤ (U, c, k)) i ∧ (firstLayer ⊤ (U, c, k)).label i = c + g2

/-- The layer moves with the shift by `s`. -/
def ShL (s : ℝ) (U : Window) (c : ℝ) (k : PlaneField) : Prop :=
  (firstLayer ⊤ (U, c + s, shift k s)).trace = (firstLayer ⊤ (U, c, k)).trace ∧
    ∀ n, CellIndex U (firstLayer ⊤ (U, c, k)) n →
      (firstLayer ⊤ (U, c + s, shift k s)).label n = (firstLayer ⊤ (U, c, k)).label n + s

theorem first_eq (U : Window) (c : ℝ) (k : PlaneField) : firstLayer ⊤ (U, c, k) = fl U c k :=
  firstLayer_of_le (U := ⊤) (p := (U, c, k)) le_top

theorem restr_shift (V : Window) (k : PlaneField) (s : ℝ) :
    restrictField V (shift k s) = shift (restrictField V k) s := P02.restrictField_shift_general le_top k s

theorem trace_eq {A B : Layer} (h : ∀ n, (A.trace ∩ (P201.bl n : Set ℂ)).Nonempty ↔
    (B.trace ∩ (P201.bl n : Set ℂ)).Nonempty) : A.trace = B.trace := by
  have key : ∀ {A B : Layer}, (∀ n, (A.trace ∩ (P201.bl n : Set ℂ)).Nonempty →
      (B.trace ∩ (P201.bl n : Set ℂ)).Nonempty) → A.trace ⊆ B.trace := fun {A B} h z hz => by
    by_contra hn
    obtain ⟨n, h1, h2⟩ := P201.exists_bl B.closed.isClosed.isOpen_compl hn
    obtain ⟨w, hw, hw'⟩ := h n ⟨z, hz, h1⟩
    exact h2 hw' hw
  exact Subset.antisymm (key fun n => (h n).1) (key fun n => (h n).2)

section meas
variable {X : Type} [MeasurableSpace X] {U : X → Window} {c : X → ℝ} {k : X → PlaneField}
  (h1 : U6_1a) (hU : Measurable U) (hc : Measurable c) (hk : Measurable k)
include h1 hU hc hk

theorem meas_first : Measurable fun x => firstLayer ⊤ (U x, c x, k x) :=
  (measurable_firstLayer h1.1 ⊤).comp (hU.prodMk (hc.prodMk hk))

theorem meas_ci (i : ℕ) : MeasurableSet {x | CellIndex (U x) (firstLayer ⊤ (U x, c x, k x)) i} :=
  (hU.prodMk (meas_first h1 hU hc hk)) (measurableSet_cellIndex i)

theorem meas_fl (i : ℕ) : Measurable fun x => (firstLayer ⊤ (U x, c x, k x)).label i :=
  (measurable_label_apply i).comp (meas_first h1 hU hc hk)

theorem meas_both : MeasurableSet {x | BothL (U x) (c x) (k x)} := by
  simp only [BothL, ofPred_and, ofPred_exists]
  exact (MeasurableSet.iUnion fun i => (meas_ci h1 hU hc hk i).inter
    (measurableSet_eq_fun (meas_fl h1 hU hc hk i) (hc.sub_const _))).inter
    (MeasurableSet.iUnion fun i => (meas_ci h1 hU hc hk i).inter
      (measurableSet_eq_fun (meas_fl h1 hU hc hk i) (hc.add_const _)))

theorem meas_sh (s : ℝ) : MeasurableSet {x | ShL s (U x) (c x) (k x)} := by
  have hc' : Measurable fun x => c x + s := hc.add_const _
  have hk' : Measurable fun x => shift (k x) s := (P211.meas_shift s).comp hk
  have m1 := meas_first h1 hU hc hk
  have m2 := meas_first h1 hU hc' hk'
  have e : {x | ShL s (U x) (c x) (k x)} =
      (⋂ n, {x | ((firstLayer ⊤ (U x, c x + s, shift (k x) s)).trace ∩ (P201.bl n : Set ℂ)).Nonempty ↔
        ((firstLayer ⊤ (U x, c x, k x)).trace ∩ (P201.bl n : Set ℂ)).Nonempty}) ∩
      ⋂ n, ({x | CellIndex (U x) (firstLayer ⊤ (U x, c x, k x)) n}ᶜ ∪
        {x | (firstLayer ⊤ (U x, c x + s, shift (k x) s)).label n = (firstLayer ⊤ (U x, c x, k x)).label n + s}) := by
    ext x
    simp only [ShL, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, ← imp_iff_not_or]
    exact and_congr_left fun _ => ⟨fun h n => by rw [h], fun h => trace_eq h⟩
  rw [e]
  refine (MeasurableSet.iInter fun n => ?_).inter (MeasurableSet.iInter fun n =>
    (meas_ci h1 hU hc hk n).compl.union (measurableSet_eq_fun (meas_fl h1 hU hc' hk' n)
      ((meas_fl h1 hU hc hk n).add_const _)))
  have a := m2 (P201.meas_hit (P201.bl n).isOpen)
  have b := m1 (P201.meas_hit (P201.bl n).isOpen)
  exact MeasurableSet.iff a b
end meas

/-- The facts beyond those of P209. -/
structure More (p : Bool) (J : AuxiliaryField) : Prop where
  both : ∀ W, Occurs (walls p J) W → ∀ t, pole ∉ W.side t → BothL (sideWindow W t) (W.datum t) (liftAtWall J W)
  shift : ∀ W, Occurs (walls p J) W → ∀ t, ∀ z : ℤ,
    ShL (z * commonPeriod) (sideWindow W t) (W.datum t) (liftAtWall J W)
  bdd : ∀ W, Occurs (walls p J) W → ∀ t, Bornology.IsBounded (lyr J W t).trace

theorem ae_more (ha : U6_1a) (hb : U6_1b) (hh : U6_1h) (p : Bool) : ∀ᵐ J ∂auxiliaryLaw, More p J := by
  have hno := ae_no_pole ha hb p
  have hval := ae_valid hb p
  have ms : ∀ t, Measurable fun x : Wall × PlaneField => sw t x.1 := fun t => (measurable_sw t).comp measurable_fst
  have md : ∀ t, Measurable fun x : Wall × PlaneField => x.1.datum t := fun t => (measurable_datum t).comp measurable_fst
  have a1 : ∀ t, ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W →
      (pole ∉ W.side t → BothL (sideWindow W t) (W.datum t) (liftAtWall J W)) := fun t => by
    refine ae_walls hb hh p (R := fun J W => pole ∉ W.side t → BothL (sideWindow W t) (W.datum t) (liftAtWall J W))
      (fun J W V h => by unfold sideWindow; rw [P208.sameWall_side h, P208.sameWall_datum h, P208.sameWall_liftAtWall h]) ?_
    let R : Set (Wall × PlaneField) := {x | Tame (sw t x.1) → ∀ N : ℕ, sw t x.1 ≤ (⟨ball 0 N, isOpen_ball⟩ : Window) →
      BothL (sw t x.1) (x.1.datum t) x.2}
    have hR : MeasurableSet R := by
      have e : R = {x : Wall × PlaneField | Tame (sw t x.1)}ᶜ ∪
          ⋂ N : ℕ, ({x : Wall × PlaneField | sw t x.1 ≤ (⟨ball 0 N, isOpen_ball⟩ : Window)}ᶜ ∪
            {x : Wall × PlaneField | BothL (sw t x.1) (x.1.datum t) x.2}) := by
        ext x
        simp only [R, mem_ofPred_eq, mem_union, mem_compl_iff, mem_iInter, imp_iff_not_or]
      rw [e]
      exact ((ms t) measurableSet_tame).compl.union (MeasurableSet.iInter fun N =>
        ((ms t) (Lib.N25_1.measurableSet_le_window _)).compl.union (meas_both ha (ms t) (md t) measurable_snd))
    have key := side_transfer hb p t hR fun W hW hp Q hQ hQs => by
      by_cases hT : Tame (sideWindow W t)
      · by_cases hB : Bornology.IsBounded (points (sideWindow W t))
        · have h := both_labels ha hB (side_dirichlet hW hp t) hT (W.datum t)
          rw [← hQs] at h
          filter_upwards [ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable h] with k hk _ N _
          show BothL (sw t W) (W.datum t) k
          rw [sw_eq hW]
          unfold BothL
          rw [first_eq]; exact hk
        · refine ae_of_all _ fun k _ N hN => absurd ?_ hB
          have hN' : sw t W ≤ (⟨ball 0 N, isOpen_ball⟩ : Window) := hN
          rw [sw_eq hW] at hN'
          exact (isBounded_ball (x := (0 : ℂ)) (r := N)).subset fun z hz => hN' hz
      · exact ae_of_all _ fun k h => absurd (by rwa [← sw_eq hW]) hT
    filter_upwards [key, hno, hval, ae_tame ha hb p] with x hx hp hv ht hs
    have hB := (P220.disk_jordan hv.1 hp hs).2
    obtain ⟨r, hr⟩ := hB.subset_ball 0
    obtain ⟨N, hN⟩ := exists_nat_ge r
    have h3 := hx hp (by rw [sw_eq hv.1]; exact ht t) N (by
      show sw t x.2 ≤ _
      rw [sw_eq hv.1]; exact fun z hz => ball_subset_ball hN (hr hz))
    have h4 : BothL (sw t x.2) (x.2.datum t) (liftAtWall x.1.1 x.2) := h3
    rwa [sw_eq hv.1] at h4
  have a2 : ∀ t, ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W →
      ∀ z : ℤ, ShL (z * commonPeriod) (sideWindow W t) (W.datum t) (liftAtWall J W) := fun t => by
    refine ae_walls hb hh p (R := fun J W => ∀ z : ℤ, ShL (z * commonPeriod) (sideWindow W t) (W.datum t) (liftAtWall J W))
      (fun J W V h => by unfold sideWindow; rw [P208.sameWall_side h, P208.sameWall_datum h, P208.sameWall_liftAtWall h]) ?_
    let R : Set (Wall × PlaneField) := {x | ∀ z : ℤ, ShL (z * commonPeriod) (sw t x.1) (x.1.datum t) x.2}
    have hR : MeasurableSet R := by
      simp only [R, ofPred_forall]
      exact MeasurableSet.iInter fun z => meas_sh ha (ms t) (md t) measurable_snd _
    have key := side_transfer hb p t hR fun W hW hp Q hQ hQs => by
      have h := ae_all_iff.2 fun z : ℤ => layer_shift ha (side_dirichlet hW hp t) (W.datum t) (z * commonPeriod)
      rw [← hQs] at h
      filter_upwards [ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable h] with k hk z
      show ShL _ (sw t W) (W.datum t) k
      rw [sw_eq hW]
      unfold ShL
      rw [first_eq, first_eq]
      unfold fl
      rw [restr_shift]; exact hk z
    filter_upwards [key, hno, hval] with x hx hp hv
    have h4 : ∀ z : ℤ, ShL (z * commonPeriod) (sw t x.2) (x.2.datum t) (liftAtWall x.1.1 x.2) := hx hp
    rwa [sw_eq hv.1] at h4
  have a3 : ∀ t, ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → Bornology.IsBounded (lyr J W t).trace := fun t => by
    refine ae_walls hb hh p (R := fun J W => Bornology.IsBounded (lyr J W t).trace)
      (fun J W V h => by rw [lyr_same J h]) ?_
    filter_upwards [ae_side_bounded ha hb p t, hno] with x hx hp using hx hp
  filter_upwards [a1 .left, a1 .right, a2 .left, a2 .right, a3 .left, a3 .right] with J b1 b2 b3 b4 b5 b6
  exact ⟨fun W hW t => by cases t; exacts [b1 W hW, b2 W hW], fun W hW t => by cases t; exacts [b3 W hW, b4 W hW],
    fun W hW t => by cases t; exacts [b5 W hW, b6 W hW]⟩

end CriticalFK.P357
