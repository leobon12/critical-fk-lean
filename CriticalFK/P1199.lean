import CriticalFK.P1199Defs
import CriticalFK.P201Signs

/-! P1199: at a counted wall of the sphere the facts about the walls in a ball give `P1140.InnerGood`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1199
open S10 P202 P209 P38 P203 P801 P1086 P1139

theorem sideCarpet_congr {n : ℕ} {S S' : WallSystem} (h : locW n S = locW n S') {P : Wall} {t : Side}
    (hP : P.side t ⊆ S43.disk ((n : ℝ) + 1)) : sideCarpet S P t = sideCarpet S' P t := by
  have e : ∀ V, DirectChild S P t V = DirectChild S' P t V := fun V =>
    propext ⟨child_congr h hP, child_congr h.symm hP⟩
  unfold sideCarpet
  simp only [e]

theorem Facts.congr {p : Bool} {n : ℕ} {S S' : WallSystem} (hS : ValidSystem p S) (h : locW n S = locW n S')
    {J : LocalAuxiliaryField (fieldBall n)} (hJ : Facts n J S) : Facts n J S' := by
  obtain ⟨k, hk, κ, h1⟩ := hJ
  refine ⟨k, hk, κ, fun W hW t ht => ?_⟩
  have hW' : W ∈ locW n S := h.ge hW
  have hs := inner_sub_disk (valid_of hS hW'.1) hW'.2 ht
  obtain ⟨h2, h3⟩ := h1 W hW' t ht
  refine ⟨h2, h3.comp, h3.small, by rw [h3.trace, sideCarpet_congr h hs], fun i hi => ?_⟩
  obtain ⟨q, hq, hr⟩ := h3.child i hi
  exact ⟨q, child_congr h hs hq, hr⟩

theorem layer_label {p : Bool} {x : PalmSample} (hS : ValidSystem p x.1.2) (hW : Occurs x.1.2 x.2) (t : Side)
    (n : ℕ) : (carpetLayer x t).label n = carpetLabel x t n := by
  have hc := (P208.sideCarpet_closed hS hW (t := t)).preimage OnePoint.continuous_coe
  unfold carpetLayer
  split_ifs with h
  · rfl
  · exact (h hc).elim

theorem label_of_child {p : Bool} {x : PalmSample} (hS : ValidSystem p x.1.2) (hW : Occurs x.1.2 x.2) {t : Side}
    {n : ℕ} {q : Wall × Side} (hq : ChildAt x t n q) :
    (carpetLayer x t).label n = realSideMean (liftAtWall x.1.1 x.2) q.1 q.2 := by
  have hex : ∃ q, ChildAt x t n q := ⟨q, hq⟩
  rw [layer_label hS hW, carpetLabel, ite_eq_left hex, carpetChild, dite_eq_left hex,
    P1138.childAt_unique hS hW (Classical.choose_spec hex) hq]

theorem innerGood {p : Bool} {x : WallSample} (H : Sph1 p x)
    (hF : ∀ n, Facts n (localField (fieldBall n) x.1) x.2) {W : Wall} (hW : Occurs x.2 W) {t : Side}
    (ht : pole ∉ W.side t) : P1140.InnerGood (x, W) t := by
  have hWv := valid_of H.valid hW
  obtain ⟨n, hn⟩ := exists_ball (H.noPole W hW)
  obtain ⟨h, hk, κ, hf⟩ := hF n
  have hWn : W ∈ locW n x.2 := ⟨hW, hn n le_rfl⟩
  have hsh : ∀ X ∈ locW n x.2,
      h = shift (restrictField (fieldBall n) (liftAtWall x.1 X)) ((κ X : ℝ) * commonPeriod) := by
    intro X hX
    have hXv := valid_of H.valid hX.1
    obtain ⟨v, hv⟩ : ∃ v, pole ∉ X.side v := by
      by_contra h
      push Not at h
      exact H.not_both hX.1 (h .left) (h .right)
    exact lift_shift hXv hX.2 hv (H.lift X hX.1) (H.bdry X hX.1 v) hk (hf X hX v hv).1
  obtain ⟨-, hA⟩ := hf W hWn t ht
  have hle := inner_le_ball hWv hWn.2 ht
  have hsub := inner_sub_disk hWv hWn.2 ht
  have hpts := points_sideWindow hWv t
  set V := sideWindow W t with hV
  set d := W.datum t with hd
  set K := restrictField V h with hKdef
  set A := rootLayer V (d + (κ W : ℝ) * commonPeriod) K with hAdef
  -- the canonical layer of the lift at the wall
  have hK : restrictField V (liftAtWall x.1 W) = fieldHeightEquiv V (((-κ W : ℤ) : ℝ) * commonPeriod) K := by
    have h1 : K = shift (restrictField V (liftAtWall x.1 W)) ((κ W : ℝ) * commonPeriod) := by
      rw [hKdef, hsh W hWn, Lib.N21_2.restrict_shift hle, P202.restrict_restrict le_top hle]
    refine DFunLike.ext _ _ fun φ => ?_
    rw [fieldHeightEquiv_apply, h1, Lib.N21_2.shift_apply_window]
    unfold IGBlueprint.mass
    push_cast; ring
  have hda : d + (κ W : ℝ) * commonPeriod + ((-κ W : ℤ) : ℝ) * commonPeriod = d := by push_cast; ring
  have hB : sideLayer (x, W) t = rootLayer V (d + (κ W : ℝ) * commonPeriod + ((-κ W : ℤ) : ℝ) * commonPeriod)
      (fieldHeightEquiv V (((-κ W : ℤ) : ℝ) * commonPeriod) K) := by
    rw [hda, ← hK]; rfl
  obtain ⟨hT, hL⟩ := hA.comp (-κ W)
  rw [← hB] at hT hL
  have hC : (carpetLayer (x, W) t).trace = A.trace := by
    rw [carpetLayer_trace (x := (x, W)) H.valid hW, hA.trace]
  -- a cell of the layer is the side of a direct child, at each of its rational points
  have key : ∀ i, CellIndex V A i → ∃ q : Wall × Side,
      q.1 = P1140.cellWall (d + (κ W : ℝ) * commonPeriod) V A i ∧
      realSideMean (liftAtWall x.1 W) q.1 q.2.opp = d ∧
      ∀ m, rationalPoint m ∈ points (cell V A i) → ChildAt (x, W) t m q ∧
        (carpetLayer (x, W) t).label m = A.label i + ((-κ W : ℤ) : ℝ) * commonPeriod := by
    intro i hi
    obtain ⟨q, hq, hs, hn', h1, h2⟩ := hA.child i hi
    have hqn : q.1 ∈ locW n x.2 := ⟨hq.1, hq.2.1.trans hsub⟩
    have hm := fun u => side_mean (valid_of H.valid hq.1) (H.lift W hW) (H.lift q.1 hq.1) (hsh W hWn)
      (hsh q.1 hqn) u
    refine ⟨q, hn', by rw [hm]; linarith, fun m hmi => ?_⟩
    have hch : ChildAt (x, W) t m q := by
      refine ⟨hq, ?_, by rw [hs]; exact mem_image_of_mem _ hmi⟩
      rw [hs]
      rintro _ ⟨z, hz, rfl⟩
      have hzV : z ∈ points V := P201.off_le _ _ (P201.cel_le _ _ (P201.mem_cell.1 hz))
      rw [hpts] at hzV
      exact hzV
    refine ⟨hch, ?_⟩
    rw [label_of_child (x := (x, W)) H.valid hW hch]
    change realSideMean (liftAtWall x.1 W) q.1 q.2 = _
    rw [hm]; push_cast; linarith
  have hself : ∀ i, CellIndex V A i → rationalPoint i ∈ points (cell V A i) := fun i hi => by
    rw [P202.points_cell hi]; exact mem_connectedComponentIn hi.1
  refine ⟨by rw [hC]; exact hA.small, hC.trans hT.symm, fun m => ?_, fun i hi => ?_⟩
  · change _ = layerMean V (sideLayer (x, W) t) (rationalPoint m)
    rw [P201.layerMean_eq, P201.off_congr hT]
    by_cases hm : rationalPoint m ∈ P201.off V A
    · rw [ite_eq_left hm]
      have hi : CellIndex V A (P201.ix (P201.off V A) (rationalPoint m)) :=
        (P201.cellIndex_iff _ _ _).2 (P201.ix_spec hm).1
      obtain ⟨q, -, -, hq⟩ := key _ hi
      rw [(hq m (P201.mem_cell.2 (P201.mem_cel_ix hm))).2, hL _ hi]
    · rw [ite_eq_right hm, layer_label (x := (x, W)) H.valid hW, carpetLabel, ite_eq_right]
      rintro ⟨q, hq⟩
      refine hm (P201.mem_off.2 ⟨?_, fun hz => ?_⟩)
      · change rationalPoint m ∈ points V
        rw [hpts]; exact hq.2.1 hq.2.2
      · rw [hA.trace, sideCarpet_eq H.valid hW] at hz
        exact hz.2 ⟨q.1, q.2, inn_of_child H.valid hW hq.1 hq.2.1, hq.2.2⟩
  · have hi' : CellIndex V A i := (cellIndex_of_trace_eq V hC i).1 hi
    obtain ⟨q, h1, h2, h3⟩ := key i hi'
    obtain ⟨h4, h5⟩ := h3 i (hself i hi')
    refine ⟨q, h4, ?_, h2⟩
    rw [h1]
    change _ = P1140.cellWall d V (carpetLayer (x, W) t) i
    unfold P1140.cellWall
    rw [cell_of_trace_eq V hC, h5]
    have h6 := midpointResidue_period (d + (κ W : ℝ) * commonPeriod) (A.label i) (-κ W)
    rw [hda] at h6
    rw [h6]
    have h7 : (d < A.label i + ((-κ W : ℤ) : ℝ) * commonPeriod) ↔
        d + (κ W : ℝ) * commonPeriod < A.label i := by
      push_cast; constructor <;> intro h <;> linarith
    simp only [h7]

end CriticalFK.P1199
