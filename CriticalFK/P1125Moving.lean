import CriticalFK.P1079Defs
import CriticalFK.P209SideId
import CriticalFK.P203Generations

/-! P1125: the filling of all cells is measurable when the window moves with the sample, and so is
every generation of layers in a moving window of the plane. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1125
open S10 P201

variable {X : Type} [MeasurableSpace X] {U : X → Window} {Sel : Set ℝ}

/-- `P201.meas_fillL` with a moving window. -/
theorem meas_fillL_moving (hU : Measurable U) (hS : MeasurableSet Sel) {R : X → Rec}
    (hR : Measurable R) : Measurable fun x => fillL (U x) Sel (R x) := by
  have h0 : Measurable fun x => off (U x) (R x).1 :=
    meas_off.comp (hU.prodMk (measurable_fst.comp hR))
  have h1 : Measurable fun x => (R x).1 := measurable_fst.comp hR
  have hg : ∀ i, Measurable fun x => (R x).2 i := fun i =>
    (measurable_pi_apply i).comp (measurable_snd.comp hR)
  have hl : ∀ i, MeasurableSet {x | (R x).1.label i ∈ Sel} := fun i =>
    ((meas_lab i).comp h1) hS
  refine meas_layer (fun n => ?_) fun k => ?_
  · have e : {x | ((fillL (U x) Sel (R x)).trace ∩ bl n).Nonempty} =
        {x | ((R x).1.trace ∩ bl n).Nonempty} ∪ ⋃ i, ({x | idx (off (U x) (R x).1) i} ∩
          ({x | (R x).1.label i ∈ Sel} ∩ {x | (((R x).2 i).trace ∩ bl n).Nonempty})) := by
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff]
      constructor
      · rintro ⟨z, hz, hz'⟩
        obtain ⟨w, h1, h2⟩ := mem_closure_iff.1 hz _ (bl n).isOpen hz'
        rcases h2 with h2 | h2
        · exact Or.inl ⟨w, h2, h1⟩
        · simp only [mem_iUnion, exists_prop] at h2
          obtain ⟨i, ⟨h3, h4⟩, h5⟩ := h2
          exact Or.inr ⟨i, h3, h4, w, h5, h1⟩
      · rintro (⟨w, h1, h2⟩ | ⟨i, h3, h4, w, h5, h1⟩)
        · exact ⟨w, fill_sub h1, h2⟩
        · refine ⟨w, subset_closure (Or.inr ?_), h1⟩
          simp only [mem_iUnion, exists_prop]
          exact ⟨i, ⟨h3, h4⟩, h5⟩
    rw [e]
    exact (h1 (meas_hit (bl n).isOpen)).union (MeasurableSet.iUnion fun i =>
      (h0 (meas_idx i)).inter ((hl i).inter ((hg i) (meas_hit (bl n).isOpen))))
  · have hi : Measurable fun x => ix (off (U x) (R x).1) (rationalPoint k) :=
      meas_ix2 h0 measurable_const
    refine meas_diag hi (f := fun i x => if (R x).1.label i ∈ Sel then
      ((R x).2 i).label (ix (off (cel (off (U x) (R x).1) i) ((R x).2 i)) (rationalPoint k))
        else (R x).1.label i) fun i => ?_
    refine Measurable.ite (hl i) ?_ ((meas_lab i).comp h1)
    have h2 : Measurable fun x => off (cel (off (U x) (R x).1) i) ((R x).2 i) :=
      meas_off.comp (((meas_cel i).comp h0).prodMk (hg i))
    exact meas_diag (meas_ix2 h2 measurable_const) (f := fun j x => ((R x).2 i).label j)
      fun j => (meas_lab j).comp (hg i)

/-- The two-valued layer of a moving window, read from a field on the whole plane. -/
theorem meas_twoValued (hF : TwoValuedFamilySpec twoValuedFamily) (hU : Measurable U)
    {c : X → ℝ} (hc : Measurable c) (a b : ℝ) {h : X → PlaneField} (hh : Measurable h) :
    Measurable fun x => twoValued (U x) (c x) a b (restrictField (U x) (h x)) := by
  have h1 : Measurable fun x => (U x, c x, a, b, h x) :=
    hU.prodMk (hc.prodMk (measurable_const.prodMk (measurable_const.prodMk hh)))
  refine meas_eq ((hF.2 ⊤).comp h1) fun x => ?_
  exact (ite_eq_left (show U x ≤ ⊤ from le_top)).symm

/-- The layer put into one cell, with a moving window. -/
theorem meas_FF_moving (hF : TwoValuedFamilySpec twoValuedFamily) (hU : Measurable U)
    {A : X → Layer} (hA : Measurable A) {h : X → PlaneField} (hh : Measurable h)
    (hS : MeasurableSet Sel) (a b : ℝ) (i : ℕ) :
    Measurable fun x => FF (U x) Sel (HH a b) i (A x) (restrictField (U x) (h x)) := by
  have h0 : Measurable fun x => off (U x) (A x) := meas_off.comp (hU.prodMk hA)
  have hV : Measurable fun x => cel (off (U x) (A x)) i := (meas_cel i).comp h0
  have hl : Measurable fun x => (A x).label i := (meas_lab i).comp hA
  refine Measurable.ite ((h0 (meas_idx i)).inter (hl hS)) ?_ measurable_const
  refine meas_eq (meas_twoValued hF hV hl a b hh) fun x => ?_
  show HH a b _ _ _ = _
  rw [P202.restrict_restrict le_top ((cel_le _ _).trans (off_le _ _))]
  rfl

/-- **Every generation is jointly measurable in the window, the height and the plane field.** -/
theorem meas_generation (hF : TwoValuedFamilySpec twoValuedFamily) (hU : Measurable U)
    {c : X → ℝ} (hc : Measurable c) {h : X → PlaneField} (hh : Measurable h) (n : ℕ) :
    Measurable fun x => P203.generationLayer (U x) (c x) n (restrictField (U x) (h x)) := by
  induction n with
  | zero => exact meas_twoValued hF hU hc _ _ hh
  | succ n ih =>
    refine meas_fillL_moving hU MeasurableSet.univ (ih.prodMk (measurable_pi_iff.2 fun i => ?_))
    exact meas_FF_moving hF hU ih hh MeasurableSet.univ _ _ i

end CriticalFK.P1125
