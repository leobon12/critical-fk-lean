import CriticalFK.P201Good
import CriticalFK.P201Stage

/-! P201: the layer obtained by filling the selected cells. The closure adds nothing, the
regularity clauses persist, cells and labels are the expected ones. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open scoped Classical

namespace CriticalFK.P201

variable {U : Window} {Sel : Set ℝ} {B : ℝ}

theorem ix_conn {W : Window} {C : Set ℂ} (hC : IsPreconnected C) (hW : C ⊆ W) {z w : ℂ}
    (hz : z ∈ C) (hw : w ∈ C) : ix W w = ix W z := by
  obtain ⟨h1, h2⟩ := ix_spec (hW hz)
  refine ix_eq h1 ?_
  have e : (cmp W (ix W z) : Set ℂ) = connectedComponentIn (W : Set ℂ) z := connectedComponentIn_eq h2
  show w ∈ (cmp W (ix W z) : Set ℂ)
  rw [e]
  exact hC.subset_connectedComponentIn hz hW hw

theorem cel_frontier {W : Window} {n : ℕ} {z : ℂ} (h1 : z ∈ closure (cel W n : Set ℂ))
    (h2 : z ∉ cel W n) : z ∉ W := by
  intro hz
  obtain ⟨w, h3, h4⟩ := mem_closure_iff.1 h1 _ (cel W (ix W z)).isOpen (mem_cel_ix hz)
  exact h2 ((mem_cel.1 h3).2.1.symm.trans (mem_cel.1 h4).2.1 ▸ mem_cel_ix hz)

/-- The filled layer. -/
def fillL (U : Window) (Sel : Set ℝ) (x : Rec) : Layer where
  closed := ⟨closure (x.1.trace ∪ ⋃ n ∈ {n | idx (off U x.1) n ∧ x.1.label n ∈ Sel}, (x.2 n).trace),
    isClosed_closure⟩
  label k := if x.1.label (ix (off U x.1) (rationalPoint k)) ∈ Sel then
      (x.2 (ix (off U x.1) (rationalPoint k))).label
        (ix (off (cel (off U x.1) (ix (off U x.1) (rationalPoint k)))
          (x.2 (ix (off U x.1) (rationalPoint k)))) (rationalPoint k))
    else x.1.label (ix (off U x.1) (rationalPoint k))

theorem fillL_trace (x : Rec) : (fillL U Sel x).trace =
    closure (x.1.trace ∪ ⋃ n ∈ {n | idx (off U x.1) n ∧ x.1.label n ∈ Sel}, (x.2 n).trace) := rfl

/-- Good records: the layer and the layers of its selected cells are regular. -/
def GR (U : Window) (Sel : Set ℝ) (x : Rec) : Prop :=
  Reg U x.1 ∧ ∀ n, idx (off U x.1) n → x.1.label n ∈ Sel → Reg (cel (off U x.1) n) (x.2 n)

section
variable {x : Rec} (hx : GR U Sel x)
include hx

theorem fill_cell {z : ℂ} {i : ℕ} (hz : z ∈ cel (off U x.1) i) :
    z ∈ (fillL U Sel x).trace ↔ x.1.label i ∈ Sel ∧ z ∈ (x.2 i).trace := by
  have hi := (mem_cel.1 hz).2.2
  constructor
  · intro h
    have key : ∀ O : Set ℂ, IsOpen O → z ∈ O → x.1.label i ∈ Sel ∧ ((x.2 i).trace ∩ O).Nonempty := by
      intro O hO hzO
      obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := mem_closure_iff.1 h _ ((cel (off U x.1) i).isOpen.inter hO) ⟨hz, hzO⟩
      rcases hw3 with hw3 | hw3
      · exact absurd hw3 (cel_le _ _ hw1).2
      · simp only [mem_iUnion, exists_prop] at hw3
        obtain ⟨m, ⟨h1, h2⟩, h3⟩ := hw3
        have h4 := (hx.2 m h1 h2).2.1 h3
        obtain ⟨v, h5, h6⟩ := mem_closure_iff.1 h4 _ (cel (off U x.1) i).isOpen hw1
        have e : m = i := (mem_cel.1 h6).2.1.symm.trans (mem_cel.1 h5).2.1
        subst e
        exact ⟨h2, w, h3, hw2⟩
    refine ⟨(key univ isOpen_univ trivial).1, ?_⟩
    have h1 : closure (x.2 i).trace = (x.2 i).trace := (x.2 i).closed.isClosed.closure_eq
    rw [← h1, mem_closure_iff]
    intro O hO hzO
    rw [inter_comm]; exact (key O hO hzO).2
  · rintro ⟨h1, h2⟩
    refine subset_closure (Or.inr ?_)
    simp only [mem_iUnion, exists_prop]
    exact ⟨i, ⟨hi, h1⟩, h2⟩

omit hx in
theorem fill_sub : x.1.trace ⊆ (fillL U Sel x).trace := fun _ h => subset_closure (Or.inl h)

theorem off_fill : off U (fillL U Sel x) = SW U Sel (fun _ => True) x := by
  ext z
  show z ∈ off U (fillL U Sel x) ↔ z ∈ SW U Sel (fun _ => True) x
  rw [mem_SW, mem_off]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : z ∈ off U x.1 := ⟨h1, fun h => h2 (fill_sub h)⟩
    exact ⟨h3, fun h4 h5 => h2 ((fill_cell hx (mem_cel_ix h3)).2 ⟨h4.2, h5⟩)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1.1, fun h => ?_⟩
    obtain ⟨h3, h4⟩ := (fill_cell hx (mem_cel_ix h1)).1 h
    exact h2 ⟨trivial, h3⟩ h4

omit hx in
/-- The name of the cell of the filled layer leads to the same cells. -/
theorem fill_label {z : ℂ} (hz : z ∈ SW U Sel (fun _ => True) x) :
    (fillL U Sel x).label (ix (SW U Sel (fun _ => True) x) z) =
      if x.1.label (ix (off U x.1) z) ∈ Sel then
        (x.2 (ix (off U x.1) z)).label
          (ix (off (cel (off U x.1) (ix (off U x.1) z)) (x.2 (ix (off U x.1) z))) z)
      else x.1.label (ix (off U x.1) z) := by
  set S := SW U Sel (fun _ => True) x
  obtain ⟨h1, h2⟩ := ix_spec hz
  set k := ix S z
  have hw := self_cmp h1.1
  have hC : IsPreconnected (cmp S k : Set ℂ) := isPreconnected_connectedComponentIn
  have hCS : (cmp S k : Set ℂ) ⊆ off U x.1 := fun w hw => SW_le x (cmp_le _ _ hw)
  have e1 : ix (off U x.1) (rationalPoint k) = ix (off U x.1) z := ix_conn hC hCS h2 hw
  show (if _ then _ else _) = _
  rw [e1]
  split_ifs with h3
  · congr 1
    refine ix_conn hC (fun w hw => ?_) h2 hw
    have h4 : ix (off U x.1) w = ix (off U x.1) z := ix_conn hC hCS h2 hw
    have h5 : w ∈ S := cmp_le _ _ hw
    refine ⟨h4 ▸ mem_cel_ix (hCS hw), ?_⟩
    have h6 := h5.2
    rw [h4] at h6
    exact h6 ⟨trivial, h3⟩
  · rfl

/-- The mean after the filling is the mean of the filled layer. -/
theorem fill_mean (hB : 0 ≤ B) (z : ℂ) :
    clip B (layerMean U (fillL U Sel x) z) = SM U Sel B (fun _ => True) x z := by
  rw [layerMean_eq, off_fill hx]
  by_cases hz : z ∈ off U x.1
  · by_cases hzS : z ∈ SW U Sel (fun _ => True) x
    · rw [ite_eq_left hzS, fill_label hzS]
      unfold SM
      rw [ite_eq_left hz]
      by_cases h3 : x.1.label (ix (off U x.1) z) ∈ Sel
      · rw [ite_eq_left h3, ite_eq_left (show Act Sel (fun _ => True) x.1 _ from ⟨trivial, h3⟩), layerMean_eq,
          ite_eq_left (show z ∈ off (cel (off U x.1) (ix (off U x.1) z)) (x.2 (ix (off U x.1) z)) from
            ⟨mem_cel_ix hz, hzS.2 ⟨trivial, h3⟩⟩)]
      · rw [ite_eq_right h3, ite_eq_right (fun h : Act Sel (fun _ => True) x.1 _ => h3 h.2)]
    · have h4 : Act Sel (fun _ => True) x.1 (ix (off U x.1) z) := by
        by_contra h; exact hzS ⟨hz, fun h' => absurd h' h⟩
      have h5 : z ∈ (x.2 (ix (off U x.1) z)).trace := by
        by_contra h; exact hzS ⟨hz, fun _ => h⟩
      unfold SM
      rw [ite_eq_right hzS, ite_eq_left hz, ite_eq_left h4, layerMean_eq,
        ite_eq_right (fun h : z ∈ off _ _ => h.2 h5)]
  · have hzS : z ∉ SW U Sel (fun _ => True) x := fun h => hz h.1
    unfold SM
    rw [ite_eq_right hzS, ite_eq_right hz]
    unfold clip
    rw [min_eq_right hB, max_eq_right (by linarith)]

omit hx in
/-- Adding one filled cell keeps the set connected. -/
theorem conn_add {T0 F : Set ℂ} {V : Set ℂ} (hT : IsConnected T0) (hTc : IsClosed T0)
    (hF : IsClosed F) (hV : IsOpen V) (hc : IsConnected (F ∪ Vᶜ)) (hTV : T0 ⊆ Vᶜ)
    (hfr : F ∩ Vᶜ ⊆ T0) : IsPreconnected (T0 ∪ F) := by
  rw [isPreconnected_closed_iff]
  have hTp := isPreconnected_closed_iff.1 hT.isPreconnected
  have hcp := isPreconnected_closed_iff.1 hc.isPreconnected
  have key : ∀ C D : Set ℂ, IsClosed C → IsClosed D → T0 ∪ F ⊆ C ∪ D → ((T0 ∪ F) ∩ D).Nonempty →
      T0 ∩ D = ∅ → ((T0 ∪ F) ∩ (C ∩ D)).Nonempty := by
    intro C D hC hD hCD ⟨p, hp, hpD⟩ hTD
    have hY : IsClosed (T0 ∪ F) := hTc.union hF
    have hpF : p ∈ F := hp.resolve_left fun h => by
      have : p ∈ T0 ∩ D := ⟨h, hpD⟩
      rw [hTD] at this; exact this
    obtain ⟨t, ht⟩ := hT.nonempty
    obtain ⟨q, hq, hq1, hq2⟩ := hcp ((T0 ∪ F) ∩ C ∪ Vᶜ) ((T0 ∪ F) ∩ D)
      ((hY.inter hC).union hV.isClosed_compl) (hY.inter hD)
      (fun y hy => by
        rcases hy with hy | hy
        · rcases hCD (Or.inr hy) with h | h
          · exact Or.inl (Or.inl ⟨Or.inr hy, h⟩)
          · exact Or.inr ⟨Or.inr hy, h⟩
        · exact Or.inl (Or.inr hy))
      ⟨t, Or.inr (hTV ht), Or.inr (hTV ht)⟩ ⟨p, Or.inl hpF, hp, hpD⟩
    rcases hq1 with hq1 | hq1
    · exact ⟨q, hq2.1, hq1.2, hq2.2⟩
    · exfalso
      have hqT : q ∈ T0 := hq2.1.elim id fun h => hfr ⟨h, hq1⟩
      have : q ∈ T0 ∩ D := ⟨hqT, hq2.2⟩
      rw [hTD] at this; exact this
  intro C D hC hD hCD h1 h2
  by_cases h3 : (T0 ∩ D).Nonempty
  · by_cases h4 : (T0 ∩ C).Nonempty
    · obtain ⟨q, hq, hq'⟩ := hTp C D hC hD (subset_union_left.trans hCD) h4 h3
      exact ⟨q, Or.inl hq, hq'⟩
    · rw [inter_comm C D]
      exact key D C hD hC (by rwa [union_comm D C]) h1 (not_nonempty_iff_eq_empty.1 h4)
  · exact key C D hC hD hCD h2 (not_nonempty_iff_eq_empty.1 h3)

/-- **The filled layer is regular.** -/
theorem fill_reg : Reg U (fillL U Sel x) := by
  have h0 := hx.1
  refine ⟨h0.1.trans fill_sub, ?_, ?_, ?_⟩
  · refine closure_minimal (union_subset h0.2.1 (iUnion₂_subset fun n hn => ?_)) isClosed_closure
    exact (hx.2 n hn.1 hn.2).2.1.trans (closure_mono ((cel_le _ _).trans (off_le _ _)))
  · refine measure_mono_null (t := (x.1.trace ∩ points U) ∪
      ⋃ n : {n | idx (off U x.1) n ∧ x.1.label n ∈ Sel},
        ((x.2 n).trace ∩ points (cel (off U x.1) n))) ?_ ?_
    · rintro z ⟨h1, h2⟩
      by_cases h3 : z ∈ x.1.trace
      · exact Or.inl ⟨h3, h2⟩
      · have h4 : z ∈ off U x.1 := ⟨h2, h3⟩
        obtain ⟨h5, h6⟩ := (fill_cell hx (mem_cel_ix h4)).1 h1
        exact Or.inr (mem_iUnion.2 ⟨⟨_, (ix_spec h4).1, h5⟩, h6, mem_cel_ix h4⟩)
    · exact measure_union_null h0.2.2.1 (measure_iUnion_null fun n => (hx.2 n n.2.1 n.2.2).2.2.1)
  · have hT := h0.2.2.2
    have hTc : IsClosed (x.1.trace ∪ (points U)ᶜ) :=
      IsClosed.union x.1.closed.isClosed U.isOpen.isClosed_compl
    obtain ⟨t, ht⟩ := hT.nonempty
    refine ⟨⟨t, ht.imp (fun h => fill_sub h) id⟩, ?_⟩
    have h1 : IsPreconnected (⋃ o : Option {n | idx (off U x.1) n ∧ x.1.label n ∈ Sel},
        ((x.1.trace ∪ (points U)ᶜ) ∪ o.elim ∅ fun n => (x.2 n).trace)) := by
      refine isPreconnected_iUnion ⟨t, mem_iInter.2 fun o => Or.inl ht⟩ fun o => ?_
      rcases o with _ | n
      · simpa using hT.isPreconnected
      · have hn := hx.2 n n.2.1 n.2.2
        have hout : ∀ z, z ∉ off U x.1 → z ∈ x.1.trace ∪ (points U)ᶜ := fun z hz => by
          by_cases h : z ∈ x.1.trace
          · exact Or.inl h
          · exact Or.inr fun h' => hz ⟨h', h⟩
        refine conn_add hT hTc (x.2 n).closed.isClosed (cel (off U x.1) n).isOpen hn.2.2.2 ?_ ?_
        · rintro z (hz | hz) h
          · exact (cel_le _ _ h).2 hz
          · exact hz (cel_le _ _ h).1
        · rintro z ⟨h1, h2⟩
          exact hout z (cel_frontier (hn.2.1 h1) h2)
    have e : (fillL U Sel x).trace ∪ (points U)ᶜ =
        closure (⋃ o : Option {n | idx (off U x.1) n ∧ x.1.label n ∈ Sel},
          ((x.1.trace ∪ (points U)ᶜ) ∪ o.elim ∅ fun n => (x.2 n).trace)) := by
      have e1 : (⋃ o : Option {n | idx (off U x.1) n ∧ x.1.label n ∈ Sel},
          ((x.1.trace ∪ (points U)ᶜ) ∪ o.elim ∅ fun n => (x.2 n).trace)) =
          (x.1.trace ∪ ⋃ n ∈ {n | idx (off U x.1) n ∧ x.1.label n ∈ Sel}, (x.2 n).trace) ∪
            (points U)ᶜ := by
        ext z
        simp only [mem_iUnion, mem_union, exists_prop]
        constructor
        · rintro ⟨_ | n, (h | h) | h⟩
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact absurd h (notMem_empty z)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr ⟨n, n.2, h⟩)
        · rintro ((h | ⟨n, hn, h⟩) | h)
          · exact ⟨none, Or.inl (Or.inl h)⟩
          · exact ⟨some ⟨n, hn⟩, Or.inr h⟩
          · exact ⟨none, Or.inl (Or.inr h)⟩
      have e2 : closure (points U)ᶜ = (points U)ᶜ := U.isOpen.isClosed_compl.closure_eq
      rw [e1, closure_union, e2]
      rfl
    rw [e]
    exact h1.closure

/-- Labels of the filled layer. -/
theorem fill_labels {k : ℕ} (hk : idx (off U (fillL U Sel x)) k) :
    ∃ i, idx (off U x.1) i ∧ ((x.1.label i ∉ Sel ∧ (fillL U Sel x).label k = x.1.label i) ∨
      (x.1.label i ∈ Sel ∧ ∃ j, idx (off (cel (off U x.1) i) (x.2 i)) j ∧
        (fillL U Sel x).label k = (x.2 i).label j)) := by
  rw [off_fill hx] at hk
  have hz : rationalPoint k ∈ SW U Sel (fun _ => True) x := hk.1
  have h1 := fill_label hz
  rw [ix_rat hk] at h1
  refine ⟨ix (off U x.1) (rationalPoint k), (ix_spec hz.1).1, ?_⟩
  by_cases h3 : x.1.label (ix (off U x.1) (rationalPoint k)) ∈ Sel
  · rw [ite_eq_left h3] at h1
    have h4 : rationalPoint k ∈ off (cel (off U x.1) (ix (off U x.1) (rationalPoint k)))
        (x.2 (ix (off U x.1) (rationalPoint k))) := ⟨mem_cel_ix hz.1, hz.2 ⟨trivial, h3⟩⟩
    exact Or.inr ⟨h3, _, (ix_spec h4).1, h1⟩
  · rw [ite_eq_right h3] at h1
    exact Or.inl ⟨h3, h1⟩

end

theorem meas_fillL (hS : MeasurableSet Sel) : Measurable (fillL U Sel) := by
  have h0 : Measurable fun x : Rec => off U x.1 := meas_offU.comp measurable_fst
  have hg : ∀ i, Measurable fun x : Rec => x.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  have hl : ∀ i, MeasurableSet {x : Rec | x.1.label i ∈ Sel} := fun i =>
    ((meas_lab i).comp measurable_fst) hS
  refine meas_layer (fun n => ?_) fun k => ?_
  · have e : {x : Rec | ((fillL U Sel x).trace ∩ bl n).Nonempty} =
        {x : Rec | (x.1.trace ∩ bl n).Nonempty} ∪ ⋃ i, ({x : Rec | idx (off U x.1) i} ∩
          ({x : Rec | x.1.label i ∈ Sel} ∩ {x : Rec | ((x.2 i).trace ∩ bl n).Nonempty})) := by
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
    exact (measurable_fst (meas_hit (bl n).isOpen)).union (MeasurableSet.iUnion fun i =>
      (h0 (meas_idx i)).inter ((hl i).inter ((hg i) (meas_hit (bl n).isOpen))))
  · have hi : Measurable fun x : Rec => ix (off U x.1) (rationalPoint k) := meas_ix2 h0 measurable_const
    refine meas_diag hi (f := fun i (x : Rec) => if x.1.label i ∈ Sel then
      (x.2 i).label (ix (off (cel (off U x.1) i) (x.2 i)) (rationalPoint k)) else x.1.label i) fun i => ?_
    refine Measurable.ite (hl i) ?_ ((meas_lab i).comp measurable_fst)
    have h2 : Measurable fun x : Rec => off (cel (off U x.1) i) (x.2 i) :=
      meas_off.comp (((meas_cel i).comp h0).prodMk (hg i))
    exact meas_diag (meas_ix2 h2 measurable_const) (f := fun j (x : Rec) => (x.2 i).label j)
      fun j => (meas_lab j).comp (hg i)

end CriticalFK.P201
