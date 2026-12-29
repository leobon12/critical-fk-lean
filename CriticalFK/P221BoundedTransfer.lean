import CriticalFK.P221RawNice

/-! Transfer of a measurable scalar property to every nonempty raw restart
in a bounded Jordan domain. No stopping flag is required. -/
noncomputable section
open MeasureTheory Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10

def BoundedPropertyMeas (Q : ScalarProperty) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (V : Window) (h : Ω → Fld V) (N : Ω → HalfNode),
    Measurable h → Bornology.IsBounded (points V) → P212.MNode h N →
      MeasurableSet {ω | Q (N ω).domain (N ω).mean (N ω).field}

def JordanPropertyAE (Q : ScalarProperty) : Prop :=
  ∀ E, IsJordanWindow E → ∀ m : ℝ,
    ∀ᵐ h ∂gffLaw E (fun _ => m * heightGap), Q E m h

theorem meas_bounded_rawProperty_at {Q : ScalarProperty} (hQ : BoundedPropertyMeas Q)
    {Ω : Type} [MeasurableSpace Ω] {V : Window} {h : Ω → Fld V}
    {N : Ω → HalfNode} (hs : TwoValuedFamilySpec twoValuedFamily)
    (hh : Measurable h) (hb : Bornology.IsBounded (points V))
    (hN : P212.MNode h N) (a : List ℕ) :
    MeasurableSet {ω |
      (points (sweepNode (N ω).domain (N ω).mean (N ω).field a).domain).Nonempty →
        Q (sweepNode (N ω).domain (N ω).mean (N ω).field a).domain
          (sweepNode (N ω).domain (N ω).mean (N ω).field a).mean
          (sweepNode (N ω).domain (N ω).mean (N ω).field a).field} := by
  have ha := P215.mnode_sweep hs hh hN a
  apply P212.meas_imp _ (hQ Ω V h _ hh hb ha)
  simpa only [univ_inter, Set.preimage_ofPred_eq] using
    (P202.meas_hit_window isOpen_univ).preimage ha.dom

theorem meas_bounded_rawProperty {Q : ScalarProperty} (hQ : BoundedPropertyMeas Q)
    {Ω : Type} [MeasurableSpace Ω] {V : Window} {h : Ω → Fld V}
    {N : Ω → HalfNode} (hs : TwoValuedFamilySpec twoValuedFamily)
    (hh : Measurable h) (hb : Bornology.IsBounded (points V)) (hN : P212.MNode h N) :
    MeasurableSet {ω | rawProperty Q (N ω)} := by
  simp only [rawProperty, ofPred_forall]
  exact .iInter fun a => meas_bounded_rawProperty_at hQ hs hh hb hN a

theorem bounded_raw_property_ae_at (h1 : U6_1a) (h3 : L6_5)
    {Q : ScalarProperty} (hQ : BoundedPropertyMeas Q) (h0 : JordanPropertyAE Q)
    (a : List ℕ) : ∀ E, IsJordanWindow E → ∀ m : ℝ,
      ∀ᵐ h ∂gffLaw E (fun _ => m * heightGap),
        (points (sweepNode E m h a).domain).Nonempty →
          Q (sweepNode E m h a).domain (sweepNode E m h a).mean
            (sweepNode E m h a).field := by
  induction a with
  | nil => exact fun E hE m => (h0 E hE m).mono fun h hh _ => hh
  | cons i a ih =>
    intro E hE m
    have hD := P212.isDirichlet_of_jordan hE
    have hF := P212.half_map h1 hD m
    have hP := P202.isProbability_gff (P202.admissible_of_dirichlet hD) (m * heightGap)
    let N : Layer × Fld E → HalfNode := fun p =>
      rootNode (cell E p.1 i) (p.1.label i / heightGap) (restrictField (cell E p.1 i) p.2)
    have hN : P212.MNode (Prod.snd : Layer × Fld E → Fld E) N :=
      ⟨(P202.measurable_cell i).comp (measurable_const.prodMk measurable_fst),
        ((P202.measurable_label_apply i).comp measurable_fst).div_const _,
        measurable_const, measurable_const, fun p => P202.cell_le' E p.1 i, fun _ => rfl⟩
    let q : Layer → Fld E → Prop := fun A T => CellIndex E A i →
      (points (sweepNode (N (A, T)).domain (N (A, T)).mean (N (A, T)).field a).domain).Nonempty →
        Q (sweepNode (N (A, T)).domain (N (A, T)).mean (N (A, T)).field a).domain
          (sweepNode (N (A, T)).domain (N (A, T)).mean (N (A, T)).field a).mean
          (sweepNode (N (A, T)).domain (N (A, T)).mean (N (A, T)).field a).field
    have hq : MeasurableSet {p : Layer × Fld E | q p.1 p.2} :=
      P212.meas_imp ((measurable_const.prodMk measurable_fst)
        (P202.measurableSet_cellIndex i))
        (meas_bounded_rawProperty_at hQ h1.1 measurable_snd hE.2 hN a)
    have key : ∀ᵐ T ∂gffLaw E (fun _ => m * heightGap), q (halfLayer E m T) T := by
      apply P212.up (gffLaw E fun _ => m * heightGap) hF.1 hq
      filter_upwards [P212.ae_cells hD hF, P212.jordan_cells h3 E hE m] with S hS hJ
      by_cases hi : CellIndex E (halfLayer E m S) i
      · obtain ⟨_, _, hLaw⟩ := hS i hi
        have h := ih _ (hJ i hi) ((halfLayer E m S).label i / heightGap)
        rw [div_mul_cancel₀ _ heightGap_pos.ne', ← hLaw] at h
        exact (ae_of_ae_map
          (Lib.N2_3R.measurable_restrictField (P202.cell_le' E _ i)).aemeasurable h).mono
            fun T hT _ => hT
      · exact ae_of_all _ fun T h => absurd h hi
    filter_upwards [key] with T hT hne
    have he := restarted_continuation_data E m T [i] a
    have hd := congrArg HalfNode.domain he
    have hi : CellIndex E (halfLayer E m T) i := by
      obtain ⟨x, hx⟩ := hne
      exact P202.index_of_mem (P214.sweepNode_domain_subset E m T [i] a hx)
    have hn : (points (sweepNode (N (halfLayer E m T, T)).domain
        (N (halfLayer E m T, T)).mean (N (halfLayer E m T, T)).field a).domain).Nonempty :=
      hd.symm ▸ hne
    exact (congrArg (fun M : HalfNode => Q M.domain M.mean M.field) he) ▸ hT hi hn

theorem bounded_raw_property_ae (h1 : U6_1a) (h3 : L6_5)
    {Q : ScalarProperty} (hQ : BoundedPropertyMeas Q) (h0 : JordanPropertyAE Q)
    (E : Window) (hE : IsJordanWindow E) (m : ℝ) :
    ∀ᵐ h ∂gffLaw E (fun _ => m * heightGap), rawProperty Q (rootNode E m h) :=
  ae_all_iff.mpr fun a => bounded_raw_property_ae_at h1 h3 hQ h0 a E hE m

theorem bounded_raw_property_spec_ae_at (hs : TwoValuedFamilySpec twoValuedFamily) (h3 : L6_5)
    {Q : ScalarProperty} (hQ : BoundedPropertyMeas Q) (h0 : JordanPropertyAE Q)
    (a : List ℕ) : ∀ E, IsJordanWindow E → ∀ m : ℝ,
      ∀ᵐ h ∂gffLaw E (fun _ => m * heightGap),
        (points (sweepNode E m h a).domain).Nonempty →
          Q (sweepNode E m h a).domain (sweepNode E m h a).mean
            (sweepNode E m h a).field := by
  induction a with
  | nil => exact fun E hE m => (h0 E hE m).mono fun h hh _ => hh
  | cons i a ih =>
    intro E hE m
    have hD := P212.isDirichlet_of_jordan hE
    have hF : TwoValuedMap E (m * heightGap) heightGap heightGap (halfLayer E m) :=
      hs.1 E hD _ _ _ heightGap_pos heightGap_pos (by linarith [heightGap_pos])
    have hP := P202.isProbability_gff (P202.admissible_of_dirichlet hD) (m * heightGap)
    let N : Layer × Fld E → HalfNode := fun p =>
      rootNode (cell E p.1 i) (p.1.label i / heightGap) (restrictField (cell E p.1 i) p.2)
    have hN : P212.MNode (Prod.snd : Layer × Fld E → Fld E) N :=
      ⟨(P202.measurable_cell i).comp (measurable_const.prodMk measurable_fst),
        ((P202.measurable_label_apply i).comp measurable_fst).div_const _,
        measurable_const, measurable_const, fun p => P202.cell_le' E p.1 i, fun _ => rfl⟩
    let q : Layer → Fld E → Prop := fun A T => CellIndex E A i →
      (points (sweepNode (N (A, T)).domain (N (A, T)).mean (N (A, T)).field a).domain).Nonempty →
        Q (sweepNode (N (A, T)).domain (N (A, T)).mean (N (A, T)).field a).domain
          (sweepNode (N (A, T)).domain (N (A, T)).mean (N (A, T)).field a).mean
          (sweepNode (N (A, T)).domain (N (A, T)).mean (N (A, T)).field a).field
    have hq : MeasurableSet {p : Layer × Fld E | q p.1 p.2} :=
      P212.meas_imp ((measurable_const.prodMk measurable_fst)
        (P202.measurableSet_cellIndex i))
        (meas_bounded_rawProperty_at hQ hs measurable_snd hE.2 hN a)
    have key : ∀ᵐ T ∂gffLaw E (fun _ => m * heightGap), q (halfLayer E m T) T := by
      apply P212.up (gffLaw E fun _ => m * heightGap) hF.1 hq
      filter_upwards [P212.ae_cells hD hF, P212.jordan_cells h3 E hE m] with S hS hJ
      by_cases hi : CellIndex E (halfLayer E m S) i
      · obtain ⟨_, _, hLaw⟩ := hS i hi
        have h := ih _ (hJ i hi) ((halfLayer E m S).label i / heightGap)
        rw [div_mul_cancel₀ _ heightGap_pos.ne', ← hLaw] at h
        exact (ae_of_ae_map
          (Lib.N2_3R.measurable_restrictField (P202.cell_le' E _ i)).aemeasurable h).mono
            fun T hT _ => hT
      · exact ae_of_all _ fun T h => absurd h hi
    filter_upwards [key] with T hT hne
    have he := restarted_continuation_data E m T [i] a
    have hd := congrArg HalfNode.domain he
    have hi : CellIndex E (halfLayer E m T) i := by
      obtain ⟨x, hx⟩ := hne
      exact P202.index_of_mem (P214.sweepNode_domain_subset E m T [i] a hx)
    have hn : (points (sweepNode (N (halfLayer E m T, T)).domain
        (N (halfLayer E m T, T)).mean (N (halfLayer E m T, T)).field a).domain).Nonempty :=
      hd.symm ▸ hne
    exact (congrArg (fun M : HalfNode => Q M.domain M.mean M.field) he) ▸ hT hi hn

theorem bounded_raw_property_spec_ae (hs : TwoValuedFamilySpec twoValuedFamily) (h3 : L6_5)
    {Q : ScalarProperty} (hQ : BoundedPropertyMeas Q) (h0 : JordanPropertyAE Q)
    (E : Window) (hE : IsJordanWindow E) (m : ℝ) :
    ∀ᵐ h ∂gffLaw E (fun _ => m * heightGap), rawProperty Q (rootNode E m h) :=
  ae_all_iff.mpr fun a => bounded_raw_property_spec_ae_at hs h3 hQ h0 a E hE m

end CriticalFK.P221
