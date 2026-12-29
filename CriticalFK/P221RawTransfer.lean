import CriticalFK.P221Unstopped
import CriticalFK.P215MeasNodes
import CriticalFK.P212Fibre

/-! Transfer to every nonempty raw node, including nodes beyond a terminal
flag. The domain class includes exterior Dirichlet windows. -/
noncomputable section
open MeasureTheory Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10

abbrev ScalarProperty := (D : Window) → ℝ → Fld D → Prop

def ScalarPropertyMeas (Q : ScalarProperty) : Prop :=
  ∀ U : Window, MeasurableSet {y : Window × ℝ × Fld U |
    y.1 ≤ U ∧ Q y.1 y.2.1 (restrictField y.1 y.2.2)}

def ScalarPropertyAE (Q : ScalarProperty) : Prop :=
  ∀ D, IsDirichletDomain D → ∀ m : ℝ,
    ∀ᵐ h ∂gffLaw D (fun _ => m * heightGap), Q D m h

def rawProperty (Q : ScalarProperty) (N : HalfNode) : Prop :=
  ∀ a : List ℕ, (points (sweepNode N.domain N.mean N.field a).domain).Nonempty →
    Q (sweepNode N.domain N.mean N.field a).domain
      (sweepNode N.domain N.mean N.field a).mean
      (sweepNode N.domain N.mean N.field a).field

theorem meas_scalarProperty_node {Q : ScalarProperty} (hQ : ScalarPropertyMeas Q)
    {Ω : Type} [MeasurableSpace Ω] {V : Window} {h : Ω → Fld V}
    {N : Ω → HalfNode} (hh : Measurable h) (hN : P212.MNode h N) :
    MeasurableSet {ω | Q (N ω).domain (N ω).mean (N ω).field} := by
  convert (hN.dom.prodMk (hN.mean.prodMk hh)) (hQ V) using 1
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, hN.field, hN.le, true_and]

theorem meas_rawProperty_at {Q : ScalarProperty} (hQ : ScalarPropertyMeas Q)
    {Ω : Type} [MeasurableSpace Ω] {V : Window} {h : Ω → Fld V}
    {N : Ω → HalfNode} (hs : TwoValuedFamilySpec twoValuedFamily)
    (hh : Measurable h) (hN : P212.MNode h N) (a : List ℕ) :
    MeasurableSet {ω |
      (points (sweepNode (N ω).domain (N ω).mean (N ω).field a).domain).Nonempty →
        Q (sweepNode (N ω).domain (N ω).mean (N ω).field a).domain
          (sweepNode (N ω).domain (N ω).mean (N ω).field a).mean
          (sweepNode (N ω).domain (N ω).mean (N ω).field a).field} := by
  have ha := P215.mnode_sweep hs hh hN a
  apply P212.meas_imp _ (meas_scalarProperty_node hQ hh ha)
  simpa only [univ_inter, Set.preimage_ofPred_eq] using
    (P202.meas_hit_window isOpen_univ).preimage ha.dom

theorem meas_rawProperty {Q : ScalarProperty} (hQ : ScalarPropertyMeas Q)
    {Ω : Type} [MeasurableSpace Ω] {V : Window} {h : Ω → Fld V}
    {N : Ω → HalfNode} (hs : TwoValuedFamilySpec twoValuedFamily)
    (hh : Measurable h) (hN : P212.MNode h N) :
    MeasurableSet {ω | rawProperty Q (N ω)} := by
  simp only [rawProperty, ofPred_forall]
  exact .iInter fun a => meas_rawProperty_at hQ hs hh hN a

/-- No stopping flag and no boundedness premise occurs in this transfer. -/
theorem raw_property_ae_at (hs : TwoValuedFamilySpec twoValuedFamily)
    {Q : ScalarProperty} (hQ : ScalarPropertyMeas Q) (h0 : ScalarPropertyAE Q)
    (a : List ℕ) : ∀ E, IsDirichletDomain E → ∀ m : ℝ,
      ∀ᵐ h ∂gffLaw E (fun _ => m * heightGap),
        (points (sweepNode E m h a).domain).Nonempty →
          Q (sweepNode E m h a).domain (sweepNode E m h a).mean
            (sweepNode E m h a).field := by
  induction a with
  | nil => exact fun E hE m => (h0 E hE m).mono fun h hh _ => hh
  | cons i a ih =>
    intro E hE m
    have hF : TwoValuedMap E (m * heightGap) heightGap heightGap (halfLayer E m) :=
      hs.1 E hE _ _ _ heightGap_pos heightGap_pos (by linarith [heightGap_pos])
    have hP := P202.isProbability_gff (P202.admissible_of_dirichlet hE) (m * heightGap)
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
        (P202.measurableSet_cellIndex i)) (meas_rawProperty_at hQ hs measurable_snd hN a)
    have key : ∀ᵐ T ∂gffLaw E (fun _ => m * heightGap), q (halfLayer E m T) T := by
      apply P212.up (gffLaw E fun _ => m * heightGap) hF.1 hq
      filter_upwards [P212.ae_cells hE hF] with S hS
      by_cases hi : CellIndex E (halfLayer E m S) i
      · obtain ⟨hD, _, hLaw⟩ := hS i hi
        have h := ih _ hD ((halfLayer E m S).label i / heightGap)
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
    have hp := hT hi hn
    have hdata := congrArg (fun M : HalfNode => Q M.domain M.mean M.field) he
    exact hdata ▸ hp

theorem raw_property_ae (hs : TwoValuedFamilySpec twoValuedFamily)
    {Q : ScalarProperty} (hQ : ScalarPropertyMeas Q) (h0 : ScalarPropertyAE Q)
    (E : Window) (hE : IsDirichletDomain E) (m : ℝ) :
    ∀ᵐ h ∂gffLaw E (fun _ => m * heightGap), rawProperty Q (rootNode E m h) :=
  ae_all_iff.mpr fun a => raw_property_ae_at hs hQ h0 a E hE m

theorem rawProperty_restart {Q : ScalarProperty} {N : HalfNode}
    (hN : rawProperty Q N) (a : List ℕ) :
    rawProperty Q (sweepNode N.domain N.mean N.field a) := by
  intro b hb
  have he := restarted_continuation_data N.domain N.mean N.field a b
  have hd := congrArg HalfNode.domain he
  have hq := hN (a ++ b) (hd ▸ hb)
  exact (congrArg (fun M : HalfNode => Q M.domain M.mean M.field) he).symm ▸ hq

end CriticalFK.P221
