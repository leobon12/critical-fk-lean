import CriticalFK.P221RawTransfer
import CriticalFK.P211Walls
import CriticalFK.P210Final

/-! The bounded Jordan regularity event at every raw node. Stopping flags
are not hypotheses: the recursion is continued through terminal cells. -/
noncomputable section
open MeasureTheory Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10

theorem nice_restartData (N : HalfNode) :
    P211.Nice (restartData N) ↔ P211.Nice N :=
  ⟨fun h => ⟨⟨h.two.1, h.two.2⟩, h.rim, h.reach, h.link, h.comp, h.sel, h.inv, h.read, h.kids⟩,
    fun h => ⟨⟨h.two.1, h.two.2⟩, h.rim, h.reach, h.link, h.comp, h.sel, h.inv, h.read, h.kids⟩⟩

def RawNice (N : HalfNode) : Prop :=
  ∀ a : List ℕ, (points (sweepNode N.domain N.mean N.field a).domain).Nonempty →
    P211.Nice (sweepNode N.domain N.mean N.field a)

theorem meas_rawNice_at {Ω : Type} [MeasurableSpace Ω]
    {V : Window} {h : Ω → Fld V} {N : Ω → HalfNode}
    (hs : TwoValuedFamilySpec twoValuedFamily) (hh : Measurable h)
    (hV : Bornology.IsBounded (points V)) (hN : P212.MNode h N) (a : List ℕ) :
    MeasurableSet {ω |
      (points (sweepNode (N ω).domain (N ω).mean (N ω).field a).domain).Nonempty →
        P211.Nice (sweepNode (N ω).domain (N ω).mean (N ω).field a)} := by
  have ha := P215.mnode_sweep hs hh hN a
  apply P212.meas_imp _ (P211.meas_nice hs hh ha hV)
  simpa only [univ_inter, Set.preimage_ofPred_eq] using
    (P202.meas_hit_window isOpen_univ).preimage ha.dom

theorem meas_rawNice {Ω : Type} [MeasurableSpace Ω]
    {V : Window} {h : Ω → Fld V} {N : Ω → HalfNode}
    (hs : TwoValuedFamilySpec twoValuedFamily) (hh : Measurable h)
    (hV : Bornology.IsBounded (points V)) (hN : P212.MNode h N) :
    MeasurableSet {ω | RawNice (N ω)} := by
  simp only [RawNice, ofPred_forall]
  exact .iInter fun a => meas_rawNice_at hs hh hV hN a

theorem raw_nice_ae_at (h1 : U6_1a) (h2 : U6_2a) (h3 : L6_5)
    (a : List ℕ) : ∀ E, IsJordanWindow E → ∀ m : ℝ,
      ∀ᵐ h ∂gffLaw E (fun _ => m * heightGap),
        (points (sweepNode E m h a).domain).Nonempty →
          P211.Nice (sweepNode E m h a) := by
  induction a with
  | nil => exact fun E hE m => (P211.ae_nice h1 h2 h3 hE m).mono fun h hh _ => hh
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
        P211.Nice (sweepNode (N (A, T)).domain (N (A, T)).mean (N (A, T)).field a)
    have hq : MeasurableSet {p : Layer × Fld E | q p.1 p.2} :=
      P212.meas_imp ((measurable_const.prodMk measurable_fst)
        (P202.measurableSet_cellIndex i)) (meas_rawNice_at h1.1 measurable_snd hE.2 hN a)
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
    have hp := hT hi hn
    have hp' := (congrArg P211.Nice he) ▸ (nice_restartData _).mpr hp
    exact (nice_restartData _).mp hp'

theorem raw_nice_ae (h1 : U6_1a) (h2 : U6_2a) (h3 : L6_5)
    {E : Window} (hE : IsJordanWindow E) (m : ℝ) :
    ∀ᵐ h ∂gffLaw E (fun _ => m * heightGap), RawNice (rootNode E m h) :=
  ae_all_iff.mpr fun a => raw_nice_ae_at h1 h2 h3 a E hE m

theorem wall_rawNice_of_composition (h1 : U6_1a) (h2 : P6_1) (h3 : U6_2a) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ p W, Occurs (walls p J) W → ∀ s : Side,
      IsJordanWindow (sideWindow W s) → RawNice (P211.sideNode J W s) := by
  refine ae_all_iff.mpr fun p => ?_
  exact P211.walls_all
    (fun Ω _ V h N hh hV hN => meas_rawNice h1.1 hh hV hN)
    (fun V hV c => raw_nice_ae h1 h3 (P210.L6_5_of h1) hV c)
    h2.1 h2.2.1 p

end CriticalFK.P221
