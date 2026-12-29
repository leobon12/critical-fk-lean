import CriticalFK.P221RawRoot
import CriticalFK.P221RawExitMesh
import CriticalFK.P221PresentCover

/-! The raw mesh estimate for bounded ordinary wall sides, including the
wall-state input at every restart. -/
noncomputable section
open Set MeasureTheory Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10

theorem raw_wall_cells {J : AuxiliaryField} (C : P211.Ctx J)
    {p : Bool} {W : S10.Wall} (hW : Occurs (walls p J) W)
    (R : HalfNode) (τ : ℝ) (hS : RawEvenWallState J R τ)
    (hR : RawNice R) (hb : Bornology.IsBounded (points R.domain))
    (hf : R.field = restrictField R.domain (liftAtWall J W))
    (a : List ℕ) (hne : (points (sweepNode R.domain R.mean R.field a).domain).Nonempty) :
    ∃ q, P211.KE (walls q J) (sweepNode R.domain R.mean R.field a) := by
  obtain ⟨n, he | ho⟩ := Nat.even_or_odd' a.length
  · exact ⟨false, (raw_even_wall_states C hW R τ hS hR hb hf n a he hne).ordinary⟩
  · rcases List.eq_nil_or_concat a with rfl | ⟨e, j, rfl⟩
    · simp at ho
    simp only [List.concat_eq_append] at ho hne ⊢
    have he : e.length = 2 * n := by simp at ho; omega
    have hne0 := hne.mono (P214.sweepNode_domain_subset R.domain R.mean R.field e [j])
    have hst := raw_even_wall_states C hW R τ hS hR hb hf n e he hne0
    have hj := raw_step_index R e j hne
    have hn := hR e hne0
    have hch := hR (e ++ [j]) hne
    rw [P214.sweepNode_append_singleton] at hch ⊢
    refine ⟨true, ?_⟩
    exact P211.kids_ke C hW hn.two (raw_node_field R _ hf e)
      (hb.subset (P214.sweepNode_domain_subset_root _ _ _ e))
      hst.sign hst.other hj (P211.nice_ch hch)

theorem finite_large_raw_wall {J : AuxiliaryField} (C : P211.Ctx J)
    (hp : ∀ p W, Occurs (walls p J) W → pole ∉ W.loop.trace)
    {p : Bool} {W : S10.Wall} (hW : Occurs (walls p J) W)
    (R : HalfNode) (τ : ℝ) (hS : RawEvenWallState J R τ)
    (hR : RawNice R) (hb : Bornology.IsBounded (points R.domain))
    (hf : R.field = restrictField R.domain (liftAtWall J W))
    (hm : rawProperty PresentCover R) {ε : ℝ} (hε : 0 < ε) :
    {a : List ℕ | ε ≤ diam (closure (points (sweepNode R.domain R.mean R.field a).domain))}.Finite :=
  finite_large_raw_of_present J C.val hp R hR hb
    (raw_wall_cells C hW R τ hS hR hb hf)
    (fun a ha _ he => finite_large_present_of_cover (hm a ha) he) hε

theorem finite_large_raw_side {J : AuxiliaryField} (C : P211.Ctx J)
    (hp : ∀ p W, Occurs (walls p J) W → pole ∉ W.loop.trace)
    {W : S10.Wall} (hW : Occurs (walls false J) W)
    {s : Side} (hs : IsJordanWindow (sideWindow W s))
    {P : S10.Wall} {r : Side} (hP : EnclosingParent (walls true J) (W.side s) P r)
    {b : Bool}
    (hA : (closure (W.side s) ∩ (sideCarpet (walls true J) P r ∪ W.loop.trace)) \ {pole} =
      pt '' (P211.AL (P211.sideNode J W s) (P211.sg b)).trace)
    (hR : RawNice (P211.sideNode J W s))
    (hm : rawProperty PresentCover (P211.sideNode J W s)) {ε : ℝ} (hε : 0 < ε) :
    {a : List ℕ | ε ≤ diam (closure (points
      (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).domain))}.Finite :=
  finite_large_raw_wall C hp hW (P211.sideNode J W s) (P211.sg b)
    (raw_root_state C hW hs hP hA) hR hs.2 rfl hm hε

end CriticalFK.P221
