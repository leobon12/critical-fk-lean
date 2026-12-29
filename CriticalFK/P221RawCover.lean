import CriticalFK.P221RawCells
import CriticalFK.P215KindCover

/-! Wall coverage, with a rim contact, at all nonempty raw nodes. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10

def AttachedWallCover (S : WallSystem) (N : HalfNode) : Prop :=
  ∀ z ∈ points N.domain, z ∈ (P211.HL N).trace →
    ∃ V, Occurs S V ∧ V.loop.trace ⊆ pt '' (P211.HL N).trace ∧
      pt z ∈ V.loop.trace ∧
      (V.loop.trace ∩ frontier (onSphere N.domain)).Nonempty

theorem attachedWallCover_of_cells {p : Bool} {S : WallSystem}
    (hS : ValidSystem p S) {N : HalfNode} (hn : P211.Nice N)
    (hb : Bornology.IsBounded (points N.domain)) {b : Bool}
    (hE : ∀ i, CellIndex N.domain (P211.HL N) i →
      (P211.ch N i).mean = N.mean + P211.sg b → P211.EW S (P211.ch N i).domain) :
    AttachedWallCover S N := by
  intro z hz hzL
  obtain ⟨O, ho, hzO, hON, A, hA, hcov⟩ := P211.near_fin hS hn.two hn.link hb hE hz
  obtain ⟨m, hm, V, hV, hp, hzV⟩ := hcov z hzO hzL
  exact ⟨V, ⟨m, hV⟩, P211.pw_sub hS hn.two hb ⟨m, hV⟩ hp, hzV,
    P215.pw_touches_rim hS hn.two hb ⟨m, hV⟩ hp⟩

theorem AttachedWallCover.kindCover {S : WallSystem} {N : HalfNode}
    (h : AttachedWallCover S N) : P215.KindCover S N := by
  intro z hz hzL
  obtain ⟨V, hV, hsub, hzV, _⟩ := h z hz hzL
  exact ⟨V, hV, hsub, hzV⟩

section
variable {J : AuxiliaryField} (C : P211.Ctx J)
  {p : Bool} {W : S10.Wall} (hW : Occurs (walls p J) W)
  (R : HalfNode) (τ : ℝ) (hS : RawEvenWallState J R τ)
  (hR : RawNice R) (hb : Bornology.IsBounded (points R.domain))
  (hf : R.field = restrictField R.domain (liftAtWall J W))
include C hW hS hR hb hf

theorem raw_attached_wall_cover (a : List ℕ)
    (hne : (points (sweepNode R.domain R.mean R.field a).domain).Nonempty) :
    AttachedWallCover (walls (a.length % 2 == 0) J)
      (sweepNode R.domain R.mean R.field a) := by
  have hn := hR a hne
  have hb' := hb.subset (P214.sweepNode_domain_subset_root R.domain R.mean R.field a)
  obtain ⟨n, he | ho⟩ := Nat.even_or_odd' a.length
  · have hst := raw_even_wall_states C hW R τ hS hR hb hf n a he hne
    obtain ⟨b, hb⟩ : ∃ b, P211.sg b = -rawSign R τ a := by
      rcases hst.sign with h | h
      · exact ⟨true, by rw [h]; norm_num [P211.sg]⟩
      · exact ⟨false, by rw [h]; norm_num [P211.sg]⟩
    have hpar : (a.length % 2 == 0) = true := by simp [he]
    rw [hpar]
    apply attachedWallCover_of_cells (C.val true) hn hb' (b := b)
    intro i hi hm
    apply (hst.other i hi).1
    rw [hm, hb]; ring
  · rcases List.eq_nil_or_concat a with rfl | ⟨e, j, rfl⟩
    · simp at ho
    simp only [List.concat_eq_append] at ho hne hn hb' ⊢
    have he : e.length = 2 * n := by simp at ho; omega
    have hne0 := hne.mono (P214.sweepNode_domain_subset R.domain R.mean R.field e [j])
    have hj := raw_step_index R e j hne
    have hn0 := hR e hne0
    have hst := raw_even_wall_states C hW R τ hS hR hb hf n e he hne0
    have hmean := P211.ch_mean hn0.two hj
    obtain ⟨b, hbs⟩ : ∃ b, P211.sg b =
        (P211.ch (sweepNode R.domain R.mean R.field e) j).mean -
          (sweepNode R.domain R.mean R.field e).mean := by
      rcases hmean with h | h
      · exact ⟨false, by rw [h]; simp [P211.sg]⟩
      · exact ⟨true, by rw [h]; simp [P211.sg]⟩
    have hpar : ((e ++ [j]).length % 2 == 0) = false := by simp [ho]
    rw [hpar]
    apply attachedWallCover_of_cells (C.val false) hn hb' (b := b)
    intro i hi hm
    rw [P214.sweepNode_append_singleton] at hi hm ⊢
    have hm' : (P211.ch (P211.ch (sweepNode R.domain R.mean R.field e) j) i).mean ≠
        (sweepNode R.domain R.mean R.field e).mean := by
      change (P211.ch (P211.ch _ j) i).mean = (P211.ch _ j).mean + P211.sg b at hm
      rw [hbs] at hm
      rcases hmean with h | h <;> intro heq <;> linarith
    obtain ⟨m, hm, hem⟩ := P211.term_cell hn0.comp hn0.kids hj hi hm'
    change P211.EW _ (P211.ch (P211.ch _ j) i).domain
    rw [hem]
    exact hst.ordinary m hm

theorem raw_full_or_cover
    (hF : P215.FullCells (walls false J) R)
    (hFirst : ∀ i, CellIndex R.domain (P211.HL R) i →
      P215.FullCells (walls true J) (P211.ch R i))
    (a : List ℕ) (hne : (points (sweepNode R.domain R.mean R.field a).domain).Nonempty)
    (q : Bool) :
    P215.FullCells (walls q J) (sweepNode R.domain R.mean R.field a) ∨
      P215.KindCover (walls q J) (sweepNode R.domain R.mean R.field a) := by
  have hc := (raw_attached_wall_cover C hW R τ hS hR hb hf a hne).kindCover
  obtain ⟨n, he | ho⟩ := Nat.even_or_odd' a.length
  · have hk : (a.length % 2 == 0) = true := by simp [he]
    rw [hk] at hc
    cases q
    · exact Or.inl (raw_even_fullCells C hW R τ hS hR hb hf hF n a he hne)
    · exact Or.inr hc
  · have hk : (a.length % 2 == 0) = false := by simp [ho]
    rw [hk] at hc
    cases q
    · exact Or.inr hc
    · exact Or.inl (raw_odd_fullCells C hW R τ hS hR hb hf hFirst n a ho hne)

end
end CriticalFK.P221
