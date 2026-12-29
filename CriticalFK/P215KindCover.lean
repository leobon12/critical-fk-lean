import CriticalFK.P215SweepCover

/-! The species of the walls covering an interior half-layer point. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10

def KindCover (S : WallSystem) (N : HalfNode) : Prop :=
  ∀ z ∈ points N.domain, z ∈ (P211.HL N).trace →
    ∃ V, Occurs S V ∧ V.loop.trace ⊆ pt '' (P211.HL N).trace ∧ pt z ∈ V.loop.trace

theorem kind_cover_of_cells {p : Bool} {S : WallSystem}
    (hS : ValidSystem p S) {N : HalfNode} (hn : P211.Nice N)
    (hb : Bornology.IsBounded (points N.domain)) {b : Bool}
    (hE : ∀ i, CellIndex N.domain (P211.HL N) i →
      (P211.ch N i).mean = N.mean + P211.sg b → P211.EW S (P211.ch N i).domain) :
    KindCover S N := by
  intro z hz hzL
  obtain ⟨O, ho, hzO, hON, A, hA, hcov⟩ := P211.near_fin hS hn.two hn.link hb hE hz
  obtain ⟨m, hm, V, hV, hp, hzV⟩ := hcov z hzO hzL
  exact ⟨V, ⟨m, hV⟩, P211.pw_sub hS hn.two hb ⟨m, hV⟩ hp, hzV⟩

section
variable {J : AuxiliaryField} (C : P211.Ctx J) {W : S10.Wall}
  (hW : Occurs (walls false J) W) {s : Side} (hs : IsJordanWindow (sideWindow W s))
  {P : S10.Wall} {r : Side} (hP : EnclosingParent (walls true J) (W.side s) P r)
  {b : Bool}
  (hA : (closure (W.side s) ∩ (sideCarpet (walls true J) P r ∪ W.loop.trace)) \ {pole} =
    pt '' (asymmetricLayer (sideWindow W s) (baseMean W s) (P211.sg b) (baseField J W s)).trace)
include C hW hs hP hA

theorem sweep_kind_cover (a : List ℕ)
    (hp : (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).present = true)
    (hl : (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).active = true) :
    KindCover (walls (a.length % 2 == 0) J)
      (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a) := by
  have hn : P211.Nice (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a) :=
    C.nice false W hW s hs a hp hl
  have hb := hs.2.subset (P214.sweepNode_domain_subset_root
    (sideWindow W s) (baseMean W s) (baseField J W s) a)
  obtain ⟨n, he | ho⟩ := Nat.even_or_odd' a.length
  · have hst := P211.st_all C hW hs hP hA n a he hp hl
    obtain ⟨d, hd⟩ : ∃ d, P211.sg d = - (restartSign (sideWindow W s)
        (baseMean W s) (P211.sg b) (baseField J W s) a) := by
      rcases hst.sign with h | h
      · exact ⟨true, by rw [h]; norm_num [P211.sg]⟩
      · exact ⟨false, by rw [h]; norm_num [P211.sg]⟩
    have hpar : (a.length % 2 == 0) = true := by simp [he]
    rw [hpar]
    apply kind_cover_of_cells (C.val true) hn hb (b := d)
    · intro i hi hm
      apply (hst.kv i hi).1
      rw [hm, hd]; ring
  · rcases List.eq_nil_or_concat a with rfl | ⟨e, j, rfl⟩
    · simp at ho
    simp only [List.concat_eq_append] at ho hp hl hn hb ⊢
    have he : e.length = 2 * n := by simp at ho; omega
    have ee := P214.sweepNode_append_singleton (sideWindow W s)
      (baseMean W s) (baseField J W s) e j
    have hp' := hp
    rw [ee] at hp'
    obtain ⟨hp0, ha0, hj⟩ := P211.next_index hp'
    have hn0 : P211.Nice (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) e) :=
      C.nice false W hW s hs e hp0 ha0
    have hst := P211.st_all C hW hs hP hA n e he hp0 ha0
    have hmean := P211.ch_mean hn0.two hj
    obtain ⟨d, hd⟩ : ∃ d, P211.sg d =
        (P211.ch (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) e) j).mean -
        (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) e).mean := by
      rcases hmean with h | h
      · exact ⟨false, by rw [h]; simp [P211.sg]⟩
      · exact ⟨true, by rw [h]; simp [P211.sg]⟩
    have hpar : ((e ++ [j]).length % 2 == 0) = false := by simp [ho]
    rw [hpar]
    apply kind_cover_of_cells (C.val false) hn hb (b := d)
    · intro i hi hm
      rw [ee] at hi hm ⊢
      have hm' : (P211.ch (P211.ch (sweepNode (sideWindow W s)
          (baseMean W s) (baseField J W s) e) j) i).mean ≠
          (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) e).mean := by
        change (P211.ch (P211.ch _ j) i).mean = (P211.ch _ j).mean + P211.sg d at hm
        rw [hd] at hm
        rcases hmean with h | h <;> intro heq <;> linarith
      obtain ⟨m, hm, hem⟩ := P211.term_cell hn0.comp hn0.kids hj hi hm'
      obtain ⟨k, hk, hek⟩ := hst.under.up m hm
      change P211.EW _ (P211.ch (P211.ch _ j) i).domain
      rw [hem, hek]
      exact P211.cell_ew (C.val false) (P202.valid_of (C.val false) hW)
        hs.2 (C.car false W hW s) hk

end
end CriticalFK.P215
