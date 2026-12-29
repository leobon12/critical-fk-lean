import CriticalFK.P221RawNice
import CriticalFK.P215FullCells

/-! Wall cells and the alternating wall species throughout a raw tree.
The two-step argument includes both returns and exits at a stopping height. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10

theorem wall_cells_of_island {J : AuxiliaryField} (C : P211.Ctx J)
    {p q : Bool} {W : S10.Wall} (hW : Occurs (walls p J) W)
    {H : HalfNode} (hH : P211.Nice H)
    (hf : H.field = restrictField H.domain (liftAtWall J W))
    (hb : Bornology.IsBounded (points H.domain))
    (hE : P211.EW (walls q J) H.domain) : P211.KE (walls q J) H := by
  obtain ⟨V, hV, t, he⟩ := hE
  have hVv := P202.valid_of (C.val q) hV
  have hd : sideWindow V t = H.domain := by
    apply TopologicalSpace.Opens.ext
    show points (sideWindow V t) = points H.domain
    rw [P209.points_sideWindow hVv, he]
    ext z
    exact P211.pt_mem
  have hbV : Bornology.IsBounded (points (sideWindow V t)) := hd.symm ▸ hb
  have hJ := P211.jordan_side hVv hbV
  have hn : P211.Nice (P211.sideNode J V t) := C.nice q V hV t hJ [] rfl rfl
  obtain ⟨k, hk⟩ := (P200.D6_1a_of.2.2.2.2.1 ⊤ (liftAtWall J W) (liftAtWall J V)).1
    ((C.lift p W hW).trans (C.lift q V hV).symm)
  obtain ⟨hne, hcn⟩ := P211.side_window_conn hVv (P211.bounded_no_pole hVv hbV)
    (t := t) Subset.rfl
  have hD := P202.admissible_of_dirichlet (P212.isDirichlet_of_jordan hJ)
  rw [hd] at hne hcn hD
  have ht := P211.same_layer hH hn hd hb hne hcn hD (T := liftAtWall J W)
    (z := k) hf (by show restrictField _ (liftAtWall J V) = _; rw [hk]; rfl)
  have hcar : pt '' (P211.FF H).trace = sideCarpet (walls q J) V t \ {pole} := by
    rw [← ht]
    exact C.car q V hV t
  intro i hi
  rw [← hd] at hi ⊢
  exact P211.cell_ew (C.val q) hVv hbV hcar hi

structure RawEvenWallState (J : AuxiliaryField) (N : HalfNode) (τ : ℝ) : Prop where
  sign : τ = -1 ∨ τ = 1
  other : P211.KV (walls true J) N τ
  ordinary : P211.KE (walls false J) N

theorem raw_wall_state_step {J : AuxiliaryField} (C : P211.Ctx J)
    {p : Bool} {W : S10.Wall} (hW : Occurs (walls p J) W)
    {N : HalfNode} {τ : ℝ} (hS : RawEvenWallState J N τ)
    (hN : P211.Nice N) (hb : Bornology.IsBounded (points N.domain))
    (hf : N.field = restrictField N.domain (liftAtWall J W))
    {j i : ℕ} (hj : CellIndex N.domain (P211.HL N) j)
    (hi : CellIndex (P211.ch N j).domain (P211.HL (P211.ch N j)) i)
    (hH : P211.Nice (P211.ch N j)) (hM : P211.Nice (P211.ch (P211.ch N j) i)) :
    RawEvenWallState J (P211.ch (P211.ch N j) i)
      ((P211.ch N j).mean - (P211.ch (P211.ch N j) i).mean) := by
  have hK := P211.kids_ke C hW hN.two hf hb hS.sign hS.other hj hH
  have hmean := P211.ch_mean hH.two hi
  have hdiff : (P211.ch N j).mean ≠ (P211.ch (P211.ch N j) i).mean := by
    rcases hmean with h | h <;> linarith
  refine ⟨?_, P211.to_return hH hK hi rfl hdiff, ?_⟩
  · rcases hmean with h | h
    · right; linarith
    · left; linarith
  · by_cases hm : (P211.ch (P211.ch N j) i).mean = N.mean
    · intro k hk
      obtain ⟨l, hl, he⟩ := P211.ret_cell hN.comp hN.kids hj hi hm hk
      rw [he]
      exact hS.ordinary l hl
    · obtain ⟨l, hl, he⟩ := P211.term_cell hN.comp hN.kids hj hi hm
      apply wall_cells_of_island C hW hM
      · exact P212.next_field 0 _ i (V := ⊤) _ le_top
          (P212.next_field 0 N j (V := ⊤) _ le_top hf)
      · exact hb.subset ((P202.cell_le' _ _ _).trans (P202.cell_le' _ _ _))
      · rw [he]
        exact hS.ordinary l hl

def rawSign (R : HalfNode) (τ : ℝ) (a : List ℕ) : ℝ :=
  if a = [] then τ else
    (sweepNode R.domain R.mean R.field a.dropLast).mean -
      (sweepNode R.domain R.mean R.field a).mean

theorem raw_even_wall_states {J : AuxiliaryField} (C : P211.Ctx J)
    {p : Bool} {W : S10.Wall} (hW : Occurs (walls p J) W)
    (R : HalfNode) (τ : ℝ) (hS : RawEvenWallState J R τ)
    (hR : RawNice R) (hb : Bornology.IsBounded (points R.domain))
    (hf : R.field = restrictField R.domain (liftAtWall J W)) (n : ℕ) :
    ∀ a : List ℕ, a.length = 2 * n →
      (points (sweepNode R.domain R.mean R.field a).domain).Nonempty →
        RawEvenWallState J (sweepNode R.domain R.mean R.field a) (rawSign R τ a) := by
  induction n with
  | zero =>
    intro a ha _
    obtain rfl := List.length_eq_zero_iff.mp ha
    exact ⟨hS.sign, hS.other, hS.ordinary⟩
  | succ n ih =>
    intro a ha hne
    rcases List.eq_nil_or_concat a with rfl | ⟨e, i, rfl⟩
    · simp at ha
    rcases List.eq_nil_or_concat e with rfl | ⟨b, j, rfl⟩
    · simp at ha; omega
    simp only [List.concat_eq_append] at ha hne ⊢
    have hlen : b.length = 2 * n := by simp at ha; omega
    have hne1 := hne.mono (P214.sweepNode_domain_subset R.domain R.mean R.field (b ++ [j]) [i])
    have hne0 := hne1.mono (P214.sweepNode_domain_subset R.domain R.mean R.field b [j])
    have hj : CellIndex (sweepNode R.domain R.mean R.field b).domain
        (P211.HL (sweepNode R.domain R.mean R.field b)) j := by
      obtain ⟨z, hz⟩ := hne1
      rw [P214.sweepNode_append_singleton] at hz
      exact P202.index_of_mem hz
    have hi : CellIndex (P211.ch (sweepNode R.domain R.mean R.field b) j).domain
        (P211.HL (P211.ch (sweepNode R.domain R.mean R.field b) j)) i := by
      obtain ⟨z, hz⟩ := hne
      rw [P214.sweepNode_append_singleton, P214.sweepNode_append_singleton] at hz
      exact P202.index_of_mem hz
    have hfield : (sweepNode R.domain R.mean R.field b).field =
        restrictField (sweepNode R.domain R.mean R.field b).domain (liftAtWall J W) := by
      rw [P211.field_restrict]
      exact (congrArg (restrictField (sweepNode R.domain R.mean R.field b).domain) hf).trans
        (Lib.N21_2.restrictField_trans
          (P214.sweepNode_domain_subset_root R.domain R.mean R.field b) le_top _)
    have hH := hR (b ++ [j]) hne1
    have hM := hR (b ++ [j] ++ [i]) hne
    rw [P214.sweepNode_append_singleton] at hH
    rw [P214.sweepNode_append_singleton, P214.sweepNode_append_singleton] at hM
    have hM' := P211.nice_ch hM
    have hs := raw_wall_state_step C hW (ih b hlen hne0) (hR b hne0)
      (hb.subset (P214.sweepNode_domain_subset_root R.domain R.mean R.field b))
      hfield hj hi (P211.nice_ch hH) hM'
    simp only [rawSign, List.append_eq_nil_iff, List.cons_ne_nil, and_false, ↓reduceIte,
      List.dropLast_concat, P214.sweepNode_append_singleton]
    exact ⟨hs.sign, hs.other, hs.ordinary⟩

end CriticalFK.P221
