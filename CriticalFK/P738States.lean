import CriticalFK.P738Nice
import CriticalFK.P738Cells

/-! The alternating wall species throughout a raw tree, for nodes which may
contain the pole. This follows `P221RawWallStates` and `P221RawCells`. -/
set_option autoImplicit false
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P738
open S10 S11 P221

/-- What is read from one auxiliary field, exterior sides included. -/
structure Sample (J : AuxiliaryField) : Prop where
  ctx : P211.Ctx J
  pole : ∀ p V, Occurs (walls p J) V → pole ∉ V.loop.trace
  nice : ∀ p W, Occurs (walls p J) W → ∀ s, RawPNice (P211.sideNode J W s)

theorem pnice_ch_ch {c : ℝ} {N : HalfNode} {j i : ℕ} (h : PNice (nextHalf c (nextHalf c N j) i)) :
    PNice (P211.ch (P211.ch N j) i) :=
  ⟨h.dir, ⟨h.two.A, h.two.F⟩, h.rim, h.touch, h.comp, h.sel, h.inv, h.read⟩

def KE (S : WallSystem) (H : HalfNode) : Prop :=
  ∀ n, CellIndex H.domain (P211.FF H) n → PlanarWallSide S (cell H.domain (P211.FF H) n)

def KV (S : WallSystem) (N : HalfNode) (τ : ℝ) : Prop := ∀ i, CellIndex N.domain (P211.HL N) i →
  ((P211.ch N i).mean = N.mean - τ → PlanarWallSide S (P211.ch N i).domain) ∧
    ((P211.ch N i).mean = N.mean + τ → KE S (P211.ch N i))

section
variable {J : AuxiliaryField} (D : Sample J) {p : Bool} {W : S10.Wall}
  (hW : Occurs (walls p J) W)
include D hW

/-- A node which is a side of a wall has the full layer of this side. -/
theorem island {q : Bool} {H : HalfNode} (hH : PNice H)
    (hf : H.field = restrictField H.domain (liftAtWall J W))
    (hE : PlanarWallSide (walls q J) H.domain) :
    KE (walls q J) H ∧ PlanarFullCells (walls q J) H := by
  obtain ⟨V, hV, t, hd⟩ := hE
  have hVv := P202.valid_of (D.ctx.val q) hV
  have hD := P220.sideWindow_dirichlet hVv (D.pole q V hV) t
  have hn : PNice (P211.sideNode J V t) :=
    D.nice q V hV t [] (connected_of_dirichlet hD).nonempty
  obtain ⟨k, hk⟩ := (P200.D6_1a_of.2.2.2.2.1 ⊤ (liftAtWall J W) (liftAtWall J V)).1
    ((D.ctx.lift p W hW).trans (D.ctx.lift q V hV).symm)
  have ht := same_layer hH hn hd.symm (T := liftAtWall J W) (z := k) hf
    (by show restrictField _ (liftAtWall J V) = _; rw [hk]; rfl)
  have hcar : pt '' (P211.FF H).trace = sideCarpet (walls q J) V t \ {pole} := by
    rw [← ht]
    exact D.ctx.car q V hV t
  refine ⟨fun i hi => ?_, planarFullCells_of_carpet (D.ctx.val q) (D.pole q) hV hd hcar⟩
  rw [hd] at hi ⊢
  exact cell_planarWallSide (D.ctx.val q) (D.pole q) hVv hcar hi

theorem kids_ke {N : HalfNode} (hN : PlaneTwo N)
    (hf : N.field = restrictField N.domain (liftAtWall J W))
    {τ : ℝ} (hτ : τ = -1 ∨ τ = 1) (hK : KV (walls true J) N τ) {i : ℕ}
    (hi : CellIndex N.domain (P211.HL N) i) (hn : PNice (P211.ch N i)) :
    KE (walls true J) (P211.ch N i) := by
  have hf' := P212.next_field 0 N i (V := ⊤) _ le_top hf
  have : (P211.ch N i).mean = N.mean - τ ∨ (P211.ch N i).mean = N.mean + τ := by
    rcases hτ with rfl | rfl <;> rcases plane_ch_mean hN hi with h | h <;>
      first | (left; linarith) | (right; linarith)
  rcases this with h | h
  · exact (island D hW hn hf' ((hK i hi).1 h)).1
  · exact (hK i hi).2 h
end

/-- From a node to its returns. -/
theorem to_return {S : WallSystem} {H : HalfNode} (hc : P211.Comp2 H) (hk : PlaneKids H)
    (hK : KE S H) {i : ℕ} (hi : CellIndex H.domain (P211.HL H) i)
    (hne : H.mean ≠ (P211.ch H i).mean) :
    KV S (P211.ch H i) (H.mean - (P211.ch H i).mean) := by
  intro l hl
  constructor
  · intro hm
    obtain ⟨n, hn, e⟩ := plane_term_cell hc hk hi hl fun h => hne (by linarith)
    rw [e]; exact hK n hn
  · intro hm n hn
    obtain ⟨m, hm1, e⟩ := plane_ret_cell hc hk hi hl (by linarith) hn
    rw [e]; exact hK m hm1

/-- The state at even generations. -/
structure State (J : AuxiliaryField) (N : HalfNode) (τ : ℝ) : Prop where
  sign : τ = -1 ∨ τ = 1
  other : KV (walls true J) N τ
  ordinary : KE (walls false J) N
  full : PlanarFullCells (walls false J) N

section
variable {J : AuxiliaryField} (D : Sample J) {p : Bool} {W : S10.Wall}
  (hW : Occurs (walls p J) W) (R : HalfNode) (hR : RawPNice R)
  (hf : R.field = restrictField R.domain (liftAtWall J W))
include D hW hR hf

theorem state_step {b : List ℕ} {j i : ℕ} {τ : ℝ}
    (hne : (points (sweepNode R.domain R.mean R.field (b ++ [j] ++ [i])).domain).Nonempty)
    (hS : State J (sweepNode R.domain R.mean R.field b) τ) :
    State J (sweepNode R.domain R.mean R.field (b ++ [j] ++ [i]))
      ((sweepNode R.domain R.mean R.field (b ++ [j])).mean -
        (sweepNode R.domain R.mean R.field (b ++ [j] ++ [i])).mean) := by
  have hne1 := hne.mono (P214.sweepNode_domain_subset R.domain R.mean R.field (b ++ [j]) [i])
  have hne0 := hne1.mono (P214.sweepNode_domain_subset R.domain R.mean R.field b [j])
  have hj := raw_step_index R b j hne1
  have hi := raw_step_index R (b ++ [j]) i hne
  have hn := hR b hne0
  have hk := hR.geometry.kids b
  have hfb := raw_node_field R (liftAtWall J W) hf b
  have hH := hR (b ++ [j]) hne1
  have hkH := hR.geometry.kids (b ++ [j])
  have hM := hR (b ++ [j] ++ [i]) hne
  have hfM := raw_node_field R (liftAtWall J W) hf (b ++ [j] ++ [i])
  rw [P214.sweepNode_append_singleton] at hi hH hkH
  rw [P214.sweepNode_append_singleton, P214.sweepNode_append_singleton] at hM hfM ⊢
  set N := sweepNode R.domain R.mean R.field b
  have hM' : PNice (P211.ch (P211.ch N j) i) := pnice_ch_ch hM
  have hK := kids_ke D hW hn.two hfb hS.sign hS.other hj (pnice_ch hH)
  have hmean := plane_ch_mean hH.two hi
  have hdiff : (P211.ch N j).mean ≠ (P211.ch (P211.ch N j) i).mean := by
    rcases hmean with h | h
    · intro he; exact absurd (he.trans h) (by
        change (P211.ch N j).mean ≠ (P211.ch N j).mean - 1; linarith)
    · intro he; exact absurd (he.trans h) (by
        change (P211.ch N j).mean ≠ (P211.ch N j).mean + 1; linarith)
  have hs2 : KE (walls false J) (P211.ch (P211.ch N j) i) ∧
      PlanarFullCells (walls false J) (P211.ch (P211.ch N j) i) := by
    by_cases hm : (P211.ch (P211.ch N j) i).mean = N.mean
    · constructor
      · intro k hk'
        obtain ⟨l, hl, he⟩ := plane_ret_cell hn.comp hk hj hi hm hk'
        rw [he]
        exact hS.ordinary l hl
      · exact planarFullCells_under (D.ctx.val false) hS.full
          (under_step_plane (P211.under_refl _) hn.comp hk hj hi hm)
          ((P202.cell_le' _ _ _).trans (P202.cell_le' _ _ _)) hM'.two
    · obtain ⟨l, hl, he⟩ := plane_term_cell hn.comp hk hj hi hm
      exact island D hW hM' hfM (by rw [he]; exact hS.ordinary l hl)
  refine ⟨?_, to_return hH.comp hkH hK hi hdiff, hs2.1, hs2.2⟩
  rcases hmean with h | h
  · right
    change (P211.ch N j).mean - (P211.ch (P211.ch N j) i).mean = 1
    rw [show (P211.ch (P211.ch N j) i).mean = (P211.ch N j).mean - 1 from h]; ring
  · left
    change (P211.ch N j).mean - (P211.ch (P211.ch N j) i).mean = -1
    rw [show (P211.ch (P211.ch N j) i).mean = (P211.ch N j).mean + 1 from h]; ring

variable {τ : ℝ} (hS : State J R τ)
include hS

theorem even_states (n : ℕ) : ∀ a : List ℕ, a.length = 2 * n →
    (points (sweepNode R.domain R.mean R.field a).domain).Nonempty →
      State J (sweepNode R.domain R.mean R.field a) (rawSign R τ a) := by
  induction n with
  | zero =>
    intro a ha _
    obtain rfl := List.length_eq_zero_iff.mp ha
    exact ⟨hS.sign, hS.other, hS.ordinary, hS.full⟩
  | succ n ih =>
    intro a ha hne
    rcases List.eq_nil_or_concat a with rfl | ⟨e, i, rfl⟩
    · simp at ha
    rcases List.eq_nil_or_concat e with rfl | ⟨b, j, rfl⟩
    · simp at ha; omega
    simp only [List.concat_eq_append] at ha hne ⊢
    have hlen : b.length = 2 * n := by simp at ha; omega
    have hne0 := (hne.mono (P214.sweepNode_domain_subset R.domain R.mean R.field (b ++ [j]) [i])).mono
      (P214.sweepNode_domain_subset R.domain R.mean R.field b [j])
    have h := state_step D hW R hR hf hne (ih b hlen hne0)
    simpa only [rawSign, List.append_eq_nil_iff, List.cons_ne_nil, and_false, ↓reduceIte,
      List.dropLast_concat] using h

theorem odd_full (hF : ∀ i, CellIndex R.domain (P211.HL R) i →
      PlanarFullCells (walls true J) (P211.ch R i)) (n : ℕ) :
    ∀ a : List ℕ, a.length = 2 * n + 1 →
      (points (sweepNode R.domain R.mean R.field a).domain).Nonempty →
        PlanarFullCells (walls true J) (sweepNode R.domain R.mean R.field a) := by
  induction n with
  | zero =>
    intro a ha hne
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp (by omega : a.length = 1)
    exact hF i (raw_step_index R [] i hne)
  | succ n ih =>
    intro a ha hne
    rcases List.eq_nil_or_concat a with rfl | ⟨e, k, rfl⟩
    · simp at ha
    rcases List.eq_nil_or_concat e with rfl | ⟨d, i, rfl⟩
    · simp at ha
    simp only [List.concat_eq_append] at ha hne ⊢
    have hd : d.length = 2 * n + 1 := by simp at ha; omega
    have he : (d ++ [i]).length = 2 * (n + 1) := by simp [hd]; omega
    have hne1 := hne.mono (P214.sweepNode_domain_subset R.domain R.mean R.field (d ++ [i]) [k])
    have hne0 := hne1.mono (P214.sweepNode_domain_subset R.domain R.mean R.field d [i])
    have hi := raw_step_index R d i hne1
    have hk := raw_step_index R (d ++ [i]) k hne
    have hnd := hR d hne0
    have hkd := hR.geometry.kids d
    have hne' := hR (d ++ [i]) hne1
    have hna := hR (d ++ [i] ++ [k]) hne
    have hst := even_states D hW R hR hf hS (n + 1) (d ++ [i]) he hne1
    have hsg : rawSign R τ (d ++ [i]) =
        (sweepNode R.domain R.mean R.field d).mean -
          (sweepNode R.domain R.mean R.field (d ++ [i])).mean := by
      simp only [rawSign, List.append_eq_nil_iff, List.cons_ne_nil, and_false,
        ↓reduceIte, List.dropLast_concat]
    have hfield := raw_node_field R (liftAtWall J W) hf (d ++ [i] ++ [k])
    rw [P214.sweepNode_append_singleton] at hna hfield ⊢
    by_cases hm : (P211.ch (sweepNode R.domain R.mean R.field (d ++ [i])) k).mean =
        (sweepNode R.domain R.mean R.field d).mean
    · rw [P214.sweepNode_append_singleton] at hk hm hna ⊢
      have h := planarFullCells_under (D.ctx.val true) (ih d hd hne0)
        (under_step_plane (P211.under_refl _) hnd.comp hkd hi hk hm)
        ((P202.cell_le' _ _ _).trans (P202.cell_le' _ _ _))
        (pnice_ch_ch hna).two
      exact h
    · have hlow : (P211.ch (sweepNode R.domain R.mean R.field (d ++ [i])) k).mean =
          (sweepNode R.domain R.mean R.field (d ++ [i])).mean - rawSign R τ (d ++ [i]) := by
        have hsign := hst.sign
        have hc := plane_ch_mean hne'.two hk
        rw [hsg] at hsign ⊢
        rcases hsign with hsign | hsign <;> rcases hc with hc | hc <;>
          first | linarith | (exfalso; apply hm; linarith)
      exact (island D hW (pnice_ch hna) hfield ((hst.other k hk).1 hlow)).2
end
end CriticalFK.P738
