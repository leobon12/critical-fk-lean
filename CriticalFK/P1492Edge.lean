import CriticalFK.P1492Fwd

/-! P1492: every state of the second walk, and from it the class of every edge of the second map. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P1487

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}
  {W W' : ℕ} {S C : ℕ → EmbeddedDisk M} {g : ℕ → F14.Step} {h f : ℕ → ℤ}
  {S' C' : ℕ → EmbeddedDisk M'} {g' : ℕ → F14.Step} {h' f' : ℕ → ℤ}
  {w : Walk M W S C g h f} {w' : Walk M' W' S' C' g' h' f'} {a a' n₁ c n₂ : ℕ} {l l' r r' β ζ : ℤ} {Win : ℤ → Prop} {δ : ℤ}
  {near far : Set (FlagSphere M.1.val)}

variable (H : Two w w' a a' n₁ c n₂ l l' r r' β ζ Win δ near far) {R : ℕ → TutteSide M → TutteSide M' → Prop}
  (hR : Pars S h f S' a a' n₁ c n₂ l r R)
include H hR

namespace Two

theorem v₁ (i : ℕ) : i ≤ n₁ → ∀ L s s', LP S h S' h' l l' r r' (a+i) (a'+i) L s s' →
    V near far (Rel S S' h' a a' n₁ c n₂ Win δ h R) (GapF S' a' n₁ c) (OutF W' S' h' a' n₁ c n₂ Win δ) s s' := by
  induction i with
  | zero => exact fun _ L s s' h => H.v₀ h
  | succ i ih => exact fun hi L s s' h => v_succ hR (.inl ⟨i, hi, rfl, rfl⟩) (H.state₁ (i := i) (by omega)).2.2 (H.state₁ hi).2.2 (ih (by omega)) h

theorem mid₁ (i : ℕ) : i ≤ n₁ → ∀ j < (S' (a'+i)).filling.1, ∀ s', sd (S' (a'+i)) j = some s' → r' ≤ h' (a'+i) - j → h' (a'+i) - j < l' →
    ∃ t', bs M' t' = s' ∧ OutF W' S' h' a' n₁ c n₂ Win δ t' := by
  induction i with
  | zero => exact fun _ j hj s' hs h1 h2 => H.mid₀ hj hs ⟨h1, h2⟩
  | succ i ih => exact fun hi j hj s' hs h1 h2 => H.mid_succ hR (.inl ⟨i, hi, rfl, rfl⟩) (H.state₁ hi).2.2 (ih (by omega)) hj hs h1 h2

/-- During the gap: near, or an old slot with a label outside of the bands. -/
theorem gapState {x j : ℕ} {s'} (h1 : a' + n₁ ≤ x) (h2 : x ≤ a' + n₁ + c) (hj : j < (S' x).filling.1) (hs : sd (S' x) j = some s') :
    Cls near (Rel S S' h' a a' n₁ c n₂ Win δ h R) (GapF S' a' n₁ c) s' ∨ ζ + (r' - r) ≤ h' x - j ∧ h' x - j < β + (l' - l) := by
  have l1 := H.len'
  have b := H.band
  rcases w'.prov h1 (by omega) hj hs with ⟨y, h3, h4, t, h5, h6⟩ | ⟨i, h3, h4, h5⟩
  · exact .inl (.inl ⟨t, h5, y, h3, by omega, h6⟩)
  · by_cases hb : β + (l' - l) ≤ h' (a'+n₁) - i ∨ h' (a'+n₁) - i < ζ + (r' - r)
    · left
      rcases partner (H.state₁ le_rfl).2.2 h3 h4 with ⟨s, L, h6, h7⟩ | h6
      · refine (H.v₁ hR n₁ le_rfl L s s' h6).toNear H.disj ?_
        obtain ⟨k, k', hk, hk', e1, e2, rfl, e3⟩ := h6
        rw [← sd_trace e1]
        exact H.nearSlot₁ k hk (by have := H.sep; have := H.sep'; omega)
      · omega
    · right
      have h7 := H.low' x h1 h2
      have h8 := H.low' (a'+n₁) le_rfl (by omega)
      rcases h5 with ⟨rfl, rfl⟩ | ⟨-, h9, h10, h11⟩
      · omega
      · rcases Nat.eq_zero_or_pos j with rfl | h12
        · have := h11 rfl; omega
        · have := h10 h12; omega

omit hR in
theorem old' {j : ℕ} {s'} (_ : j < (S' (a'+n₁+c)).filling.1) (hs : sd (S' (a'+n₁+c)) j = some s')
    (h1 : ζ + (r' - r) ≤ h' (a'+n₁+c) - j ∧ h' (a'+n₁+c) - j < β + (l' - l)) :
    ∃ i < (S' (a'+n₁)).filling.1, sd (S' (a'+n₁)) i = some s' ∧ h' (a'+n₁) - i = h' (a'+n₁+c) - j := by
  have l1 := H.len'
  have p := w'.persist (u := a'+n₁) (v := a'+n₁+c) (by omega) (by omega) (L := h' (a'+n₁+c) - j) fun x h2 h3 => by
    have := H.low' x h2 h3; omega
  have h7 := H.low' (a'+n₁) le_rfl (by omega)
  have h8 := w'.per (a'+n₁) (by omega)
  rw [show (h' (a'+n₁+c) - (h' (a'+n₁+c) - j)).toNat = j by omega, hs] at p
  exact ⟨_, by omega, p.symm, by omega⟩

omit hR in
theorem old {j : ℕ} {s} (_ : j < (S (a+n₁+c)).filling.1) (hs : sd (S (a+n₁+c)) j = some s)
    (h1 : ζ ≤ h (a+n₁+c) - j ∧ h (a+n₁+c) - j < β) :
    ∃ i < (S (a+n₁)).filling.1, sd (S (a+n₁)) i = some s ∧ h (a+n₁) - i = h (a+n₁+c) - j := by
  have l1 := H.len
  have p := w.persist (u := a+n₁) (v := a+n₁+c) (by omega) (by omega) (L := h (a+n₁+c) - j) fun x h2 h3 => by
    have := H.low x h2 h3; omega
  have h7 := H.low (a+n₁) le_rfl (by omega)
  have h8 := w.per (a+n₁) (by omega)
  rw [show (h (a+n₁+c) - (h (a+n₁+c) - j)).toNat = j by omega, hs] at p
  exact ⟨_, by omega, p.symm, by omega⟩

theorem v₂ (i : ℕ) : i ≤ n₂ → ∀ L s s', LP S h S' h' l l' r r' (a+n₁+c+i) (a'+n₁+c+i) L s s' →
    V near far (Rel S S' h' a a' n₁ c n₂ Win δ h R) (GapF S' a' n₁ c) (OutF W' S' h' a' n₁ c n₂ Win δ) s s' := by
  induction i with
  | zero =>
    intro _ L s s' hl
    have sp := H.sep
    have sp' := H.sep'
    have b := H.band
    simp only [Nat.add_zero] at hl
    obtain ⟨k, k', hk, hk', e1, e2, rfl, e3⟩ := hl
    by_cases hb : β ≤ h (a+n₁+c) - k ∨ h (a+n₁+c) - k < ζ
    · refine .inr (.inl ⟨?_, ?_⟩)
      · rw [← sd_trace e1]; exact H.nearSlot₂ k hk hb
      · rcases H.gapState hR (Nat.le_add_right _ _) le_rfl hk' e2 with h1 | h1
        · exact h1
        · omega
    · obtain ⟨i, hi, h1, h2⟩ := H.old hk e1 (by omega)
      obtain ⟨i', hi', h1', h2'⟩ := H.old' hk' e2 (by omega)
      exact H.v₁ hR n₁ le_rfl _ s s' ⟨i, i', hi, hi', h1, h1', rfl, by omega⟩
  | succ i ih => exact fun hi L s s' h => v_succ hR (.inr ⟨i, hi, rfl, rfl⟩) (H.state₂ (i := i) (by omega)).2.2 (H.state₂ hi).2.2 (ih (by omega)) h

theorem mid₂ (i : ℕ) : i ≤ n₂ → ∀ j < (S' (a'+n₁+c+i)).filling.1, ∀ s', sd (S' (a'+n₁+c+i)) j = some s' → r' ≤ h' (a'+n₁+c+i) - j →
    h' (a'+n₁+c+i) - j < l' → ∃ t', bs M' t' = s' ∧ OutF W' S' h' a' n₁ c n₂ Win δ t' := by
  induction i with
  | zero =>
    intro _ j hj s' hs h1 h2
    have b := H.band
    simp only [Nat.add_zero] at hj hs h1 h2
    obtain ⟨i, hi, h3, h4⟩ := H.old' hj hs (by omega)
    exact H.mid₁ hR n₁ le_rfl i hi s' h3 (by omega) (by omega)
  | succ i ih => exact fun hi j hj s' hs h1 h2 => H.mid_succ hR (.inr ⟨i, hi, rfl, rfl⟩) (H.state₂ hi).2.2 (ih (by omega)) hj hs h1 h2

/-- After the second interval everything is far. -/
theorem endState {x j : ℕ} {s'} (h1 : a' + n₁ + c + n₂ ≤ x) (h2 : x ≤ W') (hj : j < (S' x).filling.1) (hs : sd (S' x) j = some s') :
    Cls far (Rel S S' h' a a' n₁ c n₂ Win δ h R) (OutF W' S' h' a' n₁ c n₂ Win δ) s' := by
  rcases w'.prov h1 h2 hj hs with ⟨y, h3, h4, t, h5, h6⟩ | ⟨i, h3, h4, -⟩
  · exact .inl ⟨t, h5, .inl ⟨y, .inr ⟨h3, by omega⟩, h6⟩⟩
  · rcases partner (H.state₂ le_rfl).2.2 h3 h4 with ⟨s, L, h6, -⟩ | h6
    · refine (H.v₂ hR n₂ le_rfl L s s' h6).toFar H.disj (H.endFar s ?_)
      obtain ⟨k, k', -, -, e1, -⟩ := h6
      exact sd_mem e1
    · exact .inl (H.mid₂ hR n₂ le_rfl i h3 s' h4 h6.1 h6.2)

/-- The class of an edge of the second map. -/
def EdgeOK (near far : Set (FlagSphere M.1.val)) (rel : Flag n → Flag n' → Prop) (G O : Flag n' → Prop) (s' : TutteSide M') : Prop :=
  (∃ s, TR rel s s' ∧ TR rel (tutteFlip M s) (tutteFlip M' s')) ∨ (Cls near rel G s' ∧ Cls near rel G (tutteFlip M' s')) ∨
    (Cls far rel O s' ∧ Cls far rel O (tutteFlip M' s'))

omit H hR in
theorem edge_of {rel : Flag n → Flag n' → Prop} {G O : Flag n' → Prop} (hd : Disjoint near far) {s s'}
    (h1 : V near far rel G O s s') (h2 : V near far rel G O (tutteFlip M s) (tutteFlip M' s')) : EdgeOK near far rel G O s' := by
  have e := trace_flip (M := M) s
  by_cases hn : tutteSideTrace M s ⊆ near
  · exact .inr (.inl ⟨h1.toNear hd hn, h2.toNear hd (e ▸ hn)⟩)
  by_cases hf : tutteSideTrace M s ⊆ far
  · exact .inr (.inr ⟨h1.toFar hd hf, h2.toFar hd (e ▸ hf)⟩)
  · rcases h1 with h1 | h1 | h1
    · rcases h2 with h2 | h2 | h2
      · exact .inl ⟨s, h1, h2⟩
      · exact (hn (e ▸ h2.1)).elim
      · exact (hf (e ▸ h2.1)).elim
    · exact (hn h1.1).elim
    · exact (hf h1.1).elim

/-- Both sides of an edge which is used by a retained step. -/
theorem v_used {x x' : ℕ} (hx : Ret a a' n₁ c n₂ x x') {q q'} (h1 : R x (.inr q) (.inr q')) :
    V near far (Rel S S' h' a a' n₁ c n₂ Win δ h R) (GapF S' a' n₁ c) (OutF W' S' h' a' n₁ c n₂ Win δ) (.inr q) (.inr q') := by
  rcases (hR x x' hx).rim h1 with ⟨t, t', h2, h3, h4⟩ | h2
  · exact .inl ⟨t, t', .inl ⟨x, x', hx, h4⟩, h2, h3⟩
  · rcases hx with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · obtain ⟨L, h2⟩ := (lp_iff (H.state₁ hi.le).2.2).1 h2
      exact H.v₁ hR i hi.le L _ _ h2
    · obtain ⟨L, h2⟩ := (lp_iff (H.state₂ hi.le).2.2).1 h2
      exact H.v₂ hR i hi.le L _ _ h2

/-- One side of an edge which is used in the gap or outside. -/
theorem one_side {x : ℕ} (hx : x < W') {q'} (h1 : .inr q' ∈ range (S' x).dart) (h2 : .inr q' ∉ range (S' (x+1)).dart) :
    ((a' + n₁ ≤ x ∧ x < a' + n₁ + c) → Cls near (Rel S S' h' a a' n₁ c n₂ Win δ h R) (GapF S' a' n₁ c) (.inr q')) ∧
    ((x < a' ∨ a' + n₁ + c + n₂ ≤ x) → Cls far (Rel S S' h' a a' n₁ c n₂ Win δ h R) (OutF W' S' h' a' n₁ c n₂ Win δ) (.inr q')) := by
  have per := w'.per (x+1) hx
  rcases behind (w'.geo x hx.le) (w'.geo (x+1) hx) h1 h2 with ⟨t, h3, h4⟩ | ⟨i, hi, h3⟩
  · refine ⟨fun hg => .inl ⟨t, h3, x, hg.1, hg.2, h4⟩, fun hg => .inl ⟨t, h3, .inl ⟨x, ?_, h4⟩⟩⟩
    omega
  · refine ⟨fun hg => ?_, fun hg => ?_⟩
    · rcases H.gapState hR hg.1 hg.2.le hi h3 with h4 | h4
      · exact h4
      · have b1 := H.low' x hg.1 hg.2.le
        have b2 := H.low' (x+1) (by omega) hg.2
        exact (h2 (w'.stays hx h3 (by omega) (by omega))).elim
    · rcases hg with hg | hg
      · rcases H.far₀' hg.le hi h3 with h4 | ⟨L, hL, h4⟩
        · exact .inl h4
        · have b := (H.win L hL).2.1
          have b1 := b x hg.le
          have b2 := b (x+1) hg
          exact (h2 (w'.stays hx h3 (by omega) (by omega))).elim
      · exact H.endState hR hg hx.le hi h3

/-- **Every edge of the second map.** -/
theorem edge (q' : TutteTriangle M') (hq : .inr q' ∈ range (S' 0).dart) :
    EdgeOK near far (Rel S S' h' a a' n₁ c n₂ Win δ h R) (GapF S' a' n₁ c) (OutF W' S' h' a' n₁ c n₂ Win δ) (.inr q') := by
  have l1 := H.len'
  have fl : ∀ x ≤ W', ∀ {s}, s ∈ range (S' x).dart → tutteFlip M' s ∈ range (S' x).dart := fun x hx _ h => mem_flip (w'.geo x hx) h
  obtain ⟨p', hp⟩ : ∃ p', tutteFlip M' (.inr q') = .inr p' := ⟨_, rfl⟩
  rcases Walk.ownerB (S := S') (Nat.zero_le W') le_rfl hq with ⟨x, -, hx, h1, h2⟩ | h1
  · have h1' := fl x hx.le h1
    have h2' : tutteFlip M' (.inr q') ∉ range (S' (x+1)).dart := fun h => h2 (by have := fl (x+1) hx h; rwa [P70.tutteFlip_involutive] at this)
    rw [hp] at h1' h2'
    have o1 := H.one_side hR hx h1 h2
    have o2 := H.one_side hR hx h1' h2'
    rw [← hp] at o2
    by_cases hr : ∃ y, Ret a a' n₁ c n₂ y x
    · obtain ⟨y, hy⟩ := hr
      obtain ⟨s, hs⟩ := (hR y x hy).total' h1 h2
      rcases (hR y x hy).kind hs with ⟨t, u', -, e⟩ | ⟨q, _, rfl, -⟩
      · cases e
      · have hs' := (hR y x hy).flip hs
        exact edge_of H.disj (H.v_used hR hy hs) (H.v_used hR hy hs')
    · by_cases hg : a' + n₁ ≤ x ∧ x < a' + n₁ + c
      · exact .inr (.inl ⟨o1.1 hg, o2.1 hg⟩)
      · have : x < a' ∨ a' + n₁ + c + n₂ ≤ x := by
          by_contra h3
          rcases lt_or_ge x (a'+n₁) with h4 | h4
          · exact hr ⟨a + (x - a'), .inl ⟨x - a', by omega, rfl, by omega⟩⟩
          · exact hr ⟨a + n₁ + c + (x - (a'+n₁+c)), .inr ⟨x - (a'+n₁+c), by omega, rfl, by omega⟩⟩
        exact .inr (.inr ⟨o1.2 this, o2.2 this⟩)
  · have key : ∀ {q}, .inr q ∈ range (S' W').dart → Cls far (Rel S S' h' a a' n₁ c n₂ Win δ h R) (OutF W' S' h' a' n₁ c n₂ Win δ) (.inr q) := by
      intro q h1
      rcases behind_last (w'.geo W' le_rfl) h1 with ⟨t, h3, h4⟩ | ⟨i, hi, h3⟩
      · exact .inl ⟨t, h3, .inr (.inl h4)⟩
      · exact H.endState hR l1 le_rfl hi h3
    have h1' := fl W' le_rfl h1
    rw [hp] at h1'
    exact .inr (.inr ⟨key h1, hp ▸ key h1'⟩)

end Two

end CriticalFK.P1492
