import CriticalFK.P1492Edge

/-! P1927: two walks with two common blocks and a gap between them, as `P1492.Two`, but the classes of the flags outside of
the blocks are given: what is behind the slots at the first time is a hypothesis (`start`). So the same statement serves the
main exploration and the helper. The proofs follow P1492. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P1487 P1492

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}
  {W W' : ℕ} {S C : ℕ → EmbeddedDisk M} {g : ℕ → F14.Step} {h f : ℕ → ℤ}
  {S' C' : ℕ → EmbeddedDisk M'} {g' : ℕ → F14.Step} {h' f' : ℕ → ℤ}

structure Duo (w : Walk M W S C g h f) (w' : Walk M' W' S' C' g' h' f') (a a' n₁ c n₂ : ℕ) (l l' r r' β ζ : ℤ)
    (near far : Set (FlagSphere M.1.val)) (rel : Flag n → Flag n' → Prop) (gap out : Flag n' → Prop)
    (R : ℕ → TutteSide M → TutteSide M' → Prop) : Prop where
  len : a + n₁ + c + n₂ ≤ W
  len' : a' + n₁ + c + n₂ ≤ W'
  sep : r ≤ l
  sep' : r' ≤ l'
  lab₁ : ∀ i ≤ n₁, h' (a'+i) - l' = h (a+i) - l ∧ f' (a'+i) - r' = f (a+i) - r ∧ l ≤ h (a+i) ∧ f (a+i) ≤ r
  lab₂ : ∀ i ≤ n₂, h' (a'+n₁+c+i) - l' = h (a+n₁+c+i) - l ∧ f' (a'+n₁+c+i) - r' = f (a+n₁+c+i) - r ∧
    l ≤ h (a+n₁+c+i) ∧ f (a+n₁+c+i) ≤ r
  band : l ≤ β ∧ ζ ≤ r
  low : ∀ x, a + n₁ ≤ x → x ≤ a + n₁ + c → β ≤ h x ∧ f x ≤ ζ
  low' : ∀ x, a' + n₁ ≤ x → x ≤ a' + n₁ + c → β + (l' - l) ≤ h' x ∧ f' x ≤ ζ + (r' - r)
  disj : Disjoint near far
  nearSlot₁ : ∀ i < (S (a+n₁)).filling.1, (β ≤ h (a+n₁) - i ∨ h (a+n₁) - i < ζ) → (S (a+n₁)).slotTrace i ⊆ near
  nearSlot₂ : ∀ i < (S (a+n₁+c)).filling.1, (β ≤ h (a+n₁+c) - i ∨ h (a+n₁+c) - i < ζ) → (S (a+n₁+c)).slotTrace i ⊆ near
  pars : Pars S h f S' a a' n₁ c n₂ l r R
  rels : ∀ x x', Ret a a' n₁ c n₂ x x' → ∀ t t', R x (.inl t) (.inl t') → rel t t'
  gapOwn : ∀ x, a' + n₁ ≤ x → x < a' + n₁ + c → ∀ t, Own (S' x) (S' (x+1)) t → gap t
  start : ∀ L s s', LP S h S' h' l l' r r' a a' L s s' → V near far rel gap out s s'
  startMid : ∀ j < (S' a').filling.1, ∀ s', sd (S' a') j = some s' → r' ≤ h' a' - j → h' a' - j < l' → Cls far rel out s'

namespace Duo
variable {w : Walk M W S C g h f} {w' : Walk M' W' S' C' g' h' f'} {a a' n₁ c n₂ : ℕ} {l l' r r' β ζ : ℤ}
  {near far : Set (FlagSphere M.1.val)} {rel : Flag n → Flag n' → Prop} {gap out : Flag n' → Prop}
  {R : ℕ → TutteSide M → TutteSide M' → Prop} (H : Duo w w' a a' n₁ c n₂ l l' r r' β ζ near far rel gap out R)
include H

theorem state₁ {i : ℕ} (hi : i ≤ n₁) : ((S (a+i)).filling.1 : ℤ) = h (a+i) - f (a+i) + 1 ∧
    ((S' (a'+i)).filling.1 : ℤ) = h' (a'+i) - f' (a'+i) + 1 ∧ (h' (a'+i) - l' = h (a+i) - l ∧ f' (a'+i) - r' = f (a+i) - r ∧ l ≤ h (a+i) ∧ f (a+i) ≤ r) ∧ r ≤ l ∧ r' ≤ l' :=
  have l1 := H.len; have l2 := H.len'
  ⟨w.per _ (by omega), w'.per _ (by omega), H.lab₁ i hi, H.sep, H.sep'⟩

theorem state₂ {i : ℕ} (hi : i ≤ n₂) : ((S (a+n₁+c+i)).filling.1 : ℤ) = h (a+n₁+c+i) - f (a+n₁+c+i) + 1 ∧
    ((S' (a'+n₁+c+i)).filling.1 : ℤ) = h' (a'+n₁+c+i) - f' (a'+n₁+c+i) + 1 ∧
    (h' (a'+n₁+c+i) - l' = h (a+n₁+c+i) - l ∧ f' (a'+n₁+c+i) - r' = f (a+n₁+c+i) - r ∧ l ≤ h (a+n₁+c+i) ∧ f (a+n₁+c+i) ≤ r) ∧ r ≤ l ∧ r' ≤ l' :=
  have l1 := H.len; have l2 := H.len'
  ⟨w.per _ (by omega), w'.per _ (by omega), H.lab₂ i hi, H.sep, H.sep'⟩

theorem ret_lt {x x' : ℕ} (hx : Ret a a' n₁ c n₂ x x') : x < W ∧ x' < W' := by
  have := H.len; have := H.len'
  rcases hx with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ <;> omega

theorem v_succ {x x' : ℕ} (hx : Ret a a' n₁ c n₂ x x')
    (st : ((S x).filling.1 : ℤ) = h x - f x + 1 ∧ ((S' x').filling.1 : ℤ) = h' x' - f' x' + 1 ∧
      (h' x' - l' = h x - l ∧ f' x' - r' = f x - r ∧ l ≤ h x ∧ f x ≤ r) ∧ r ≤ l ∧ r' ≤ l')
    (st1 : ((S (x+1)).filling.1 : ℤ) = h (x+1) - f (x+1) + 1 ∧ ((S' (x'+1)).filling.1 : ℤ) = h' (x'+1) - f' (x'+1) + 1 ∧
      (h' (x'+1) - l' = h (x+1) - l ∧ f' (x'+1) - r' = f (x+1) - r ∧ l ≤ h (x+1) ∧ f (x+1) ≤ r) ∧ r ≤ l ∧ r' ≤ l')
    (ih : ∀ L s s', LP S h S' h' l l' r r' x x' L s s' → V near far rel gap out s s')
    {L s s'} (hl : LP S h S' h' l l' r r' (x+1) (x'+1) L s s') : V near far rel gap out s s' := by
  rcases (H.pars x x' hx).inn ((Two.lp_iff st1).2 ⟨L, hl⟩) with h1 | ⟨t, t', h1, h2, h3⟩
  · obtain ⟨L, h1⟩ := (Two.lp_iff st).1 h1
    exact ih L s s' h1
  · exact .inl ⟨t, t', H.rels x x' hx _ _ h3, h1, h2⟩

theorem mid_succ {x x' : ℕ} (hx : Ret a a' n₁ c n₂ x x')
    (st1 : ((S (x+1)).filling.1 : ℤ) = h (x+1) - f (x+1) + 1 ∧ ((S' (x'+1)).filling.1 : ℤ) = h' (x'+1) - f' (x'+1) + 1 ∧
      (h' (x'+1) - l' = h (x+1) - l ∧ f' (x'+1) - r' = f (x+1) - r ∧ l ≤ h (x+1) ∧ f (x+1) ≤ r) ∧ r ≤ l ∧ r' ≤ l')
    (ih : ∀ j < (S' x').filling.1, ∀ s', sd (S' x') j = some s' → r' ≤ h' x' - j → h' x' - j < l' → Cls far rel out s')
    {j : ℕ} {s'} (hj : j < (S' (x'+1)).filling.1) (hs : sd (S' (x'+1)) j = some s') (h1 : r' ≤ h' (x'+1) - j) (h2 : h' (x'+1) - j < l') :
    Cls far rel out s' := by
  have hW : x' < W' := (H.ret_lt hx).2
  have e1 := w'.hs x' hW
  have hP := H.pars x x' hx
  rcases slot_from (w'.geo x' hW.le) (w'.step x' hW) hj hs with ⟨⟨t', rfl, h4, h5⟩, -⟩ | ⟨i, h3, h4, h5, h6⟩
  · exfalso
    obtain ⟨u, hu⟩ := hP.total' h4 h5
    rcases hP.kind hu with ⟨t, u', rfl, e⟩ | ⟨q, q', -, e⟩
    · cases e
      rcases hP.base hu with h6 | h6
      · exact (hP.mem h6).2.2.2 (sd_mem hs)
      · obtain ⟨L, i, i', hi, hi', -, h7, h8, h9⟩ := (Two.lp_iff st1).1 h6
        cases sd_inj (w'.geo (x'+1) hW) hj hi' hs h7
        omega
    · cases e
  · refine ih i h4 s' h5 ?_ ?_ <;> omega

theorem v₁ (i : ℕ) : i ≤ n₁ → ∀ L s s', LP S h S' h' l l' r r' (a+i) (a'+i) L s s' → V near far rel gap out s s' := by
  induction i with
  | zero => exact fun _ L s s' h => H.start L s s' h
  | succ i ih => exact fun hi L s s' h => H.v_succ (.inl ⟨i, hi, rfl, rfl⟩) (H.state₁ (i := i) (by omega)) (H.state₁ hi) (ih (by omega)) h

theorem mid₁ (i : ℕ) : i ≤ n₁ → ∀ j < (S' (a'+i)).filling.1, ∀ s', sd (S' (a'+i)) j = some s' → r' ≤ h' (a'+i) - j → h' (a'+i) - j < l' →
    Cls far rel out s' := by
  induction i with
  | zero => exact fun _ => H.startMid
  | succ i ih => exact fun hi j hj s' hs h1 h2 => H.mid_succ (.inl ⟨i, hi, rfl, rfl⟩) (H.state₁ hi) (ih (by omega)) hj hs h1 h2

/-- During the gap: near, or an old slot with a label outside of the bands. -/
theorem gapState {x j : ℕ} {s'} (h1 : a' + n₁ ≤ x) (h2 : x ≤ a' + n₁ + c) (hj : j < (S' x).filling.1) (hs : sd (S' x) j = some s') :
    Cls near rel gap s' ∨ ζ + (r' - r) ≤ h' x - j ∧ h' x - j < β + (l' - l) := by
  have l1 := H.len'
  have b := H.band
  rcases w'.prov h1 (by omega) hj hs with ⟨y, h3, h4, t, h5, h6⟩ | ⟨i, h3, h4, h5⟩
  · exact .inl (.inl ⟨t, h5, H.gapOwn y h3 (by omega) t h6⟩)
  · by_cases hb : β + (l' - l) ≤ h' (a'+n₁) - i ∨ h' (a'+n₁) - i < ζ + (r' - r)
    · left
      rcases Two.partner (H.state₁ le_rfl) h3 h4 with ⟨s, L, h6, h7⟩ | h6
      · refine (H.v₁ n₁ le_rfl L s s' h6).toNear H.disj ?_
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

theorem old' {j : ℕ} {s'} (hs : sd (S' (a'+n₁+c)) j = some s')
    (h1 : ζ + (r' - r) ≤ h' (a'+n₁+c) - j ∧ h' (a'+n₁+c) - j < β + (l' - l)) :
    ∃ i < (S' (a'+n₁)).filling.1, sd (S' (a'+n₁)) i = some s' ∧ h' (a'+n₁) - i = h' (a'+n₁+c) - j := by
  have l1 := H.len'
  have p := w'.persist (u := a'+n₁) (v := a'+n₁+c) (by omega) (by omega) (L := h' (a'+n₁+c) - j) fun x h2 h3 => by
    have := H.low' x h2 h3; omega
  have h7 := H.low' (a'+n₁) le_rfl (by omega)
  have h8 := w'.per (a'+n₁) (by omega)
  rw [show (h' (a'+n₁+c) - (h' (a'+n₁+c) - j)).toNat = j by omega, hs] at p
  exact ⟨_, by omega, p.symm, by omega⟩

theorem old {j : ℕ} {s} (hs : sd (S (a+n₁+c)) j = some s)
    (h1 : ζ ≤ h (a+n₁+c) - j ∧ h (a+n₁+c) - j < β) :
    ∃ i < (S (a+n₁)).filling.1, sd (S (a+n₁)) i = some s ∧ h (a+n₁) - i = h (a+n₁+c) - j := by
  have l1 := H.len
  have p := w.persist (u := a+n₁) (v := a+n₁+c) (by omega) (by omega) (L := h (a+n₁+c) - j) fun x h2 h3 => by
    have := H.low x h2 h3; omega
  have h7 := H.low (a+n₁) le_rfl (by omega)
  have h8 := w.per (a+n₁) (by omega)
  rw [show (h (a+n₁+c) - (h (a+n₁+c) - j)).toNat = j by omega, hs] at p
  exact ⟨_, by omega, p.symm, by omega⟩

theorem v₂ (i : ℕ) : i ≤ n₂ → ∀ L s s', LP S h S' h' l l' r r' (a+n₁+c+i) (a'+n₁+c+i) L s s' → V near far rel gap out s s' := by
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
      · rcases H.gapState (Nat.le_add_right _ _) le_rfl hk' e2 with h1 | h1
        · exact h1
        · omega
    · obtain ⟨i, hi, h1, h2⟩ := H.old e1 (by omega)
      obtain ⟨i', hi', h1', h2'⟩ := H.old' e2 (by omega)
      exact H.v₁ n₁ le_rfl _ s s' ⟨i, i', hi, hi', h1, h1', rfl, by omega⟩
  | succ i ih => exact fun hi L s s' h => H.v_succ (.inr ⟨i, hi, rfl, rfl⟩) (H.state₂ (i := i) (by omega)) (H.state₂ hi) (ih (by omega)) h

theorem mid₂ (i : ℕ) : i ≤ n₂ → ∀ j < (S' (a'+n₁+c+i)).filling.1, ∀ s', sd (S' (a'+n₁+c+i)) j = some s' → r' ≤ h' (a'+n₁+c+i) - j →
    h' (a'+n₁+c+i) - j < l' → Cls far rel out s' := by
  induction i with
  | zero =>
    intro _ j hj s' hs h1 h2
    have b := H.band
    simp only [Nat.add_zero] at hj hs h1 h2
    obtain ⟨i, hi, h3, h4⟩ := H.old' hs (by omega)
    exact H.mid₁ n₁ le_rfl i hi s' h3 (by omega) (by omega)
  | succ i ih => exact fun hi j hj s' hs h1 h2 => H.mid_succ (.inr ⟨i, hi, rfl, rfl⟩) (H.state₂ hi) (ih (by omega)) hj hs h1 h2

/-- Both sides of an edge which is used by a retained step. -/
theorem v_used {x x' : ℕ} (hx : Ret a a' n₁ c n₂ x x') {q q'} (h1 : R x (.inr q) (.inr q')) : V near far rel gap out (.inr q) (.inr q') := by
  rcases (H.pars x x' hx).rim h1 with ⟨t, t', h2, h3, h4⟩ | h2
  · exact .inl ⟨t, t', H.rels x x' hx _ _ h4, h2, h3⟩
  · rcases hx with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · obtain ⟨L, h2⟩ := (Two.lp_iff (H.state₁ hi.le)).1 h2
      exact H.v₁ i hi.le L _ _ h2
    · obtain ⟨L, h2⟩ := (Two.lp_iff (H.state₂ hi.le)).1 h2
      exact H.v₂ i hi.le L _ _ h2

/-- One side of an edge which is used in the gap. -/
theorem gap_side {x : ℕ} (hg : a' + n₁ ≤ x ∧ x < a' + n₁ + c) {q'} (h1 : .inr q' ∈ range (S' x).dart) (h2 : .inr q' ∉ range (S' (x+1)).dart) :
    Cls near rel gap (.inr q') := by
  have hx : x < W' := by have := H.len'; omega
  have per := w'.per (x+1) hx
  rcases behind (w'.geo x hx.le) (w'.geo (x+1) hx) h1 h2 with ⟨t, h3, h4⟩ | ⟨i, hi, h3⟩
  · exact .inl ⟨t, h3, H.gapOwn x hg.1 hg.2 t h4⟩
  · rcases H.gapState hg.1 hg.2.le hi h3 with h4 | h4
    · exact h4
    · have b1 := H.low' x hg.1 hg.2.le
      have b2 := H.low' (x+1) (by omega) hg.2
      exact (h2 (w'.stays hx h3 (by omega) (by omega))).elim

/-- **An edge which is used between the two outer cuts.** -/
theorem edge {x : ℕ} (hx : a' ≤ x) (hx2 : x < a' + n₁ + c + n₂) {q' : TutteTriangle M'} (h1 : .inr q' ∈ range (S' x).dart)
    (h2 : .inr q' ∉ range (S' (x+1)).dart) : Two.EdgeOK near far rel gap out (.inr q') := by
  have hW : x < W' := by have := H.len'; omega
  have fl : ∀ x ≤ W', ∀ {s}, s ∈ range (S' x).dart → tutteFlip M' s ∈ range (S' x).dart := fun x hx _ h => mem_flip (w'.geo x hx) h
  obtain ⟨p', hp⟩ : ∃ p', tutteFlip M' (.inr q') = .inr p' := ⟨_, rfl⟩
  have h1' := fl x hW.le h1
  have h2' : tutteFlip M' (.inr q') ∉ range (S' (x+1)).dart := fun h => h2 (by have := fl (x+1) hW h; rwa [P70.tutteFlip_involutive] at this)
  by_cases hr : ∃ y, Ret a a' n₁ c n₂ y x
  · obtain ⟨y, hy⟩ := hr
    obtain ⟨s, hs⟩ := (H.pars y x hy).total' h1 h2
    rcases (H.pars y x hy).kind hs with ⟨t, u', -, e⟩ | ⟨q, _, rfl, -⟩
    · cases e
    · have hs' := (H.pars y x hy).flip hs
      exact Two.edge_of H.disj (H.v_used hy hs) (H.v_used hy hs')
  · have hg : a' + n₁ ≤ x ∧ x < a' + n₁ + c := by
      by_contra h3
      rcases lt_or_ge x (a'+n₁) with h4 | h4
      · exact hr ⟨a + (x - a'), .inl ⟨x - a', by omega, rfl, by omega⟩⟩
      · exact hr ⟨a + n₁ + c + (x - (a'+n₁+c)), .inr ⟨x - (a'+n₁+c), by omega, rfl, by omega⟩⟩
    rw [hp] at h1' h2'
    exact .inr (.inl ⟨H.gap_side hg h1 h2, hp ▸ H.gap_side hg h1' h2'⟩)

end Duo

end CriticalFK.P1927
