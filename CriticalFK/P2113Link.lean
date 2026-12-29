import CriticalFK.P2113Stage

/-! P2113: what is used of two linked runs (`Link`, the same for both directions), and `Match`, `RimUp`, `RingsMatch` from it. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2113
open I01 S08 P965 P1645 P1995 P2069

/-- n and n' are one named caller. -/
def Name (h h' : ℕ) (n n' : S12.Address) : Prop := (n = [] ∧ n' = []) ∨ ∃ (i k : ℕ) (r r' : MosaicRequest), (mosaicRequests h)[i]? = some r ∧ (mosaicRequests h')[i]? = some r' ∧ k ≤ r.address.length ∧ k ≤ r'.address.length ∧
  n = r.address.take k ∧ n' = r'.address.take k

theorem Name.symm {h h' n n'} (H : Name h h' n n') : Name h' h n' n := by
  rcases H with ⟨a, b⟩ | ⟨i, k, r, r', a, b, c, d, e, f⟩
  exacts [.inl ⟨b, a⟩, .inr ⟨i, k, r', r, b, a, d, c, f, e⟩]

/-- One caller which is explored: some request at n is not a terminal at the start. -/
def Opened (h h' : ℕ) (n n' : S12.Address) : Prop := ∃ (i : ℕ) (r r' : MosaicRequest), (mosaicRequests h)[i]? = some r ∧ (mosaicRequests h')[i]? = some r' ∧ r.address = n ∧ r'.address = n' ∧ P866.explores r = true ∧ P866.explores r' = true

/-- **The link of two runs**: names, order of the cuts and slices, freshness, sides and children of the jumps, and the coincidences of the side minima. -/
structure Link (A B : Run) : Prop where
  form : SameForm (mosaicRequests A.h) (mosaicRequests B.h)
  adm : ∀ᶠ j in atTop, Adms (A.stage j)
  adm' : ∀ᶠ j in atTop, Adms (B.stage j)
  caller : ∀ {n n'}, Name A.h B.h n n' → (∀ᶠ j in atTop, ∃ c, mosaicCaller (A.X j) n = some c) ∧ ∀ᶠ j in atTop, ∃ c, mosaicCaller (B.X j) n' = some c
  order : ∀ {n n' t t' u u'}, TwinCut A.h B.h n n' t t' → TwinCut A.h B.h n n' u u' → ∀ᶠ j in atTop, (Stp (A.stage j) n t ≤ Stp (A.stage j) n u ↔ Stp (B.stage j) n' t' ≤ Stp (B.stage j) n' u')
  fresh : ∀ {n n'}, Name A.h B.h n n' → ∀ᶠ j in atTop, P866.freshAt (A.X j) n = P866.freshAt (B.X j) n'
  side : ∀ {i r r'}, (mosaicRequests A.h)[i]? = some r → (mosaicRequests B.h)[i]? = some r' → r.isJump = true → r'.isJump = true → ∀ᶠ j in atTop, (evt (A.stage j) i).map (·.step.side) = (evt (B.stage j) i).map (·.step.side)
  slices : ∀ {i i' r r' s s'} (e e'), (mosaicRequests A.h)[i]? = some r → (mosaicRequests A.h)[i']? = some r' → (mosaicRequests B.h)[i]? = some s → (mosaicRequests B.h)[i']? = some s' → P1681.Cuts r → P1681.Cuts r' →
    P866.moves r = P866.moves r' → r.address = r'.address → ∀ᶠ j in atTop, (A.stage j).first i = (A.stage j).first i' →
      (B.stage j).first i = (B.stage j).first i' ∧ ((A.stage j).slice i e ≤ (A.stage j).slice i' e' ↔ (B.stage j).slice i e ≤ (B.stage j).slice i' e')
  lows : ∀ {n n' t t' u u' v v' w w'} (s), Name A.h B.h n n' → Opened A.h B.h n n' → TwinCut A.h B.h n n' t t' → TwinCut A.h B.h n n' u u' → TwinCut A.h B.h n n' v v' → TwinCut A.h B.h n n' w w' →
    ∀ᶠ j in atTop, Stp (A.stage j) n t ≤ Stp (A.stage j) n u → Stp (A.stage j) n v ≤ Stp (A.stage j) n w → (A.low n t u s j = A.low n v w s j ↔ B.low n' t' u' s j = B.low n' v' w' s j)

/-! ## Requests of one form -/

theorem SameTime.symm {t t'} (H : SameTime t t') : SameTime t' t := by cases t <;> cases t' <;> simp_all [SameTime]
theorem SameRequest.symm {r r'} (H : SameRequest r r') : SameRequest r' r := by
  cases r <;> cases r' <;> first | exact H.elim | trivial | skip
  all_goals first | exact ⟨SameTime.symm H.1, SameTime.symm H.2⟩ | exact SameTime.symm H

theorem form_symm {q q' : MosaicRequests} (H : SameForm q q') : SameForm q' q where
  length := H.length.symm
  form i r r' h h' := by obtain ⟨a, b, c⟩ := H.form i r' r h' h; exact ⟨SameRequest.symm a, b.symm, c.symm⟩
  names i j r s r' s' h1 h2 h3 h4 n hn l hl := (H.names i j r' s' r s h3 h4 h1 h2 n (hn.trans_eq (H.form i _ _ h3 h1).2.2) l (hl.trans_eq (H.form j _ _ h4 h2).2.2)).symm

section forms
variable {r r' : MosaicRequest} (H : SameRequest r r')
include H
theorem same_moves : P866.moves r' = P866.moves r := by cases r <;> cases r' <;> first | rfl | exact H.elim
theorem same_explores : P866.explores r' = P866.explores r := by
  cases r <;> cases r' <;> first | rfl | exact H.elim | skip
  rename_i a t a' t'
  cases t <;> cases t' <;> first | rfl | exact H.elim
theorem same_chunk : r'.isChunk = r.isChunk := by cases r <;> cases r' <;> first | rfl | exact H.elim
theorem same_cuts : P1681.Cuts r → P1681.Cuts r' := by
  rintro (⟨a, b, rfl⟩ | ⟨n, ε, a, b, rfl⟩) <;> cases r' <;> first | exact H.elim | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨_, _, _, _, rfl⟩
end forms

theorem cuts_chunk {r} (H : P1681.Cuts r) : r.isChunk = true ∧ ∀ n ε, r ≠ .face n ε := by
  rcases H with ⟨a, b, rfl⟩ | ⟨n, ε, a, b, rfl⟩ <;> exact ⟨rfl, fun _ _ h => by cases h⟩

variable {A B : Run}

theorem partner (L : Link A B) {i : ℕ} {r : MosaicRequest} (h : (mosaicRequests A.h)[i]? = some r) : ∃ r', (mosaicRequests B.h)[i]? = some r' ∧ SameRequest r r' ∧ r'.address.length = r.address.length := by
  have hl : i < (mosaicRequests B.h).length := by rw [L.form.length]; exact (List.getElem?_eq_some_iff.1 h).1
  exact ⟨_, List.getElem?_eq_getElem hl, (L.form.form _ _ _ h (List.getElem?_eq_getElem hl)).1, (L.form.form _ _ _ h (List.getElem?_eq_getElem hl)).2.2⟩

theorem Link.symm (L : Link A B) : Link B A where
  form := form_symm L.form
  adm := L.adm'
  adm' := L.adm
  caller h := (L.caller h.symm).symm
  order a b := (L.order a.symm b.symm).mono fun _ h => h.symm
  fresh h := (L.fresh h.symm).mono fun _ h => h.symm
  side a b c d := (L.side b a d c).mono fun _ h => h.symm
  slices := by
    intro i i' r r' s s' e e' a b a' b' c d m k
    have h1 := (L.form.form _ _ _ a' a).1
    have h2 := (L.form.form _ _ _ b' b).1
    have cs := same_cuts (SameRequest.symm h1) c
    have ds := same_cuts (SameRequest.symm h2) d
    have ms : P866.moves s = P866.moves s' := by rw [← same_moves h1, ← same_moves h2, m]
    have ka : s.address = s'.address := by
      have h3 := (L.form.names i i' s s' r r' a' b' a b _ le_rfl _ le_rfl).1
      rw [← (L.form.form _ _ _ a' a).2.2, ← (L.form.form _ _ _ b' b).2.2, List.take_length, List.take_length] at h3
      have := h3 k
      rwa [(L.form.form _ _ _ a' a).2.2, (L.form.form _ _ _ b' b).2.2, List.take_length, List.take_length] at this
    have key : ∀ e e', ∀ᶠ j in atTop, (A.stage j).first i = (A.stage j).first i' → (B.stage j).first i = (B.stage j).first i' ∧ ((A.stage j).slice i e ≤ (A.stage j).slice i' e' ↔ (B.stage j).slice i e ≤ (B.stage j).slice i' e') := fun e e' =>
      L.slices e e' a' b' a b cs ds ms ka
    -- the first steps
    have back : ∀ᶠ j in atTop, (B.stage j).first i = (B.stage j).first i' → (A.stage j).first i = (A.stage j).first i' := by
      by_cases hm : P866.moves s = true
      · have hm' : P866.moves s' = true := ms ▸ hm
        have o1 := L.order (.first a' a rfl rfl hm (same_moves h1 ▸ hm)) (.first b' b ka.symm k.symm hm' (same_moves h2 ▸ hm'))
        have o2 := L.order (.first b' b ka.symm k.symm hm' (same_moves h2 ▸ hm')) (.first a' a rfl rfl hm (same_moves h1 ▸ hm))
        filter_upwards [o1, o2, L.adm, L.adm'] with j q1 q2 q3 q4 q5
        rw [(first_eq (S := B.stage j) q4 a).1, (first_eq (S := B.stage j) q4 b).1, ← k] at q5
        rw [(first_eq (S := A.stage j) q3 a').1, (first_eq (S := A.stage j) q3 b').1, ← ka]
        exact le_antisymm (q1.2 q5.le) (q2.2 q5.ge)
      · have cen : ∀ {i r}, (mosaicRequests A.h)[i]? = some r → P1681.Cuts r → ¬ P866.moves r = true → ∀ j, (A.stage j).first i = 0 := by
          intro i r h1 h2 h3 j
          rcases h2 with ⟨t, u, rfl⟩ | ⟨n, ε, t, u, rfl⟩
          · exact P2111.central_first (S := A.stage j) h1
          · exact absurd rfl h3
        exact .of_forall fun j _ => (cen a' cs hm j).trans (cen b' ds (ms ▸ hm) j).symm
    filter_upwards [key e e', back] with j q1 q2 q3
    exact ⟨q2 q3, (q1 (q2 q3)).2.symm⟩
  lows := by
    rintro n n' t t' u u' v v' w w' s hn ⟨i, r, r', o⟩ a b c d
    filter_upwards [L.lows s hn.symm ⟨i, r', r, o.2.1, o.1, o.2.2.2.1, o.2.2.1, o.2.2.2.2.2, o.2.2.2.2.1⟩ a.symm b.symm c.symm d.symm, L.order a.symm b.symm, L.order c.symm d.symm] with j h1 h2 h3 h4 h5
    exact (h1 (h2.2 h4) (h3.2 h5)).symm

end CriticalFK.P2113
