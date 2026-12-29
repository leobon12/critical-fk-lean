import CriticalFK.P1958
import CriticalFK.P1959

/-! P2121: where a sweep, a terminal or a designated jump begins, a sweep or a jump of the same caller ends, the same request in
all charts of the code. Only one chart of the code has to be good (`Fine`); of the others only `Realized` is used. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2121
open I01 P1923

variable {c : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks}

/-- One good chart of the code: nothing forgotten, nothing left open. The sides of the rings are not mentioned. -/
structure Fine (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop where
  real : c.Realized x P m
  apart : Apart c P m x
  linked : P1300.Linked (P1752.reqs c)
  gap : P1300.NoGap (finiteMosaicPieces x P c.key.requests m)
  closed : P1300.Closed c x (finiteMosaicPieces x P c.key.requests m)
  tight : P1300.Tight (finiteMosaicPieces x P c.key.requests m)

/-- Requests of the chain. -/
def InU (r : MosaicRequest) : Prop := r.isSweep = true ∨ r.isJump = true ∨ ∃ a t, r = .terminal a t

/-- The end of request s is the beginning of request r, in every chart of the code. -/
def Before (c : FiniteChartCode) (j : ℕ) (s : MosaicRequest) (i : ℕ) (r : MosaicRequest) : Prop :=
  ∀ (x' : PalmSample) (P' : ℝ) (m' : MosaicMarks), c.Realized x' P' m' →
    (P1752.pieceOf c x' P' m' j s).last = (P1752.pieceOf c x' P' m' i r).first

/-- A sweep or terminal, by its first time. -/
theorem prev_start (H : Fine c P m x) {i : ℕ} {r : MosaicRequest} (hi : (P1752.reqs c)[i]? = some r) {t : MosaicTime}
    (ht : P1752.timeAt r false = some t) (hr : r.isSweep = true ∨ ∃ a t, r = .terminal a t) :
    (∀ x' P' m', c.Realized x' P' m' → (P1752.pieceOf c x' P' m' i r).first = 0) ∨
    ∃ j s, (P1752.reqs c)[j]? = some s ∧ (s.isSweep = true ∨ s.isJump = true) ∧ s.address = r.address ∧ Before c j s i r := by
  have hv : ∀ x' P' m', c.Realized x' P' m' → ValidTime x' P' (P1752.reqs c) m' r.address t ∧
      (P1752.pieceOf c x' P' m' i r).first = requestStep x' P' (P1752.reqs c) m' r.address t := by
    intro x' P' m' h
    have hv := (P1752.piece_valid h hi).1.2.2.2
    rw [P562.readMosaicPiece_request] at hv
    cases r with
    | sweep a t' u => obtain rfl := Option.some.inj ht; exact ⟨hv.1, rfl⟩
    | terminal a t' => obtain rfl := Option.some.inj ht; exact ⟨hv.1, rfl⟩
    | _ => simp [MosaicRequest.isSweep] at hr
  have hv0 := hv _ _ _ H.real
  cases t with
  | start => exact .inl fun x' P' m' h => (hv x' P' m' h).2
  | stop => exact absurd rfl hv0.1.2.1
  | mark lo hi' k =>
    right
    obtain ⟨s, hs, he⟩ := H.linked _ (List.mem_of_getElem? hi) lo hi' k (P1752.begins_time ht)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hs
    have h2 := P1752.ends_time he
    obtain ⟨-, -, hax⟩ := H.real.1.1.2.2 i j _ s hi hj _ _ _ _ k (P1752.timeAt_mem ht) (P1752.timeAt_mem h2)
    have hsp := fun x' P' m' (h : c.Realized x' P' m') => (P1752.spot_same h hi hj ht h2).2.2
    cases s with
    | sweep a' t' u' =>
      cases r with
      | sweep a t u =>
        simp only [markAxis, Prod.mk.injEq, true_and, and_true] at hax
        subst hax
        exact ⟨j, _, hj, .inl rfl, rfl, fun x' P' m' h => (congrArg Prod.fst (hsp x' P' m' h)).symm⟩
      | terminal a t =>
        simp only [markAxis, Prod.mk.injEq, true_and, and_true] at hax
        subst hax
        exact ⟨j, _, hj, .inl rfl, rfl, fun x' P' m' h => (congrArg Prod.fst (hsp x' P' m' h)).symm⟩
      | _ => simp [MosaicRequest.isSweep] at hr
    | _ =>
      cases r <;> first
        | (simp [MosaicRequest.isSweep] at hr; done) | (simp [markAxis] at hax; done) | (simp [P1300.endsAt] at he; done)
  | afterJump j =>
    right
    obtain ⟨s, hj, h1, h2, -, h3⟩ := P1959.named H.real (hv0.1.2.2 j (.inr rfl))
    refine ⟨j, s, hj, .inr h1, h2, fun x' P' m' h => ?_⟩
    obtain ⟨s', hj', -, -, -, h3'⟩ := P1959.named h ((hv x' P' m' h).1.2.2 j (.inr rfl))
    obtain rfl := Option.some.inj (hj.symm.trans hj')
    exact h3'.symm.trans (hv x' P' m' h).2.symm
  | beforeJump j =>
    exfalso
    obtain ⟨s, hj, h1, h2, h3, -⟩ := P1959.named H.real (hv0.1.2.2 j (.inl rfl))
    have h3 : (P1752.pieceOf c x P m i r).first = (P1752.pieceOf c x P m j s).first := hv0.2.trans h3
    have h5 := (P1959.cnt_last H.real hj (.inr h1) 0 true).1
    have hij : i ≠ j := by
      rintro rfl; obtain rfl := Option.some.inj (hi.symm.trans hj)
      rcases hr with hr | ⟨a, t, rfl⟩
      · cases r <;> first | (cases hr; done) | (cases h1; done)
      · cases h1
    have h6 := (P865.adm_of H.real.1).separate i _ j s hi hj hij
    unfold MosaicPiece.Separate at h6
    rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at h6
    rcases hr with hr | ⟨a, t, rfl⟩
    · have h4 := (P1959.cnt_last H.real hi (.inl hr) 0 true).1
      cases r <;> first | (cases hr; done) | skip
      cases s <;> first | (cases h1; done) | skip
      all_goals
        rcases h6 h2.symm with h7 | h7 | h7
        · exact absurd (h4.trans_le (h7.trans h3.ge)) (lt_irrefl _)
        · exact absurd (h5.trans_le (h7.trans h3.le)) (lt_irrefl _)
        · exact absurd h7.1 (by simp [MosaicRequest.isJump])
    · cases s <;> first | (cases h1; done) | skip
      all_goals exact absurd (h5.trans_le ((h6 h2).trans h3.le)) (lt_irrefl _)

/-- **Where a piece of the chain begins, a sweep or a jump ends, the same in all charts.** -/
theorem prev (H : Fine c P m x) {i : ℕ} {r : MosaicRequest} (hi : (P1752.reqs c)[i]? = some r) (hr : InU r) :
    (∀ x' P' m', c.Realized x' P' m' → (P1752.pieceOf c x' P' m' i r).first = 0) ∨
    ∃ j s, (P1752.reqs c)[j]? = some s ∧ (s.isSweep = true ∨ s.isJump = true) ∧ s.address = r.address ∧ Before c j s i r := by
  rcases hr with hr | hr | hr
  · cases r with
    | sweep a t u => exact prev_start H hi rfl (.inl rfl)
    | _ => cases hr
  · right
    obtain ⟨q, hq, ⟨t, i', he⟩, hl⟩ := H.tight _ (P1752.piece_valid H.real hi).2 (by rw [P562.readMosaicPiece_request]; exact hr)
    obtain ⟨j, hj, hq'⟩ := P1302.piece_read hq
    rw [he, P562.readMosaicPiece_request] at hj hq'
    have hv := (P1752.piece_valid H.real hj).1.2.2.2
    rw [P562.readMosaicPiece_request] at hv
    obtain ⟨s, hs, h1, h2, h3, -⟩ := P1959.named H.real (hv.2.1.2.2 i' (.inl rfl))
    rw [hq'] at hl
    refine ⟨j, _, hj, .inl rfl, rfl, fun x' P' m' h => ?_⟩
    have hv' := (P1752.piece_valid h hj).1.2.2.2
    rw [P562.readMosaicPiece_request] at hv'
    obtain ⟨s', hs', -, -, h3', -⟩ := P1959.named h (hv'.2.1.2.2 i' (.inl rfl))
    obtain rfl := Option.some.inj (hs.symm.trans hs')
    exact h3'.trans (P1959.carry H.real H.apart h H.linked hs hi h1 hr h2 (h3.symm.trans hl))
  · obtain ⟨a, t, rfl⟩ := hr
    exact prev_start H hi rfl (.inr ⟨a, t, rfl⟩)

/-- Every chart of the code is without gaps. -/
theorem covered (H : Fine c P m x) (hx : c.Realized x' P' m') {l : ℕ} : ∀ (n i : ℕ) (r : MosaicRequest),
    (P1752.reqs c)[i]? = some r → InU r → (P1752.pieceOf c x' P' m' i r).first = n → l < n →
      ∃ j s, (P1752.reqs c)[j]? = some s ∧ s.address = r.address ∧ (s.isSweep = true ∨ s.isJump = true) ∧
        (P1752.pieceOf c x' P' m' j s).first ≤ l ∧ l < (P1752.pieceOf c x' P' m' j s).last := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i r hi hr hn hl
    rcases prev H hi hr with h | ⟨j, s, hj, hs, ha, hb⟩
    · have := h _ _ _ hx; omega
    · have h1 := hb _ _ _ hx
      by_cases h : (P1752.pieceOf c x' P' m' j s).first ≤ l
      · exact ⟨j, s, hj, ha, hs, h, by omega⟩
      · have h2 := (P1959.cnt_last hx hj hs 0 true).1
        obtain ⟨j', s', h3, h4, h5⟩ := ih _ (by omega) j s hj (hs.imp id .inl) rfl (not_le.1 h)
        exact ⟨j', s', h3, h4.trans ha, h5⟩

end CriticalFK.P2121
