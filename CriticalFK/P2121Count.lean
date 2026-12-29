import CriticalFK.P2121Ring
import CriticalFK.P1960

/-! P2121: a child born at a bridge. If the numbers of large bridges in the requests agree in two charts of the code, then the same request
stands at the birth of the child. Only one good chart of the code is needed, the two charts are arbitrary. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2121
open I01 P1923 P1959
open P873 (child)

variable {c : FiniteChartCode} {x₀ x x' : PalmSample} {P₀ P P' : ℝ} {m₀ m m' : MosaicMarks}

/-- No chart of the code has a gap. -/
theorem noGap_all (H : Fine c P₀ m₀ x₀) (hx : c.Realized x P m) : P1300.NoGap (finiteMosaicPieces x P c.key.requests m) := by
  intro p hp h0
  obtain ⟨i, hi, hq⟩ := P1302.piece_read hp
  generalize p.request = r at hi hq
  subst hq
  have hr : InU r := by
    cases r with
    | sweep => exact .inl rfl
    | terminal a t => exact .inr (.inr ⟨a, t, rfl⟩)
    | fresh => exact absurd h0 (lt_irrefl _)
    | central => exact absurd h0 (lt_irrefl _)
    | _ => exact .inr (.inl rfl)
  rcases prev H hi hr with h | ⟨j, s, hj, hs, ha, hb⟩
  · have := h _ _ _ hx; exact absurd h0 (by change ¬ 0 < (P1752.pieceOf c x P m i r).first; omega)
  · refine ⟨_, P1597.piece_mem (x := x) (P := P) (m := m) hj, ?_, ?_, hb _ _ _ hx⟩ <;>
      simp only [P562.readMosaicPiece_request]
    · exact ha
    · exact hs

/-- The numbers of large steps before the beginning of a request agree. -/
theorem same (H : Fine c P₀ m₀ x₀) (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {κ : ℚ} {up : Bool}
    (hN : ∀ i, sweepBig c P m x i κ up = sweepBig c P' m' x' i κ up) : ∀ (n i : ℕ) (r : MosaicRequest),
      (P1752.reqs c)[i]? = some r → InU r → (P1752.pieceOf c x P m i r).first = n →
      cnt x r.address κ up (P1752.pieceOf c x P m i r).first = cnt x' r.address κ up (P1752.pieceOf c x' P' m' i r).first := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i r hi hr hn
    rcases prev H hi hr with h | ⟨j, s, hj, hs, ha, hb⟩
    · rw [h _ _ _ hx, h _ _ _ hx']; simp [cnt, below]
    · obtain ⟨h3, h4⟩ := cnt_last hx hj hs κ up
      obtain ⟨-, h4'⟩ := cnt_last hx' hj hs κ up
      have h1 := hb _ _ _ hx
      have h5 := ih _ (by omega) j s hj (hs.imp id .inl) rfl
      rw [← h1, ← hb _ _ _ hx', ← ha, h4, h4', h5, hN]

/-- **Equal numbers fix the birth.** -/
theorem birth_same (H : Fine c P₀ m₀ x₀) (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {b : S12.Address} {f : Bool} {κ : ℚ} {ρ : ℕ}
    (hz : childName b = some (f, κ, ρ)) (hN : ∀ i, sweepBig c P m x i κ f = sweepBig c P' m' x' i κ f) {j : ℕ} {r : MosaicRequest}
    (hj : (P1752.reqs c)[j]? = some r) (hr : r.isJump = true) (ha : r.address = b.dropLast)
    (hs : P1302.childStep x b = some (P1752.pieceOf c x P m j r).first) :
    P1302.childStep x' b = some (P1752.pieceOf c x' P' m' j r).first := by
  rw [childStep_eq] at hs ⊢
  rw [hz, Option.bind_some] at hs ⊢
  dsimp only at hs ⊢
  split_ifs at hs ⊢ with hκ
  rw [← ha, get_iff (sorted _ _ _ _ _)] at hs ⊢
  refine ⟨?_, ?_⟩
  · rw [large_iff hx' hj hr, ← hN]; exact (large_iff hx hj hr _ _).1 hs.1
  · exact (same H hx hx' hN _ _ r hj (.inr (.inl hr)) rfl).symm.trans hs.2

/-- In every chart a designated jump stands at the birth. -/
theorem birth_jump (H : Fine c P₀ m₀ x₀) (hx : c.Realized x P m) {b : S12.Address} (hb : b ∈ P1302.callers c) (h1 : b ≠ [])
    (h2 : b ≠ [0]) : ∃ j r, (P1752.reqs c)[j]? = some r ∧ r.isJump = true ∧ r.address = b.dropLast ∧
      P1302.childStep x b = some (P1752.pieceOf c x P m j r).first := by
  obtain ⟨t, ht⟩ := H.closed.1 b hb
  obtain ⟨t', ht'⟩ := H.closed.1 _ (P1596.drop_mem hb h1 h2)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
  obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.mp ht'
  obtain ⟨s, hs⟩ := P1596.child_of h1 h2
  rw [hs] at hi
  obtain ⟨j, r, h3, h4, h5, h6⟩ := P1958.birth hx (noGap_all H hx) hi hi'
  exact ⟨j, r, h3, h4, h5, by rw [← hs] at h6; exact h6⟩

/-- **The mother of a caller which is born at a ring** is one request for all charts. -/
theorem mother_up (H : Fine c P₀ m₀ x₀) {b : S12.Address} (hb : b ∈ P1302.callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) {κ : ℚ} {ρ : ℕ}
    (hz : childName b = some (true, κ, ρ)) : ∃ j r, (P1752.reqs c)[j]? = some r ∧ r.isJump = true ∧ r.address = b.dropLast ∧
      ∀ x P m, c.Realized x P m → P1302.childStep x b = some (P1752.pieceOf c x P m j r).first := by
  obtain ⟨j, r, hj, hr, ha, hs⟩ := birth_jump H H.real hb h1 h2
  obtain ⟨t, ht⟩ := H.closed.1 b hb
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
  obtain ⟨s, hbs⟩ := P1596.child_of h1 h2
  have hring : P865.isRing r = true := by
    obtain ⟨e, -, -, h3, h4⟩ := P1960.jump_get H.real hj hr
    have h5 := hs
    rw [childStep_eq, hz, Option.bind_some] at h5
    dsimp only at h5
    split_ifs at h5
    have h6 := (List.mem_filter.1 (List.mem_of_getElem? h5)).2
    rw [← ha, h3] at h6
    cases r <;> first | (cases hr; done) | rfl | skip
    simp only [isUp, Bool.false_eq_true, ite_false] at h4
    obtain ⟨_, _, h4⟩ := h4
    simp [h4] at h6
  rw [hbs] at hi hs
  obtain ⟨k, q, e1, e2, e3, e4⟩ := ring_child H hi hj hring ha hs
  exact ⟨k, q, e1, e2, e3, fun x P m hx => by rw [hbs]; exact e4 x P m hx⟩

end CriticalFK.P2121
