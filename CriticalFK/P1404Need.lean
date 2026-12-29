import CriticalFK.P1404Keys
import CriticalFK.P1311Birth

/-! P1404: needed steps exist; an ancestor of a needed caller is needed; the pool of a needed caller is the pool of a needed fresh one. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1404
open I01 S03 P873 P872 P865

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

theorem state_len {a : S12.Address} {l : ℕ} {z} (h : mosaicState x a l = some z) : l ≤ (mosaicTrace x a).length := by
  obtain ⟨c, hc⟩ := P1118.caller_of_state h
  rw [P874.requestState_eq hc] at h
  unfold P874.stateAt at h
  split_ifs at h with h0
  · omega
  · obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp h
    have := (List.getElem?_eq_some_iff.mp he).1
    omega

/-- The end of a piece is at most the length of the exploration. -/
theorem last_le (A : Adm x P q m) {i r} (hi : q[i]? = some r) (hr : Plain r) :
    (readMosaicPiece x P q m i r).last ≤ (mosaicTrace x r.address).length := by
  have hv := A.valid i r hi
  obtain ⟨c, hc⟩ := caller_of hv hr.1
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.2.1
  cases r with
  | fresh a => exact absurd rfl (hr.2 a)
  | central u v => exact absurd ⟨u, v, rfl⟩ hr.1
  | terminal a t => exact state_len (z := z) hz
  | sweep a t u => exact state_len (z := z) hz
  | bridge a ε | face a ε | chunk a ε t u =>
    obtain ⟨e, z, he, -, hl, -⟩ := jump_read hc rfl rfl hv
    have := (List.getElem?_eq_some_iff.mp he).1
    rw [hl]
    omega

theorem Needs.some (A : Alive x P q m) {a l i r} (h : Needs x P q m a l i r) : l < (mosaicTrace x a).length := by
  obtain ⟨g1, g2, ⟨rfl, g4⟩ | ⟨s, -, e, he, -⟩⟩ := h
  · exact g4.trans_le (last_le A.toAdm g1 g2)
  · exact (List.getElem?_eq_some_iff.mp he).1

/-- A child of a caller, read from its parent. -/
theorem child_read {n : S12.Address} {s : ℕ} {d} (h : mosaicCaller x (child n s) = some d) :
    ∃ (c : _) (f : Bool) (κ : ℚ) (r l : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)), mosaicCaller x n = some c ∧
      Encodable.decode (α := Bool × ℚ × ℕ) s = some (f, κ, r) ∧ ¬ κ ≤ 0 ∧
      (mosaicJumpIndices x n (palmBlue x) κ f)[r]? = some l ∧ (mosaicTrace x n)[l]? = some e ∧ d = detachedCaller x.2.1 c e := by
  rw [mosaicCaller_child] at h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  have ht : callerTrace x.2.1 c = mosaicTrace x n := by rw [mosaicTrace, hc]; rfl
  unfold descendMosaicCaller at h
  obtain ⟨⟨f, κ, r⟩, h0, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h with hκ
  rw [ht] at h
  obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨c, f, κ, r, j, e, hc, h0, hκ, hj, he, (Option.some.inj h).symm⟩

/-- The step at which a child with a request is born is needed. -/
theorem needs_child {n : S12.Address} {s i : ℕ} {r} (hi : q[i]? = some r) (hr : Plain r) (hu : Under (child n s) r.address)
    {d} (hd : mosaicCaller x (child n s) = some d) {l : ℕ} {e} (he : (mosaicTrace x n)[l]? = some e) (hde : d.disk = e.child) :
    Needs x P q m n l i r :=
  ⟨hi, hr, .inr ⟨s, hu, e, he, by rw [nameDarts_eq hd, hde]⟩⟩

theorem needs_up (A : Alive x P q m) {i r} (hi : q[i]? = some r) (hr : Plain r) {n b : S12.Address} (hb : Under b n)
    (hn : Under n r.address) (hbn : b ≠ n) : ∃ l, Needs x P q m b l i r := by
  obtain ⟨s, hs⟩ := (split_under hb).resolve_left hbn
  obtain ⟨c', hc'⟩ := caller_of (A.valid i r hi) hr.1
  obtain ⟨d, hd, -⟩ := under_some (hs.trans hn) hc'
  obtain ⟨c, f, κ, r', l, e, -, -, -, -, he, hde⟩ := child_read hd
  exact ⟨l, needs_child hi hr (hs.trans hn) hd he (by rw [hde, P505.detachedCaller_disk])⟩

/-- The pool of a caller is named by an ancestor. -/
theorem pool_origin (n : S12.Address) : ∀ {c}, mosaicCaller x n = some c →
    ∃ b d, Under b n ∧ mosaicCaller x b = some d ∧ d.disk.key = c.poolKey ∧ (c.fresh = false → b ≠ n) := by
  induction hL : n.length using Nat.strong_induction_on generalizing n with
  | _ L ih =>
  intro c hc
  rcases P1311.address_cases n with rfl | rfl | ⟨l, s, rfl⟩
  · obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp hc
    refine ⟨[], c, .refl, hc, ?_, fun hf => ?_⟩ <;> cases Option.some.inj h
    · rfl
    · cases hf
  · obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp hc
    refine ⟨[0], c, .refl, hc, ?_, fun hf => ?_⟩ <;> cases Option.some.inj h
    · rfl
    · cases hf
  · obtain ⟨d, f, κ, r, j, e, hd, -, -, -, -, hde⟩ := child_read hc
    have hfr : ∀ D b, c = freshCaller x.2.1 D b → ∃ b d, Under b (child l s) ∧ mosaicCaller x b = some d ∧
        d.disk.key = c.poolKey ∧ (c.fresh = false → b ≠ child l s) := by
      rintro D b rfl
      exact ⟨_, _, .refl, hc, rfl, fun hf => by cases hf⟩
    unfold detachedCaller at hde
    split at hde
    · exact hfr _ _ hde
    · dsimp only at hde
      split_ifs at hde
      · exact hfr _ _ hde
      · obtain ⟨b, d', h1, h2, h3, -⟩ := ih l.length (by rw [← hL, child_length]; omega) l rfl hd
        refine ⟨b, d', h1.tail ⟨s, rfl⟩, h2, by rw [h3, hde], ?_⟩
        rintro - rfl
        have := h1.length.1
        rw [child_length] at this
        omega

end CriticalFK.P1404
