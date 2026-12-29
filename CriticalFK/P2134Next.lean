import CriticalFK.P2134Defs

/-! P2134: the piece after a designated ring. The step after a ring step is taken by a sweep or a terminal disk which begins, by its TEXT, right after a slice of the
same ring (`next_of`). Normality of the code is not used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2134
open S08 I01 S03 P873 P872 P865 P1514

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

/-- A time right after a ring step is written as the time after a slice of this ring. -/
theorem time_after (S : Sit x P q m) (L : Loose x P q m) {i r} (hi : q[i]? = some r) (hr : isRing r = true) {i' : ℕ} {r' : MosaicRequest} (hi' : q[i']? = some r') {t : MosaicTime}
    (hm : t ∈ r'.times) (hv : ValidTime x P q m r.address t) (h : requestStep x P q m r.address t = firstAt x P m q i + 1) :
    ∃ k, k ∈ P2123.ringOf x P m q r.address i ∧ t = .afterJump k := by
  have des : ∀ k, (designatedStep x P q m r.address k).isSome → ∃ rk, q[k]? = some rk ∧ rk.isJump = true ∧ rk.address = r.address ∧
      designatedStep x P q m r.address k = some (firstAt x P m q k) := by
    intro k hk
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨rk, h1, h2, h3⟩ := P1683.designated_jump hl
    exact ⟨rk, h1, h2, h3, h3 ▸ (jump_step h1 h2 (S.valid k rk h1)).1⟩
  cases t with
  | start => simp [requestStep] at h
  | stop => exact absurd rfl hv.2.1
  | mark lo hh k => exact absurd h (L.mark i r hi hr i' r' hi' lo hh k hm hv.1.2.1 (hv.1.1.trans hv.1.2.2.1.le))
  | beforeJump k =>
    obtain ⟨rk, h1, h2, h3, h4⟩ := des k (hv.2.2 k (.inl rfl))
    simp only [requestStep, h4, Option.getD_some] at h
    exact absurd h (L.jump i r hi hr k rk h1 h2 h3)
  | afterJump k =>
    obtain ⟨rk, h1, h2, h3, h4⟩ := des k (hv.2.2 k (.inr rfl))
    simp only [requestStep, h4, Option.map_some, Option.getD_some, add_left_inj] at h
    refine ⟨k, Finset.mem_filter.2 ⟨mem_rings.2 ⟨rk, h1, ?_, h3⟩, h⟩, rfl⟩
    -- the step is a face step
    obtain ⟨_, e, _, side, runs, -, he, -, -, -, hs, -⟩ := ring_read hr (S.valid i r hi)
    rw [← firstAt_eq hi] at he
    cases rk with
    | bridge a ε =>
      exfalso
      obtain ⟨e2, s2, j2, -, g1, -, g2⟩ := bridge_kind (S.valid k _ h1)
      rw [← firstAt_eq h1, h, show a = r.address from h3, he] at g2
      cases Option.some.inj g2
      rw [hs] at g1; cases g1
    | face => rfl
    | chunk => rfl
    | _ => cases h2

/-- **The piece after a ring**, at one late stage. -/
theorem next_of (A : Adm x P q m) (S : Sit x P q m) (L : Loose x P q m) {i r} (hi : q[i]? = some r) (hr : isRing r = true) :
    ∃ (i' k : ℕ), k ∈ P2123.ringOf x P m q r.address i ∧
      ((∃ u, q[i']? = some (MosaicRequest.sweep r.address (.afterJump k) u)) ∨ q[i']? = some (MosaicRequest.terminal r.address (.afterJump k))) := by
  obtain ⟨hj, hc⟩ := ring_jump hr
  have ho := occurs_of hi hc
  have hn := named_of_occurs ho
  have hv := S.valid i r hi
  have hlast : lastAt x P m q i = firstAt x P m q i + 1 := by rw [lastAt_eq hi, firstAt_eq hi]; exact (jump_first hj hi hv).2
  obtain ⟨l, e, t, h1, he, ht, h2, h3⟩ := S.flag _ hn (.last i) ⟨r, hi, rfl, .inr (.inl hj)⟩
  simp only [val, hlast] at h1 h2 h3
  obtain ⟨cl, hcl⟩ := S.caller hn
  have hB := births_of S A.unique
  rcases who A S hB hn (child_at hcl he ht) with ⟨i', r', hC⟩ | ⟨s, hs, hb, -⟩ | ⟨a, s, i', r', hs, hu, hC⟩ | ⟨i', r', hi', ha', hj', hf', -⟩
  · -- a sweep or a terminal of the same caller
    have hw : firstAt x P m q i' ≤ firstAt x P m q i + 1 := by
      by_contra hlt
      have h4 : l < firstAt x P m q i' := h2 (.first i') ⟨r', hC.works⟩ (not_le.1 hlt)
      obtain ⟨-, ⟨-, h5, -⟩ | ⟨-, h5⟩⟩ := hC <;> omega
    obtain ⟨hi', ⟨⟨t1, u1, rfl⟩, h5, h6⟩ | ⟨⟨t1, rfl⟩, h5⟩⟩ := hC
    · have hne : i' ≠ i := by rintro rfl; rw [← Option.some.inj (hi'.symm.trans hi)] at hr; cases hr
      have h7 := (compete A.toFine hi hr hi' rfl hne).1 ⟨_, _, rfl⟩
      rw [← lastAt_eq hi, ← lastAt_eq hi', ← firstAt_eq hi, ← firstAt_eq hi', hlast] at h7
      have h8 : firstAt x P m q i' = firstAt x P m q i + 1 := by omega
      rw [firstAt_eq hi'] at h8
      obtain ⟨k, hk, rfl⟩ := time_after S L hi hr hi' (t := t1) (by simp [MosaicRequest.times]) (S.valid i' _ hi').2.2.2.1 h8
      exact ⟨i', k, hk, .inl ⟨u1, hi'⟩⟩
    · have hne : i' ≠ i := by rintro rfl; rw [← Option.some.inj (hi'.symm.trans hi)] at hr; cases hr
      have h7 := (compete A.toFine hi hr hi' rfl hne).2.1 ⟨_, rfl⟩
      rw [← lastAt_eq hi, ← firstAt_eq hi', hlast] at h7
      have h8 : firstAt x P m q i' = firstAt x P m q i + 1 := by omega
      rw [firstAt_eq hi'] at h8
      obtain ⟨k, hk, rfl⟩ := time_after S L hi hr hi' (t := t1) (by simp [MosaicRequest.times]) (S.valid i' _ hi').2.2.2.1 h8
      exact ⟨i', k, hk, .inr hi'⟩
  · exact absurd (h3 s hs hb) (L.birth i r hi hr s hs)
  · exact (P1648.not_covered A S hi hc (by rintro b rfl; cases hr) hu hC).elim
  · have h4 : l = firstAt x P m q i + 1 := by
      by_contra hne
      have hlt : firstAt x P m q i + 1 < firstAt x P m q i' := by omega
      have h5 : l < firstAt x P m q i' := h2 (.first i') ⟨r', hi', ha', .inr (.inl hj')⟩ hlt
      omega
    exact absurd (hf'.trans h4) (L.jump i r hi hr i' r' hi' hj' ha')

end CriticalFK.P2134
