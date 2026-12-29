import CriticalFK.P1514Place

/-! P1514: cuts of a ring. Which slice contains a base is decided by the order of the cuts. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1514
open I01 S03 P873 P872 P865

variable {x y : PalmSample} {P P' : ℝ} {q : MosaicRequests} {m : MosaicMarks}

/-- Slices which cover all bases of one ring cover all bases of another one. -/
theorem transfer_letter {N N' : ℕ} (h1 : Spread m q N') (h2 : Spread m q N) {o : ℕ} (ho : o < N) {Q : ℝ → ℝ → Prop}
    (hQ : ∀ a b, Q a b → Cut m q a ∧ Cut m q b)
    (hc : ∀ o' < N', ∃ a b, Q a b ∧ ⌊(N' : ℝ) * a⌋₊ ≤ o' ∧ o' < ⌊(N' : ℝ) * b⌋₊) :
    ∃ a b, Q a b ∧ ⌊(N : ℝ) * a⌋₊ ≤ o ∧ o < ⌊(N : ℝ) * b⌋₊ := by
  let R : ℕ → Prop := fun v => ∃ θ, Cut m q θ ∧ 0 ≤ θ ∧ ⌊(N : ℝ) * θ⌋₊ = v
  have h0 : R 0 := ⟨0, .inl rfl, le_rfl, by simp⟩
  have hs : R (Nat.findGreatest R o) := Nat.findGreatest_spec (Nat.zero_le o) h0
  obtain ⟨θ, hθ, hθ0, hv⟩ := hs
  have hle : ⌊(N : ℝ) * θ⌋₊ ≤ o := hv ▸ Nat.findGreatest_le o
  have hmax : ∀ θ', Cut m q θ' → 0 ≤ θ' → ⌊(N : ℝ) * θ'⌋₊ ≤ o → ⌊(N : ℝ) * θ'⌋₊ ≤ ⌊(N : ℝ) * θ⌋₊ := fun θ' k1 k2 k3 => by
    rw [hv]; exact Nat.le_findGreatest k3 ⟨θ', k1, k2, rfl⟩
  have hθ1 : θ < 1 := by
    by_contra hn
    have := Nat.floor_mono (mul_le_mul_of_nonneg_left (not_lt.1 hn) (Nat.cast_nonneg (α := ℝ) N))
    rw [mul_one, Nat.floor_natCast] at this
    omega
  have h3 := h1 θ 1 hθ (.inr (.inl rfl)) hθ0 hθ1
  rw [mul_one, Nat.floor_natCast] at h3
  obtain ⟨a, b, hab, k1, k2⟩ := hc _ h3
  obtain ⟨ca, cb⟩ := hQ a b hab
  have ha : a ≤ θ := by
    by_contra hn
    exact absurd (h1 θ a hθ ca hθ0 (not_le.1 hn)) (not_lt.2 k1)
  have hb : θ < b := by
    by_contra hn
    exact absurd (Nat.floor_mono (mul_le_mul_of_nonneg_left (not_lt.1 hn) (Nat.cast_nonneg (α := ℝ) N'))) (not_le.2 k2)
  refine ⟨a, b, hab, (Nat.floor_mono (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) N))).trans hle, ?_⟩
  by_contra hn
  exact absurd (hmax b cb (hθ0.trans hb.le) (not_lt.1 hn)) (not_le.2 (h2 θ b hθ cb hθ0 hb))

/-- Order of two floors is the order of the cuts. -/
theorem Spread.le_iff {N : ℕ} (h : Spread m q N) {a b : ℝ} (ha : Cut m q a) (hb : Cut m q b) (hb0 : 0 ≤ b) :
    ⌊(N : ℝ) * a⌋₊ ≤ ⌊(N : ℝ) * b⌋₊ ↔ a ≤ b := by
  refine ⟨fun hn => ?_, fun hn => Nat.floor_mono (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) N))⟩
  by_contra h1
  exact absurd (h b a hb ha hb0 (not_le.1 h1)) (not_lt.2 hn)

/-- The two cuts of a slice. -/
def cuts (m : MosaicMarks) : MosaicRequest → ℝ × ℝ
  | .chunk _ _ t u | .central t u => (mosaicTime m t, mosaicTime m u)
  | _ => (0, 1)

theorem cuts_cut {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) : Cut m q (cuts m r).1 ∧ Cut m q (cuts m r).2 := by
  have hm := List.mem_of_getElem? hi
  cases r with
  | chunk a ε t u => exact ⟨.inr (.inr ⟨_, hm, t, by simp [MosaicRequest.times], rfl⟩), .inr (.inr ⟨_, hm, u, by simp [MosaicRequest.times], rfl⟩)⟩
  | central t u => exact ⟨.inr (.inr ⟨_, hm, t, by simp [MosaicRequest.times], rfl⟩), .inr (.inr ⟨_, hm, u, by simp [MosaicRequest.times], rfl⟩)⟩
  | _ => exact ⟨.inl rfl, .inr (.inl rfl)⟩

theorem central_outer (i : ℕ) (t u : MosaicTime) :
    (readMosaicPiece x P q m i (.central t u)).outerStart = ⌊(palmBlue x : ℝ) * (cuts m (.central t u)).1⌋₊ ∧
      (readMosaicPiece x P q m i (.central t u)).outerStop = ⌊(palmBlue x : ℝ) * (cuts m (.central t u)).2⌋₊ := ⟨rfl, rfl⟩

/-- The ends of a slice of a ring with `runs`. -/
theorem ring_outer {i r} (hr : isRing r = true) (hv : (readMosaicPiece x P q m i r).Valid P q m) {e side runs}
    (he : (mosaicTrace x r.address)[(readMosaicPiece x P q m i r).first]? = some e) (hs : e.step = .face side runs) :
    (readMosaicPiece x P q m i r).outerStart = ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ ∧
      (readMosaicPiece x P q m i r).outerStop = ⌊(runs.length : ℝ) * (cuts m r).2⌋₊ := by
  have key : ∀ ε f k j e', mosaicJump x r.address P ε f k = some (j, e') →
      (mosaicTrace x r.address)[j]? = some e' := by
    intro ε f k j e' h
    obtain ⟨j', -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e'', h2, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact h2
  cases r with
  | face a ε =>
    cases hm : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hm, MosaicPiece.Valid] at hv
    | some je =>
      have h1 := key _ _ _ _ _ hm
      simp only [readMosaicPiece, MosaicRequest.address, hm] at he ⊢
      obtain rfl := Option.some.inj (h1.symm.trans he)
      simp [cuts, hs]
  | chunk a ε t u =>
    cases hm : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hm, MosaicPiece.Valid] at hv
    | some je =>
      have h1 := key _ _ _ _ _ hm
      simp only [readMosaicPiece, MosaicRequest.address, hm] at he ⊢
      obtain rfl := Option.some.inj (h1.symm.trans he)
      simp [cuts, hs]
  | _ => simp [isRing] at hr

/-- A face step exposes at least one outer base. -/
theorem runs_pos {n : S12.Address} {c} (hc : mosaicCaller x n = some c) {l : ℕ} {e} (he : (mosaicTrace x n)[l]? = some e)
    {side runs} (hs : e.step = .face side runs) : 0 < runs.length := by
  obtain ⟨z, -, hpe, -⟩ := step_data hc he
  have h := hpe.2.2.2.1
  rw [hs] at h
  exact (Option.ite_none_right_eq_some.mp h).1.1

/-- A flag in a slice of the central ring lies in one letter. -/
theorem slice_one {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) {lo hi : ℕ} {t : ST1.Flag n}
    (h : ST1.flagInclusion M.1.val t P874.centre ∈ r.slice lo hi) :
    ∃ o, lo ≤ o ∧ o < hi ∧ range (ST1.flagInclusion M.1.val t) ⊆ r.slice o (o + 1) := by
  obtain ⟨t1, ⟨i, a1, a2, u, hu, htu⟩, w, hw⟩ := mem_iUnion₂.mp h
  obtain rfl := (P874.centre_flag hw.symm).2
  exact ⟨_, a1, a2, fun p hp => mem_iUnion₂.mpr ⟨_, ⟨i, le_rfl, Nat.lt_succ_self _, u, hu, htu⟩, hp⟩⟩

/-- `ring_read`, for a step which is known. -/
theorem ring_at {i r} (hr : isRing r = true) (hv : (readMosaicPiece x P q m i r).Valid P q m) {e z side runs}
    (he : (mosaicTrace x r.address)[(readMosaicPiece x P q m i r).first]? = some e)
    (hz : mosaicState x r.address (readMosaicPiece x P q m i r).first = some z) (hs : e.step = .face side runs) :
    (readMosaicPiece x P q m i r).outerStart < (readMosaicPiece x P q m i r).outerStop ∧
    (readMosaicPiece x P q m i r).outerStop ≤ runs.length ∧
    (facePanel x.2.1 z e).slice (readMosaicPiece x P q m i r).outerStart (readMosaicPiece x P q m i r).outerStop ⊆
      (readMosaicPiece x P q m i r).cell ∧
    ∀ {t}, centreOf x t ∈ (readMosaicPiece x P q m i r).cell → ∀ {o}, centreOf x t ∈ (facePanel x.2.1 z e).slice o (o + 1) →
      (readMosaicPiece x P q m i r).outerStart ≤ o ∧ o < (readMosaicPiece x P q m i r).outerStop := by
  obtain ⟨c, e', z', side', runs', hc, he', hz', -, -, hs', h1, h2, h3⟩ := ring_read hr hv
  obtain rfl := Option.some.inj (he.symm.trans he')
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  rw [hs] at hs'
  cases hs'
  obtain ⟨z2, hz2, hpe, hx, -, -⟩ := step_data hc he
  obtain rfl := Option.some.inj (hz.symm.trans hz2)
  refine ⟨h1, h2, ?_, fun {t} ht {o} ho => ?_⟩
  · rcases h3 with h | ⟨-, -, h⟩ <;> rw [h]
    exact slice_outer hs _ _
  · rcases h3 with h | ⟨h4, h5, h⟩ <;> rw [h] at ht
    · obtain ⟨o', a1, a2, a3, a4⟩ := slice_letter hx hpe.1.1 ho ht
      omega
    · obtain ⟨o', a1, a2, a3, a4⟩ := slice_letter hx hpe.1.1 ho ht
      have h6 : (facePanel x.2.1 z e).outer = runs.length := by
        have := event_cover hx hpe
        rw [hs] at this
        exact this.1
      omega

end CriticalFK.P1514
