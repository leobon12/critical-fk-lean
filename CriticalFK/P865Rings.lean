import CriticalFK.P865Full

/-! P865: the owner of a triangle of a designated ring; the slices of the ring are complete. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P865
open I01 S03 P873 P872

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

theorem ring_jump {r : MosaicRequest} (h : isRing r = true) : r.isJump = true ∧ ¬ IsCentral r := by
  cases r <;> simp_all [isRing, MosaicRequest.isJump, IsCentral]

theorem request_eq (i : ℕ) (r : MosaicRequest) : (readMosaicPiece x P q m i r).request = r := by
  cases r <;> simp only [readMosaicPiece] <;> split <;> rfl

theorem chunk_valid {i a ε t u} (hv : (readMosaicPiece x P q m i (.chunk a ε t u)).Valid P q m) :
    let p := readMosaicPiece x P q m i (.chunk a ε t u)
    p.outerStart < p.outerStop ∧ ∃ e ∈ p.events, ∃ side runs, e.step = .face side runs ∧ p.outerStop ≤ runs.length := by
  intro p
  unfold MosaicPiece.Valid at hv
  rw [request_eq] at hv
  exact ⟨hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- What a valid ring slice reads. -/
theorem ring_read {i r} (hr : isRing r = true) (hv : (readMosaicPiece x P q m i r).Valid P q m) :
    let p := readMosaicPiece x P q m i r
    ∃ (c : _) (e : PeelEvent (ST1.representative x.2.1.1.1)) (z : _) (side : F14.Side) (runs : List ℕ),
      mosaicCaller x r.address = some c ∧
      (mosaicTrace x r.address)[p.first]? = some e ∧ mosaicState x r.address p.first = some z ∧
      p.events = [e] ∧ p.last = p.first + 1 ∧ e.step = .face side runs ∧
      p.outerStart < p.outerStop ∧ p.outerStop ≤ runs.length ∧
      (p.cell = (facePanel x.2.1 z e).slice p.outerStart p.outerStop ∨
        p.outerStart = 0 ∧ p.outerStop = runs.length ∧
          p.cell = (facePanel x.2.1 z e).slice 0 (facePanel x.2.1 z e).outer) := by
  intro p
  obtain ⟨hj, hc0⟩ := ring_jump hr
  obtain ⟨c, hc⟩ := caller_of hv hc0
  obtain ⟨e, z, he, hz, hl, -, h⟩ := jump_read hc hj rfl hv
  have hev : p.events = [e] := by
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
        have := key _ _ _ _ _ hm
        simp only [readMosaicPiece, MosaicRequest.address, hm] at he
        simp only [p, readMosaicPiece, MosaicRequest.address, hm]
        rw [Option.some.inj (this.symm.trans he)]
    | chunk a ε t u =>
      cases hm : mosaicJump x a P ε true (m.2[i]?.getD 0) with
      | none => simp [readMosaicPiece, MosaicRequest.address, hm, MosaicPiece.Valid] at hv
      | some je =>
        have := key _ _ _ _ _ hm
        simp only [readMosaicPiece, MosaicRequest.address, hm] at he
        simp only [p, readMosaicPiece, MosaicRequest.address, hm]
        rw [Option.some.inj (this.symm.trans he)]
    | _ => simp [isRing] at hr
  obtain ⟨y, hy, hpe⟩ := P874.request_event hc he
  have hl0 := hpe.2.2.2.1
  rcases h with ⟨⟨s, j, hs⟩, h⟩ | ⟨s, runs, hs, h⟩
  · exfalso
    cases r with
    | face a ε =>
      cases hm : mosaicJump x a P ε true (m.2[i]?.getD 0) with
      | none => simp [readMosaicPiece, MosaicRequest.address, hm, MosaicPiece.Valid] at hv
      | some je =>
        obtain ⟨j', h1, h2⟩ := Option.bind_eq_some_iff.mp hm
        obtain ⟨e'', h3, h2⟩ := Option.bind_eq_some_iff.mp h2
        cases Option.some.inj h2
        have h4 := (List.mem_filter.mp (List.mem_of_getElem? h1)).2
        simp only [p, readMosaicPiece, MosaicRequest.address, hm] at hev
        obtain rfl := List.singleton_inj.mp hev
        simp [h3, hs] at h4
    | chunk a ε t u =>
      obtain ⟨-, e', he', s', runs, hs', -⟩ := chunk_valid hv
      have he2 : e' ∈ p.events := he'
      rw [hev, List.mem_singleton] at he2
      subst he2
      rw [hs] at hs'; cases hs'
    | _ => simp [isRing] at hr
  · refine ⟨c, e, z, s, runs, hc, he, hz, hev, hl, hs, ?_, ?_, h⟩
    all_goals
      cases r with
      | face a ε =>
        cases hm : mosaicJump x a P ε true (m.2[i]?.getD 0) with
        | none => simp [readMosaicPiece, MosaicRequest.address, hm, MosaicPiece.Valid] at hv
        | some je =>
          simp only [p, readMosaicPiece, MosaicRequest.address, hm] at hev ⊢
          rw [hs] at hl0
          have h0 := (Option.ite_none_right_eq_some.mp hl0).1.1
          simp only [List.singleton_inj.mp hev, hs]
          first | exact h0 | exact le_rfl
      | chunk a ε t u =>
        obtain ⟨h1, e', he', s', runs', hs', h2⟩ := chunk_valid hv
        have he2 : e' ∈ p.events := he'
        rw [hev, List.mem_singleton] at he2
        subst he2
        rw [hs] at hs'
        cases hs'
        first | exact h1 | exact h2
      | _ => simp [isRing] at hr

/-- A piece which competes with the ring slice `i0` for its step. -/
theorem compete (A : Fine x P q m) {i0 r0 i r} (h0 : q[i0]? = some r0) (hr0 : isRing r0 = true)
    (hi : q[i]? = some r) (ha : r.address = r0.address) (hne : i ≠ i0) :
    ((∃ u v, r = .sweep r0.address u v) → (readMosaicPiece x P q m i0 r0).last ≤ (readMosaicPiece x P q m i r).first ∨
      (readMosaicPiece x P q m i r).last ≤ (readMosaicPiece x P q m i0 r0).first) ∧
    ((∃ u, r = .terminal r0.address u) → (readMosaicPiece x P q m i0 r0).last ≤ (readMosaicPiece x P q m i r).first) ∧
    (isRing r = true → (readMosaicPiece x P q m i r).first = (readMosaicPiece x P q m i0 r0).first →
      (readMosaicPiece x P q m i0 r0).outerStop ≤ (readMosaicPiece x P q m i r).outerStart ∨
      (readMosaicPiece x P q m i r).outerStop ≤ (readMosaicPiece x P q m i0 r0).outerStart) := by
  have hs := A.separate i0 r0 i r h0 hi (Ne.symm hne)
  have hv := A.valid i r hi
  have hl0 : (readMosaicPiece x P q m i0 r0).last = (readMosaicPiece x P q m i0 r0).first + 1 := by
    obtain ⟨_, _, _, _, _, -, -, -, -, h, -⟩ := ring_read hr0 (A.valid i0 r0 h0); exact h
  unfold MosaicPiece.Separate at hs
  rw [request_eq, request_eq] at hs
  refine ⟨?_, ?_, fun hr hf => ?_⟩
  · rintro ⟨u, v, rfl⟩
    cases r0 <;> simp only [isRing, Bool.false_eq_true] at hr0 <;>
      simpa [MosaicRequest.address, MosaicRequest.isJump] using hs
  · rintro ⟨u, rfl⟩
    cases r0 <;> simp only [isRing, Bool.false_eq_true] at hr0 <;>
      simpa [MosaicRequest.address] using hs
  · obtain ⟨_, _, _, _, _, -, -, -, -, hl, -⟩ := ring_read hr hv
    cases r0 <;> simp only [isRing, Bool.false_eq_true] at hr0 <;>
      cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;>
      simp only [MosaicRequest.address] at ha <;> subst ha <;>
      simp only [MosaicRequest.address, MosaicRequest.isJump, forall_const, true_and] at hs <;> omega

theorem slice_outer {k : ℕ} {y : FiniteSample k} {z : PeelState (ST1.representative y.1.1)} {e}
    {s : F14.Side} {runs : List ℕ} (hs : e.step = .face s runs) (lo hi : ℕ) :
    (facePanel y z e).slice lo hi ⊆ (facePanel y z e).slice 0 (facePanel y z e).outer := by
  intro y hy
  obtain ⟨t, ⟨i, -, -, c⟩, hq⟩ := mem_iUnion₂.mp hy
  exact mem_iUnion₂.mpr ⟨t, ⟨i, Nat.zero_le _, panel_bound hs i, c⟩, hq⟩

theorem bridge_kind {i a ε} (hv : (readMosaicPiece x P q m i (.bridge a ε)).Valid P q m) :
    ∃ e s j, (readMosaicPiece x P q m i (.bridge a ε)).events = [e] ∧ e.step = .bridge s j ∧ 0 < j ∧
      (mosaicTrace x a)[(readMosaicPiece x P q m i (.bridge a ε)).first]? = some e := by
  have h0 : 0 < ε := by unfold MosaicPiece.Valid at hv; rw [request_eq] at hv; exact hv.2.2.2.1
  cases hm : mosaicJump x a P ε false (m.2[i]?.getD 0) with
  | none => simp [readMosaicPiece, MosaicRequest.address, hm, MosaicPiece.Valid] at hv
  | some je =>
    obtain ⟨j', h1, h2⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨e, h3, h2⟩ := Option.bind_eq_some_iff.mp h2
    cases Option.some.inj h2
    have h4 := (List.mem_filter.mp (List.mem_of_getElem? h1)).2
    simp only [readMosaicPiece, MosaicRequest.address, hm]
    rw [h3] at h4
    cases hs : e.step with
    | bridge s j =>
      refine ⟨e, s, j, rfl, hs, ?_, h3⟩
      simp only [Option.map_some, hs, Bool.not_false, true_and, decide_eq_true_eq] at h4
      have : (0 : ℝ) < ε * P := mul_pos (by exact_mod_cast h0) hv.1
      exact_mod_cast this.trans h4
    | face s runs => simp [hs] at h4

end CriticalFK.P865
