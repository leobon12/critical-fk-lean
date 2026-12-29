import CriticalFK.P865Nest
import CriticalFK.P874Central

/-! P865: on every admissible realization the slices of a designated ring leave no base out. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P865
open I01 S03 P873 P872

/-- Every prefix number is attained at a letter `true`. -/
theorem count_attained : ∀ (w : List Bool) (o : ℕ), o < w.count true →
    ∃ k, ∃ _ : k < w.length, (w.take (k+1)).count true = o + 1
  | [], o, h => by simp at h
  | b :: w, o, h => by
    cases b with
    | true =>
      cases o with
      | zero => exact ⟨0, by simp, by simp⟩
      | succ o =>
        obtain ⟨k, hk, h1⟩ := count_attained w o (by simpa using h)
        exact ⟨k+1, by simpa using hk, by simp [List.take_succ_cons, h1]⟩
    | false =>
      obtain ⟨k, hk, h1⟩ := count_attained w o (by simpa using h)
      exact ⟨k+1, by simpa using hk, by simpa [List.take_succ_cons] using h1⟩

theorem slice_mono {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) {lo hi lo' hi' : ℕ}
    (h : lo' ≤ lo) (h' : hi ≤ hi') : r.slice lo hi ⊆ r.slice lo' hi' := by
  intro y hy
  obtain ⟨t, ⟨i, a, b, c⟩, hq⟩ := mem_iUnion₂.mp hy
  exact mem_iUnion₂.mpr ⟨t, ⟨i, h.trans a, b.trans_le h', c⟩, hq⟩

/-- Every outer base of an exposed ring carries a triangle. -/
theorem ring_letter {k : ℕ} {y : FiniteSample k} {z : PeelState (ST1.representative y.1.1)} {e}
    (hv : IsPeelEvent y z e) (hx : Exact z.disk) {s : F14.Side} {runs : List ℕ} (hs : e.step = .face s runs)
    {o : ℕ} (ho : o < runs.length) : ∃ t, range (ST1.flagInclusion (ST1.representative y.1.1).1.val t) ⊆
      (facePanel y z e).slice o (o+1) := by
  suffices h : ∃ i u, (facePanel y z e).baseIndex i = o ∧ (facePanel y z e).flag i = some u by
    obtain ⟨i, u, h1, h2⟩ := h
    exact ⟨u, fun p hp => mem_iUnion₂.mpr ⟨u, ⟨i, h1.ge, by omega, u, h2, rfl⟩, hp⟩⟩
  obtain ⟨-, -, -, -, h⟩ := hv
  rcases e with ⟨st, ins, C, E⟩
  dsimp only at hs
  subst hs
  cases ins with
  | bridge => exact h.elim
  | face s' d rep c =>
    obtain ⟨-, -, ⟨-, -, -, e, hA, hD, hE, -⟩, -⟩ := h
    have hex : ∃ e, FacePanelIdentification y z s runs C E.disk e := ⟨e, hA, hD, hE⟩
    have key : ∀ r : RingPanel (ST1.representative y.1.1), r = facePanel y z ⟨.face s runs, .face s' d rep c, C, E⟩ →
        ∃ i u, r.baseIndex i = o ∧ r.flag i = some u := by
      intro r hr
      simp only [facePanel, dif_pos hex] at hr
      subst hr
      obtain ⟨⟨-, -, hcr, -⟩, -, -⟩ := hex.choose_spec
      have hflag : ∀ i, ∃ u, crossedFlag (z.disk.dart (hex.choose (.inr (i, (runWord s runs)[i])))) = some u := by
        intro i
        obtain ⟨v, hv⟩ := (hx.2.1 _).1 ((hcr (.inr (i, (runWord s runs)[i]))).1 trivial)
        exact ⟨v, by rw [hv]; rfl⟩
      have hc := (P491.runWord_count s runs).1
      by_cases hl : s = .left
      · obtain ⟨i, hi, h1⟩ := count_attained (runWord s runs) o (by omega)
        obtain ⟨u, hu⟩ := hflag ⟨i, hi⟩
        exact ⟨⟨i, hi⟩, u, by simp [hl] at h1 ⊢; omega, hu⟩
      · obtain ⟨i, hi, h1⟩ := count_attained (runWord s runs) (runs.length - 1 - o) (by omega)
        obtain ⟨u, hu⟩ := hflag ⟨i, hi⟩
        exact ⟨⟨i, hi⟩, u, by simp only [hl, if_false, h1]; omega, hu⟩
    exact key _ rfl

/-- What is used of an admissible realization. -/
structure Adm (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) : Prop extends Fine x P q m where
  unique : Unique x q
  cover : ∀ y, ∃ (i : ℕ) (r : MosaicRequest), q[i]? = some r ∧ y ∈ (readMosaicPiece x P q m i r).cell
  apart : ∀ i r j s, q[i]? = some r → q[j]? = some s → i ≠ j →
    Disjoint (readMosaicPiece x P q m i r).ownedDarts (readMosaicPiece x P q m j s).ownedDarts ∧
    (readMosaicPiece x P q m i r).Apart (readMosaicPiece x P q m j s)
  alive : ∀ (i : ℕ) a t, q[i]? = some (.terminal a t) →
    ∃ z, (readMosaicPiece x P q m i (.terminal a t)).after = some z ∧ 0 < z.disk.filling.1

theorem adm_of {x P h m} (H : finiteMosaicAdmissible x P h m) : Adm x P (mosaicRequests h) m := by
  have hg : ∀ i r, (mosaicRequests h)[i]? = some r →
      (finiteMosaicPieces x P h m)[i]? = some (readMosaicPiece x P (mosaicRequests h) m i r) := by
    intro i r hr; rw [pieces_get, pieceAt, hr]; rfl
  obtain ⟨h1, h2, h3⟩ := H.2.2.2.2.2.2.2.2.1
  refine ⟨fine_of H, unique_of H, fun y => ?_, ?_, fun i a t hi => ?_⟩
  · have := H.2.2.2.1.ge (mem_univ y)
    obtain ⟨p, hp, hy⟩ := mem_iUnion₂.mp this
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    have hi' := hi
    rw [pieces_get, pieceAt] at hi'
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hi'
    exact ⟨i, r, hr, hy⟩
  · have key : ∀ i r j s, (mosaicRequests h)[i]? = some r → (mosaicRequests h)[j]? = some s → i < j →
        Disjoint (readMosaicPiece x P (mosaicRequests h) m i r).ownedDarts (readMosaicPiece x P (mosaicRequests h) m j s).ownedDarts ∧
        (readMosaicPiece x P (mosaicRequests h) m i r).Apart (readMosaicPiece x P (mosaicRequests h) m j s) := by
      intro i r j s hr hs hij
      obtain ⟨hi, e1⟩ := List.getElem?_eq_some_iff.mp (hg i r hr)
      obtain ⟨hj, e2⟩ := List.getElem?_eq_some_iff.mp (hg j s hs)
      have a1 := List.pairwise_iff_getElem.mp h1 i j hi hj hij
      have a2 := List.pairwise_iff_getElem.mp h3 i j hi hj hij
      rw [e1, e2] at a1 a2
      exact ⟨a1, a2⟩
    intro i r j s hr hs hij
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i r j s hr hs h
    · obtain ⟨a1, a2⟩ := key j s i r hs hr h
      exact ⟨a1.symm, fun t ht => a2 t ⟨ht.2, ht.1⟩⟩
  · exact h2 _ (List.mem_of_getElem? (hg i _ hi)) a t (by simp [readMosaicPiece])

section
variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

abbrev centreOf (x : PalmSample) (t : ST1.Flag (ST4.size x.1)) :=
  ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t P874.centre

theorem caller_of {i r} (hv : (readMosaicPiece x P q m i r).Valid P q m) (hr : ¬ IsCentral r) :
    ∃ c, mosaicCaller x r.address = some c := by
  have h := hv.2.1
  cases hc : mosaicCaller x r.address with
  | some c => exact ⟨c, rfl⟩
  | none =>
    have hs : ∀ l, mosaicState x r.address l = none := by simp [mosaicState, hc]
    have ht : mosaicTrace x r.address = [] := by simp [mosaicTrace, hc]
    exfalso
    cases r with
    | central t u => exact hr ⟨t, u, rfl⟩
    | bridge a ε => simp [readMosaicPiece, MosaicRequest.address, mosaicJump, mosaicJumpIndices] at h ht; simp [ht] at h
    | face a ε => simp [readMosaicPiece, MosaicRequest.address, mosaicJump, mosaicJumpIndices] at h ht; simp [ht] at h
    | chunk a ε t u => simp [readMosaicPiece, MosaicRequest.address, mosaicJump, mosaicJumpIndices] at h ht; simp [ht] at h
    | fresh a => simp [readMosaicPiece, hs] at h
    | sweep a t u => simp [readMosaicPiece, hs] at h
    | terminal a t => simp [readMosaicPiece, hs] at h

/-- Where the centre of a flag lies, seen from the caller of the piece. -/
theorem centre_cases {i r} (hv : (readMosaicPiece x P q m i r).Valid P q m) (hr : ¬ IsCentral r)
    {t} (ht : centreOf x t ∈ (readMosaicPiece x P q m i r).cell) :
    let p := readMosaicPiece x P q m i r
    ((∃ u v, r = .sweep r.address u v) ∧ ∃ l, p.first ≤ l ∧ l < p.last ∧ (.inl t) ∈ At x r.address l) ∨
    ((∃ u, r = .terminal r.address u) ∧ (.inl t) ∈ St x r.address p.first) ∨
    (r.isJump = true ∧ ∃ e, (mosaicTrace x r.address)[p.first]? = some e ∧
      (.inl t) ∈ At x r.address p.first \ range e.child.dart) := by
  obtain ⟨c, hc⟩ := caller_of hv hr
  cases r with
  | central t u => exact (hr ⟨t, u, rfl⟩).elim
  | fresh a => exact ht.elim
  | sweep a u v =>
    refine Or.inl ⟨⟨u, v, rfl⟩, ?_⟩
    obtain ⟨l, e, z, h1, h2, he, hz, hy⟩ := sweep_cell hc P q m i u v ht
    refine ⟨l, h1, h2, ?_⟩
    rcases hy with hy | hy
    · obtain ⟨z', -, hv, hx, -, -⟩ := step_data hc he
      exact child_at hc he ((exact_event hx hv).1.good.centre_iff hy)
    · exact (exposed_at hc he hz hy).1
  | terminal a u =>
    refine Or.inr (Or.inl ⟨⟨u, rfl⟩, ?_⟩)
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.2.1
    have hz' : mosaicState x a (readMosaicPiece x P q m i (.terminal a u)).first = some z := hz
    refine ⟨z, hz', ?_⟩
    have ht' : centreOf x t ∈ ((readMosaicPiece x P q m i (.terminal a u)).after.map (·.disk.cell)).getD ∅ := ht
    rw [hz] at ht'
    exact (state_anti hc (Nat.zero_le _) (P874.requestState_zero hc) hz').1.good.centre_iff ht'
  | _ =>
    refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    obtain ⟨e, z, he, hz, -, -, h⟩ := jump_read hc rfl rfl hv
    refine ⟨e, he, exposed_at hc he hz ?_⟩
    rcases h with ⟨-, h⟩ | ⟨s, runs, hs, h⟩
    · rw [h] at ht; exact (P874.edge_centre ht).elim
    · unfold exposedOperation
      rw [hs]
      left
      rcases h with h | ⟨-, -, h⟩ <;> rw [h] at ht
      · obtain ⟨t1, ⟨k, -, a2, u, hu, htu⟩, hq⟩ := mem_iUnion₂.mp ht
        exact mem_iUnion₂.mpr ⟨t1, ⟨k, Nat.zero_le _, panel_bound hs k, u, hu, htu⟩, hq⟩
      · exact ht

end
end CriticalFK.P865
