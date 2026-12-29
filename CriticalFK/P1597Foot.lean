import CriticalFK.P1597Names
import CriticalFK.P865Birth

/-! P1597: every piece has a foot in the disk of its caller, a dart or a triangle of its own. So no
piece lies behind a terminal or inside of a sweep. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1597
open I01 S03 P873 P872 P865 P1302

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

/-- `LiveSweeps`, for a list of requests. -/
def Lively (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) : Prop :=
  ∀ (i : ℕ) (r : MosaicRequest), q[i]? = some r → r.isSweep = true →
    ∃ e ∈ (readMosaicPiece x P q m i r).events, 0 < e.child.filling.1

/-- A designated bridge owns the dart of its active side. -/
theorem bridge_foot (A : Adm x P q m) {i a ε} (hi : q[i]? = some (.bridge a ε)) :
    ∃ d ∈ (readMosaicPiece x P q m i (.bridge a ε)).ownedDarts, d ∈ nameDarts x a := by
  have hv := A.valid i _ hi
  obtain ⟨c, hc⟩ := caller_of hv (by rintro ⟨_, _, h⟩; cases h)
  obtain ⟨e, s, j, hev, hs, -, he⟩ := bridge_kind hv
  obtain ⟨z, hz, hpe, -, hsp, -⟩ := step_data hc he
  have hb : (readMosaicPiece x P q m i (.bridge a ε)).before = some z := by
    cases hm : mosaicJump x a P ε false (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hm, MosaicPiece.Valid] at hv
    | some je =>
      simp only [readMosaicPiece, MosaicRequest.address, hm] at hz ⊢
      exact hz
  obtain ⟨d, hd⟩ : ∃ d, sideNumber (z.disk.dart d) = z.frame.active := by
    obtain ⟨-, -, -, -, h⟩ := hpe
    rcases e with ⟨st, ins, C, E⟩
    dsimp only at hs
    subst hs
    cases ins with
    | face => exact h.elim
    | bridge s' j' p => obtain ⟨-, -, -, -, d, hd, -⟩ := h; exact ⟨d, hd⟩
  refine ⟨z.disk.dart d, ?_, st_sub hc _ ⟨z, hz, d, rfl⟩⟩
  unfold MosaicPiece.ownedDarts
  rw [request_eq]
  refine ⟨⟨z, hb, d, rfl⟩, fun e' he' => ?_⟩
  rw [hev, List.mem_singleton] at he'
  subst he'
  exact ⟨fun h => hsp.slot _ (.inl h) hd, fun h => hsp.slot _ (.inr h) hd⟩

/-- A triangle of a designated ring slice. -/
theorem ring_foot (A : Adm x P q m) {i r} (hi : q[i]? = some r) (hr : isRing r = true) :
    ∃ t, range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆ (readMosaicPiece x P q m i r).cell ∧
      (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ nameDarts x r.address := by
  obtain ⟨c, e, z, side, runs, hc, he, hz, -, -, hs, hlt, hle, hcell⟩ := ring_read hr (A.valid i r hi)
  obtain ⟨z', hz', hpe, hx, -, -⟩ := step_data hc he
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  obtain ⟨t, ht⟩ := ring_letter hpe hx hs (o := (readMosaicPiece x P q m i r).outerStart) (by omega)
  refine ⟨t, ?_, st_sub hc _ (at_sub _ (exposed_at hc he hz ?_).1)⟩
  · rcases hcell with h | ⟨-, -, h⟩ <;> rw [h]
    · exact ht.trans (slice_mono _ le_rfl hlt)
    · exact ht.trans (slice_outer hs _ _)
  · unfold exposedOperation
    rw [hs]
    exact Or.inl (slice_outer hs _ _ (ht ⟨P874.centre, rfl⟩))

/-- **The foot.** -/
theorem foot (A : Adm x P q m) (hL : Lively x P q m) {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : ¬ IsCentral r)
    (hf : ∀ b, r ≠ .fresh b) :
    (∃ d ∈ (readMosaicPiece x P q m i r).ownedDarts, d ∈ nameDarts x r.address) ∨
    ∃ t, range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆ (readMosaicPiece x P q m i r).cell ∧
      (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ nameDarts x r.address := by
  cases r with
  | central t u => exact (hr ⟨t, u, rfl⟩).elim
  | fresh a => exact (hf a rfl).elim
  | bridge a ε => exact .inl (bridge_foot A hi)
  | face a ε => exact .inr (ring_foot A hi rfl)
  | chunk a ε t u => exact .inr (ring_foot A hi rfl)
  | terminal a t =>
    obtain ⟨c, -, ⟨d, hd⟩, hs⟩ := A.darts hi
    exact .inl ⟨d, hd, hs hd⟩
  | sweep a t u =>
    obtain ⟨c, hc⟩ := caller_of (A.valid i _ hi) hr
    obtain ⟨e, he, hp⟩ := hL i _ hi rfl
    have hd : e.child.dart (P656.slotDart e.child hp 0) ∈ (readMosaicPiece x P q m i (.sweep a t u)).ownedDarts :=
      ⟨e, he, _, rfl⟩
    obtain ⟨l, -, -, h⟩ := sweep_own hc P q m i t u (Or.inl hd)
    exact .inl ⟨_, hd, st_sub hc l (at_sub l h)⟩

/-- No piece lies inside of another one. -/
theorem excluded (A : Adm x P q m) (hL : Lively x P q m) {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : ¬ IsCentral r)
    (hf : ∀ b, r ≠ .fresh b) {j : ℕ} {s : MosaicRequest} (hj : q[j]? = some s) (hne : r.address ≠ s.address) {S : Darts x}
    (hS : nameDarts x r.address ⊆ S) (h1 : S ⊆ (readMosaicPiece x P q m j s).ownedDarts)
    (h2 : ∀ t, (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ S →
      range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆ (readMosaicPiece x P q m j s).cell) : False := by
  have hij : i ≠ j := by
    rintro rfl
    exact hne (by rw [Option.some.inj (hi.symm.trans hj)])
  obtain ⟨a1, a2⟩ := A.apart i r j s hi hj hij
  rcases foot A hL hi hr hf with ⟨d, hd, hd'⟩ | ⟨t, ht, ht'⟩
  · exact disjoint_left.mp a1 hd (h1 (hS hd'))
  · exact a2 t ⟨ht, h2 t (hS ht')⟩

/-- No entered step inside of a sweep. -/
theorem sweep_free (A : Adm x P q m) (hL : Lively x P q m) {c : FiniteChartCode}
    (hq : q = mosaicRequests c.key.requests) {a : S12.Address} {l : ℕ} (hl : l ∈ entered c x a) {j t u}
    (hj : q[j]? = some (.sweep a t u)) (h1 : (readMosaicPiece x P q m j (.sweep a t u)).first ≤ l) :
    (readMosaicPiece x P q m j (.sweep a t u)).last ≤ l := by
  by_contra h2
  rw [not_le] at h2
  obtain ⟨s, e, i, r, he, hi, hr, hf, hu, hsub, ca, hca⟩ := entered_data A hq hl
  obtain ⟨z, hz, hpe, hx, -, -⟩ := step_data hca he
  refine excluded A hL hi hr hf hj (under_child_ne hu) hsub (fun d hd => ⟨e, ?_, hd⟩) fun t' ht' => ?_
  · set p := readMosaicPiece x P q m j (.sweep a t u) with hp
    refine List.mem_of_getElem? (i := l - p.first) ?_
    change (((mosaicTrace x a).drop p.first).take (p.last - p.first))[l - p.first]? = _
    rw [List.getElem?_take, List.getElem?_drop, ite_eq_left (by omega), Nat.add_sub_cancel' h1, he]
  · exact ((exact_event hx hpe).1.good.range_subset ht').trans
      (subset_union_left.trans (sweep_covers hca P q m j t u h1 h2 he hz))

/-- No entered step behind a terminal. -/
theorem terminal_free (A : Adm x P q m) (hL : Lively x P q m) {c : FiniteChartCode}
    (hq : q = mosaicRequests c.key.requests) {a : S12.Address} {l : ℕ} (hl : l ∈ entered c x a) {j t}
    (hj : q[j]? = some (.terminal a t)) : l < (readMosaicPiece x P q m j (.terminal a t)).first := by
  by_contra h
  rw [not_lt] at h
  obtain ⟨s, e, i, r, he, hi, hr, hf, hu, hsub, ca, hca⟩ := entered_data A hq hl
  obtain ⟨y, hy, -⟩ := A.alive j a t hj
  have hy' : mosaicState x a (readMosaicPiece x P q m j (.terminal a t)).first = some y := hy
  obtain ⟨z, hz, -⟩ := step_data hca he
  have hyx := (state_anti hca (Nat.zero_le _) (P874.requestState_zero hca) hy').1
  have hch : range e.child.dart ⊆ range y.disk.dart := by
    intro d hd
    obtain ⟨z', hz', h5⟩ := at_sub _ (child_at hca he hd)
    exact (state_anti hca h hy' hz').2 h5
  have ho : (readMosaicPiece x P q m j (.terminal a t)).ownedDarts = range y.disk.dart := by
    unfold MosaicPiece.ownedDarts; rw [request_eq]; simp only [hy]; rfl
  have hcell : (readMosaicPiece x P q m j (.terminal a t)).cell = y.disk.cell := by
    unfold MosaicPiece.cell; rw [request_eq]; simp only [hy]; rfl
  refine excluded A hL hi hr hf hj (under_child_ne hu) hsub (by rw [ho]; exact hch) fun t' ht' => ?_
  rw [hcell]
  exact hyx.good.range_subset (hch ht')

end CriticalFK.P1597
