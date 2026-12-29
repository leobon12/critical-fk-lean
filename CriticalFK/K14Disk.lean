import CriticalFK.P1587Entry
import CriticalFK.P1374Touch
import CriticalFK.P1352
import CriticalFK.P84Labels

/-! K14: in the schedule of one disk (`P1587.Sched`) every point of another piece lies in a flag which is not inside of the disk. This is the
finite half of the new clause `PiecesNear` of `BlockProtects` (K45) for the chart around one whole disk. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1587
open I01 S03 P865 P872 P873

/-! ### Darts of a disk from its cell -/

section Disk
variable {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M}

theorem crossed_next (hD : Exact D) {a t v} (ha : D.dart a = .inl t) (hv : tutteNext M (.inl t) = v) : ∃ b, D.dart b = v :=
  ⟨_,(hD.2.2 a ((hD.2.1 a).2 ⟨t,ha⟩)).trans (by rw [ha]; exact hv)⟩

/-- The base side of a triangle of the disk is a side of the disk. -/
theorem base_in (hD : Exact D) {u} (h : ∃ a, D.dart a = .inl u) : ∃ c, D.dart c = .inr (triangleOf M u) := by
  obtain ⟨a, ha⟩ := h
  rcases P84.next_cases M u with ⟨h2, h3⟩ | ⟨h2, -⟩
  · obtain ⟨b, hb⟩ := crossed_next hD ha h2
    exact crossed_next hD hb h3
  · exact crossed_next hD ha h2

/-- A side with a point all of whose flags lie in the disk is a side of the disk. -/
theorem side_in (hD : Exact D) {s : TutteSide M} {y} (hy : y ∈ tutteSideTrace M s)
    (hin : ∀ t, y ∈ range (ST1.flagInclusion M.1.val t) → range (ST1.flagInclusion M.1.val t) ⊆ D.cell) : s ∈ range D.dart := by
  cases s with
  | inl t =>
    obtain ⟨p, -, hp⟩ := hy
    exact hD.good.centre_iff (hin t ⟨p, hp⟩ ⟨_, rfl⟩)
  | inr q =>
    obtain ⟨t, rfl, ht⟩ := trace_flags hy
    exact base_in hD (hD.good.centre_iff (hin t ht ⟨_, rfl⟩))

/-- A point of a disk of positive perimeter lies in a flag of the disk or on one of its sides. -/
theorem flag_or_side {y} (h0 : 0 < D.filling.1) (hy : y ∈ D.cell) :
    (∃ t, y ∈ range (ST1.flagInclusion M.1.val t) ∧ range (ST1.flagInclusion M.1.val t) ⊆ D.cell) ∨
      ∃ d ∈ range D.dart, y ∈ tutteSideTrace M d := by
  rcases hy with (hy | hy) | ⟨h, -⟩
  · obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 hy
    exact .inl ⟨t, hy, fun z hz => .inl (.inl (mem_iUnion₂.2 ⟨t, ht, hz⟩))⟩
  · obtain ⟨a, hy⟩ := mem_iUnion.1 hy
    exact .inr ⟨_, ⟨a, rfl⟩, hy⟩
  · exact absurd h h0.ne'

theorem slice_flag {r : RingPanel M} {lo hi : ℕ} {y} (hy : y ∈ r.slice lo hi) :
    ∃ t, y ∈ range (ST1.flagInclusion M.1.val t) ∧ range (ST1.flagInclusion M.1.val t) ⊆ r.slice lo hi := by
  obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 hy
  exact ⟨t, hy, fun z hz => mem_iUnion₂.2 ⟨t, ht, hz⟩⟩

end Disk

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {q : MosaicRequests} {i : ℕ} {n a : S12.Address} {i₀ : ℕ}
  {d : FanCaller (ST1.representative x.2.1.1.1)}

/-- The active side of a step of a caller above n is no side of the disk of n. -/
theorem active_off (A : Adm x P q m) {j : ℕ} {r : MosaicRequest} (hj : q[j]? = some r) (hr : ¬ IsCentral r) (hn : Occurs q n)
    (hd : mosaicCaller x n = some d) (hlen : r.address.length < n.length) {l e z} (he : (mosaicTrace x r.address)[l]? = some e)
    (hz : mosaicState x r.address l = some z) {s} (hs : s ∈ range z.disk.dart) (hs' : sideNumber s = z.frame.active) :
    s ∉ nameDarts x n := by
  intro hsn
  obtain ⟨c, hc⟩ := caller_of (A.valid j r hj) hr
  obtain ⟨z', hz', -, -, hsp, -⟩ := step_data hc he
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  have hAt : s ∈ At x r.address l := ⟨z, e, hz, he, hs, fun h => hsp.slot s (.inr h) hs'⟩
  rcases nest A.unique ⟨r, List.mem_of_getElem? hj, hr, .refl⟩ hn hc hd with h | h | h
  · rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨k, rfl⟩, hw⟩
    · exact absurd hlen (by rw [h]; exact lt_irrefl _)
    · obtain ⟨c1, hc1, h1⟩ := under_some hw hd
      obtain ⟨l1, e1, he1, -, h2, h3⟩ := child_darts hc1
      have hs1 : s ∈ range e1.child.dart := h2 ▸ h1 hsn
      have hl : l = l1 := by
        by_contra hne
        exact disjoint_left.1 (at_disj hc hne) hAt (h3 hs1)
      subst hl
      obtain rfl := Option.some.inj (he.symm.trans he1)
      exact hsp.slot s (.inl hs1) hs'
  · exact absurd h.length.1 (not_le.2 hlen)
  · exact disjoint_left.1 h (st_sub hc l ⟨z, hz, hs⟩) hsn

/-- **Every point of another piece lies in a flag which is not inside of the disk.** -/
theorem other_outside (hS : Sched q i n a i₀) (A : Adm x P q m) (hd : mosaicCaller x n = some d) {j : ℕ} {r : MosaicRequest} (hj : q[j]? = some r)
    (hne : j ≠ i) {y} (hy : y ∈ (readMosaicPiece x P q m j r).cell) :
    ∃ t, y ∈ range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ∧
      ¬ range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆ d.disk.cell := by
  by_contra hcon
  push Not at hcon
  have hD : Exact d.disk := exact_mosaic hd
  have hn : Occurs q n := ⟨_, List.mem_of_getElem? hS.terminal, (by rintro ⟨_, _, h⟩; cases h), .refl⟩
  have hzero : mosaicState x n 0 = some (P874.start x d) := P874.requestState_zero hd
  have hcell : (readMosaicPiece x P q m i (.terminal n .start)).cell = d.disk.cell := by
    rw [P874.read_start, P874.stop_cell hzero]; rfl
  have hown : (readMosaicPiece x P q m i (.terminal n .start)).ownedDarts = range d.disk.dart := by
    rw [P874.read_start]
    change (((mosaicState x n 0).map fun z => range z.disk.dart).getD ∅) = _
    rw [hzero]; rfl
  obtain ⟨h1, h2⟩ := A.apart j r i _ hj hS.terminal hne
  have whole : ∀ {S}, S ⊆ (readMosaicPiece x P q m j r).cell →
      (∃ t, y ∈ range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ∧
        range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆ S) → False := fun hs ⟨t, ht, ht'⟩ =>
    h2 t ⟨ht'.trans hs, by rw [hcell]; exact hcon t ht⟩
  have side : ∀ {s}, s ∈ (readMosaicPiece x P q m j r).ownedDarts → y ∈ tutteSideTrace _ s → False := fun hs hy' =>
    disjoint_left.1 h1 hs (by rw [hown]; exact side_in hD hy' hcon)
  have active : ¬ IsCentral r → r.isSweep = true ∨ r.isJump = true → ∀ {l e z}, (mosaicTrace x r.address)[l]? = some e →
      mosaicState x r.address l = some z → y ∈ activeEdgeTrace z → False := by
    intro hr hr' l e z he hz hy'
    obtain ⟨b, hb, hy'⟩ := mem_iUnion₂.1 hy'
    exact active_off A hj hr hn hd (hS.high j r hj hr') he hz ⟨b, rfl⟩ hb
      (by rw [nameDarts_eq hd]; exact side_in hD hy' hcon)
  have hv := A.valid j r hj
  have ring : isRing r = true → False := by
    intro hr
    obtain ⟨-, e, z, sd, runs, -, -, -, -, -, -, -, -, h | ⟨-, -, h⟩⟩ := ring_read hr hv <;>
    · rw [h] at hy; exact whole h.ge (slice_flag hy)
  cases r with
  | fresh b => exact hy
  | central t u => exact whole subset_rfl (slice_flag (show y ∈ RingPanel.slice _ _ _ from hy))
  | face b ε => exact ring rfl
  | chunk b ε t u => exact ring rfl
  | bridge b ε =>
    have hc0 : ¬ IsCentral (.bridge b ε) := by rintro ⟨_, _, h⟩; cases h
    obtain ⟨c, hc⟩ := caller_of hv hc0
    obtain ⟨e, z, he, hz, -, -, ⟨-, h⟩ | ⟨s, runs, -, h | ⟨-, -, h⟩⟩⟩ := jump_read hc rfl rfl hv
    · rw [h] at hy; exact active hc0 (.inr rfl) he hz hy
    · rw [h] at hy; exact whole h.ge (slice_flag hy)
    · rw [h] at hy; exact whole h.ge (slice_flag hy)
  | terminal b u =>
    obtain ⟨z, hz, h0⟩ := A.alive j b u hj
    have h3 : (readMosaicPiece x P q m j (.terminal b u)).cell = z.disk.cell := by
      unfold MosaicPiece.cell; rw [request_eq]; simp only [hz]; rfl
    have h4 : (readMosaicPiece x P q m j (.terminal b u)).ownedDarts = range z.disk.dart := by
      unfold MosaicPiece.ownedDarts; rw [request_eq]; simp only [hz]; rfl
    rw [h3] at hy
    rcases flag_or_side h0 hy with h | ⟨s, hs, hy⟩
    · exact whole h3.ge h
    · exact side (h4 ▸ hs) hy
  | sweep b u v =>
    have hc0 : ¬ IsCentral (.sweep b u v) := by rintro ⟨_, _, h⟩; cases h
    obtain ⟨c, hc⟩ := caller_of hv hc0
    obtain ⟨l, e, z, k1, k2, he, hz, hy⟩ := sweep_cell hc P q m j u v hy
    have hsub := sweep_covers hc P q m j u v k1 k2 he hz
    obtain ⟨z', hz', hpe, hx, -, -⟩ := step_data hc he
    obtain rfl := Option.some.inj (hz.symm.trans hz')
    have exposed : y ∈ exposedOperation x.2.1 z e → False := by
      intro hy
      cases hs : e.step with
      | bridge s k =>
        simp only [exposedOperation, hs] at hy
        exact active hc0 (.inl rfl) he hz hy
      | face s runs =>
        have hsub' := subset_union_right.trans hsub
        simp only [exposedOperation, hs] at hy hsub'
        rcases hy with hy | hy
        · exact whole (subset_union_left.trans hsub') (slice_flag hy)
        · exact active hc0 (.inl rfl) he hz hy
    rcases hy with hy | hy
    · rcases Nat.eq_zero_or_pos e.child.filling.1 with h0 | h0
      · exact exposed (P1352.Gap3_of _ _ _ _ hx hpe h0 hy)
      · rcases flag_or_side h0 hy with h | ⟨s, hs, hy⟩
        · exact whole (subset_union_left.trans hsub) h
        · refine side ?_ hy
          unfold MosaicPiece.ownedDarts
          rw [request_eq]
          refine ⟨e, List.mem_of_getElem? (i := l - (readMosaicPiece x P q m j (.sweep b u v)).first) ?_, hs⟩
          have h5 : (readMosaicPiece x P q m j (.sweep b u v)).events = ((mosaicTrace x b).drop
            (readMosaicPiece x P q m j (.sweep b u v)).first).take ((readMosaicPiece x P q m j (.sweep b u v)).last -
              (readMosaicPiece x P q m j (.sweep b u v)).first) := rfl
          have k1' : (readMosaicPiece x P q m j (.sweep b u v)).first ≤ l := k1
          have k2' : l < (readMosaicPiece x P q m j (.sweep b u v)).last := k2
          rw [h5, List.getElem?_take, List.getElem?_drop, ite_eq_left (by omega), Nat.add_sub_cancel' k1']
          exact he
    · exact exposed hy

/-- The other pieces with their stars are near the flags outside of the disk. -/
theorem region_outside {h : ℕ} (hS : Sched (mosaicRequests h) i n a i₀) (H : finiteMosaicAdmissible x P h m) (hd : mosaicCaller x n = some d)
    {b : S12.Address} (hb : finiteCaller x b = some d) {j p} (hj : (finiteMosaicPieces x P h m)[j]? = some p) (hne : j ≠ i) {y}
    (hy : y ∈ p.cell ∪ p.star) : ∃ t s s', y = ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t s ∧
      ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t s' ∈ flagsOutside x b := by
  rw [P874.pieces_get] at hj
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hj
  have out : ∀ {w}, w ∈ (readMosaicPiece x P (mosaicRequests h) m j r).cell → w ∈ flagsOutside x b := fun hw => by
    obtain ⟨t, h1, h2⟩ := other_outside hS (adm_of H) hd hr hne hw
    exact mem_iUnion₂.2 ⟨t, ⟨d, hb, h2⟩, h1⟩
  rcases hy with hy | hy
  · obtain ⟨t, h1, -⟩ := other_outside hS (adm_of H) hd hr hne hy
    obtain ⟨s, rfl⟩ := h1
    exact ⟨t, s, s, rfl, out hy⟩
  · obtain ⟨t, ⟨k, hk⟩, s, rfl⟩ := mem_iUnion₂.1 hy
    exact ⟨t, s, _, rfl, out hk⟩

end CriticalFK.P1587
#print axioms CriticalFK.P1587.region_outside
