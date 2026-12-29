import CriticalFK.P1687Uni

/-! P1687: the slots of the window are all on a designated slice or all outside of it. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1687
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647
open P873 (IsCentral nameDarts)
open P880 (chunkSlots)
open P1343 (Has Sits RingLabel)

section one
variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {q n : S12.Address}

/-- The detached disk is taken off at its step. -/
theorem child_at {l : ℕ} {c z e} (hc : mosaicCaller x q = some c) (hz : mosaicState x q l = some z) (he : (mosaicTrace x q)[l]? = some e) :
    range e.child.dart ⊆ At x q l := by
  obtain ⟨z', hz', -, -, hs, -⟩ := step_data hc he
  cases hz.symm.trans hz'
  exact fun d hd => ⟨z, e, hz, he, hs.child hd, Set.disjoint_left.1 hs.disj hd⟩

/-- What is left later is on the survivor. -/
theorem later_after {l T : ℕ} (hl : l < T) {c e} (hc : mosaicCaller x q = some c) (he : (mosaicTrace x q)[l]? = some e) :
    St x q T ⊆ range e.after.disk.dart := by
  rintro d ⟨w, hw, hd⟩
  obtain ⟨-, -, -, -, -, hs⟩ := step_data hc he
  exact (state_anti hc (Nat.succ_le_of_lt hl) hs hw).2 hd

theorem at_sub {l : ℕ} : At x q l ⊆ St x q l := fun _ ⟨z, _, hz, _, hd, _⟩ => ⟨z, hz, hd⟩

/-- **The two lists of a ring.** -/
theorem ring_lists {i : ℕ} {r} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true)
    (hv : (readMosaicPiece x P (mosaicRequests h) m i r).Valid P (mosaicRequests h) m) :
    ∃ c z e, mosaicCaller x r.address = some c ∧ jumpAt x P h m r.address i z e ∧
      (∀ o, ∀ v ∈ chunkSlots (readMosaicPiece x P (mosaicRequests h) m i r) o, Sits z e v ∧ (v ∈ e.child.boundary ↔ o = false)) ∧
      (∀ v, v ∈ Lb (chartInterface x P h m (i, true, 0)) ↔
        v ∈ chunkSlots (readMosaicPiece x P (mosaicRequests h) m i r) true ∧ v ∈ e.after.disk.boundary) ∧
      ∀ v, v ∈ Lb (chartInterface x P h m (i, true, 1)) ↔ v ∈ chunkSlots (readMosaicPiece x P (mosaicRequests h) m i r) false := by
  have hj := (ring_jump hr).1
  obtain ⟨z, e, h1, h2, h3, h4⟩ := jump_before hi hj hv
  obtain ⟨c, l, z', e', side, runs, hc, hz, he, hs, h5, -, hP, -⟩ := P1343.ring_data hr hv
  rw [h5] at h1 h2
  cases hz.symm.trans h1; cases he.symm.trans h2
  obtain ⟨z', hz', hpe, -⟩ := step_data hc he
  cases hz.symm.trans hz'
  have hd := (jump_first hj hi hv).1
  have hb : requestStep x P (mosaicRequests h) m r.address (.beforeJump i) = l := by
    simp [requestStep, hd, h5]
  have hw : (readMosaicPiece x P (mosaicRequests h) m i r).after = some e.after := by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv.2.2.1
    have hw' : w = e.after := by
      obtain ⟨-, e2, he2, ht⟩ := jump_step hi hj hv
      cases r <;> simp only [isRing, Bool.false_eq_true] at hr
      all_goals
        simp only [readMosaicPiece] at hw h4
        split at hw
        · simp at hw
        · next q hq =>
          simp only [hq] at h4
          simp only [Option.some.injEq] at hw
          rw [← hw]
          simp only [List.cons.injEq, and_true] at h4
          rw [h4]
    rw [hw, hw']
  have ho : (readMosaicPiece x P (mosaicRequests h) m i r).outputs =
      [((readMosaicPiece x P (mosaicRequests h) m i r).panel.interface (readMosaicPiece x P (mosaicRequests h) m i r).outerStart
          (readMosaicPiece x P (mosaicRequests h) m i r).outerStop true).filter (fun a => a.1 ∈ e.after.disk.boundary),
        (readMosaicPiece x P (mosaicRequests h) m i r).panel.interface (readMosaicPiece x P (mosaicRequests h) m i r).outerStart
          (readMosaicPiece x P (mosaicRequests h) m i r).outerStop false] := by
    unfold MosaicPiece.outputs
    rw [request_eq]
    cases r <;> simp only [isRing, Bool.false_eq_true] at hr
    all_goals simp only [hw]
  refine ⟨c, z, e, hc, ⟨by rw [hb]; exact hz, by rw [hb]; exact he⟩, fun o v h => ?_, fun v => ?_, fun v => ?_⟩
  · rw [P1343.chunkSlots_eq, hP] at h
    obtain ⟨j, hj, hl⟩ := P1343.mem_slots.1 h
    obtain ⟨k1, k2, k3⟩ := P1343.label_sits hpe hs hl
    refine ⟨k1, ?_⟩
    cases o
    · simpa using k2 hj.2.2
    · simpa using k3 hj.2.2
  · rw [P1648.port_read hi]
    simp only [ite_true, ho, List.getElem?_cons_zero, Option.getD_some, Lb, List.mem_map, List.mem_filter, decide_eq_true_eq]
    rw [P1343.chunkSlots_eq]
    unfold P1343.slots
    simp only [List.mem_map]
    constructor
    · rintro ⟨a, ⟨h6, h7⟩, rfl⟩; exact ⟨⟨a, h6, rfl⟩, h7⟩
    · rintro ⟨⟨a, h6, rfl⟩, h7⟩; exact ⟨a, ⟨h6, h7⟩, rfl⟩
  · rw [P1648.port_read hi]
    simp only [ite_true, ho]
    rfl

theorem central_lists {i : ℕ} {a b} (hi : (mosaicRequests h)[i]? = some (.central a b)) (o : Bool) :
    Lb (chartInterface x P h m (i, true, if o then 0 else 1)) = chunkSlots (readMosaicPiece x P (mosaicRequests h) m i (.central a b)) o := by
  rw [P1648.port_read hi]
  cases o <;> rfl
end one

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n q : S12.Address} {h i M : ℕ} {s : F14.Side}
  {T : ℕ → List (ℕ × ℕ)} {r : MosaicRequest}

namespace Jmp
variable (A : Jmp p ω h m n i r s)
include A

theorem uni_rimok (hu : Under q n) (H : RimOK p ω h m T q) (H' : q = n → RimK p ω (Old p ω h m n (Early p ω h m n i)) T n) :
    ∀ᶠ j in atTop, Uni (Win p ω h m n i s M j) (Lb (T j)) := by
  by_cases h0 : q = n
  · exact A.uni_rim (H' h0)
  · exact A.uni_rim (A.down hu h0 H)

theorem uni_central {k : ℕ} {a b} (hk : (mosaicRequests h)[k]? = some (.central a b)) (o : Bool) :
    ∀ᶠ j in atTop, Uni (Win p ω h m n i s M j) (chunkSlots (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m k (.central a b)) o) := by
  have E := A.spot.env
  have hS := sit_ev (typ_of E.set)
  have b0 := P1648.blue_rim E hk
  have r0 := P1648.red_rim E hk
  have dis : ∀ {ρ ρ' : S12.Address} {l : ℕ → List ℕ}, Under ρ n → (∀ᶠ j in atTop, Disjoint (nameDarts (p.finite j ω) ρ) (nameDarts (p.finite j ω) ρ')) →
      (∀ᶠ j in atTop, ∀ v ∈ l j, v ∈ P1648.rimB (p.finite j ω) ρ') → ∀ᶠ j in atTop, Uni (Win p ω h m n i s M j) (l j) := by
    intro ρ ρ' l hu h1 h2
    refine A.uni_apart (q := ρ') ?_ ?_
    · filter_upwards [h1, A.here] with j h3 ⟨c, h4⟩
      exact h3.mono_left (under_some hu h4).choose_spec.2
    · filter_upwards [h2] with j h3 v hv
      have h4 := h3 v hv
      cases hc : mosaicCaller (p.finite j ω) ρ' with
      | none => simp [P1648.rimB, hc] at h4
      | some c =>
        rw [P1648.rimB_eq hc] at h4
        exact mem_name hc (P874.requestState_zero hc) h4
  simp only [← central_lists hk]
  rcases under_root n with hu | hu
  · cases o
    · exact dis hu (hS.mono fun j S => roots_disjoint S) r0.2
    · exact A.uni_rimok hu b0.1 fun h0 => h0 ▸ blue_rimK A.spot (early_start i) hk
  · cases o
    · exact A.uni_rimok hu r0.1 fun h0 => h0 ▸ red_rimK A.spot (early_start i) hk
    · exact dis hu (hS.mono fun j S => (roots_disjoint S).symm) b0.2

theorem uni_ring {k : ℕ} {r' : MosaicRequest} (hk : (mosaicRequests h)[k]? = some r') (hr : isRing r' = true) (o : Bool) :
    ∀ᶠ j in atTop, Uni (Win p ω h m n i s M j) (chunkSlots (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m k r') o) := by
  have E := A.spot.env
  obtain ⟨hj, hc0⟩ := ring_jump hr
  have hq : Occurs (mosaicRequests h) r'.address := occurs_of hk hc0
  have ck : IsCut h r'.address (.beforeJump k) := .before hk rfl hj
  have ca : IsCut h r'.address (.afterJump k) := .after hk rfl hj
  -- the ring and its lists
  have G : ∀ᶠ j in atTop, ∃ c z e, mosaicCaller (p.finite j ω) r'.address = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m r'.address k z e ∧
      stp p ω h m r'.address (.afterJump k) j = stp p ω h m r'.address (.beforeJump k) j + 1 ∧
      (∀ o, ∀ v ∈ chunkSlots (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m k r') o, Sits z e v ∧ (v ∈ e.child.boundary ↔ o = false)) ∧
      (∀ v, v ∈ Lb (chartInterface (p.finite j ω) (p.scale j) h m (k, true, 0)) ↔
        v ∈ chunkSlots (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m k r') true ∧ v ∈ e.after.disk.boundary) ∧
      ∀ v, v ∈ Lb (chartInterface (p.finite j ω) (p.scale j) h m (k, true, 1)) ↔
        v ∈ chunkSlots (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m k r') false := by
    filter_upwards [E.set.legal.at hk, P1648.ring_state E hk hr] with j hv ⟨_, _, _, _, _, _, _, _, _, _, h1, _⟩
    obtain ⟨c, z, e, h2, h3, h4⟩ := ring_lists hk hr hv
    exact ⟨c, z, e, h2, h3, h1, h4⟩
  -- a slot of the ring is not on states of smaller depth
  have off : (∀ᶠ j in atTop, n.length < r'.address.length ∨ n.length = r'.address.length ∧
      (n = r'.address → stp p ω h m n (.beforeJump i) j ≤ stp p ω h m r'.address (.beforeJump k) j)) →
      ∀ᶠ j in atTop, Uni (Win p ω h m n i s M j) (chunkSlots (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m k r') o) := fun hl => by
    filter_upwards [G, A.win_mem M, hl, E.adm] with j ⟨c, z, e, h1, h2, _, h3, _⟩ ⟨c', z', h4, _, h5, _, h6⟩ h7 hA
    exact .inl fun v hv h => P1686.off_state (unique_of hA) hq (.inl A.occ) h1 ⟨z, e, h2.1, h2.2, (h3 o v h).1⟩ h5 h7 (h6 v hv).1
  rcases A.place (named_of_occurs hq) with he | ⟨s', hu⟩ | ⟨s', hu⟩ | hd
  · -- the caller itself
    rcases P1648.cuts_order (typ_of E.set) A.named A.cut (he ▸ ck) with k1 | k1
    · exact off (k1.mono fun j hj => .inr ⟨by rw [he], fun _ => by rw [he]; exact hj⟩)
    cases o
    · filter_upwards [G, A.win_mem M, k1] with j ⟨c, z, e, h1, h2, _, h3, _⟩ ⟨c', z', h4, _, h5, _, h6⟩ h7
      refine .inl fun v hv h => ?_
      obtain ⟨d, hd, hdv⟩ := slot_of (((h3 false v h).2).2 rfl)
      obtain ⟨d', hd', hdv'⟩ := slot_of (h6 v hv).1
      rw [he] at h1 h2
      exact Has.clash (S := At (p.finite j ω) n _) ⟨d, child_at h1 h2.1 h2.2 hd, hdv⟩ (T := St (p.finite j ω) n _) ⟨d', ⟨z', h5, hd'⟩, hdv'⟩
        (at_st h1 h7)
    · have H := outer_sideK (D := Early p ω h m n i) E hk hr (by rw [he] at *; exact k1.mono fun j hj => hj.le)
        (by filter_upwards [G, k1] with j ⟨c, z, e, _, _, h1, _⟩ h2; rw [he] at h1; exact h1.trans_le h2)
      rw [he] at H
      have U := A.uni_later (M := M) H (he ▸ ca) (by filter_upwards [G, k1] with j ⟨c, z, e, _, _, h1, _⟩ h2; rw [he] at h1; exact h1.trans_le h2)
      filter_upwards [U, G, A.win_mem M, k1] with j U ⟨c, z, e, h1, h2, _, h3, h8, _⟩ ⟨c', z', h4, _, h5, _, h6⟩ h7
      refine U.congr fun v hv => propext ((h8 v).trans (and_iff_left_of_imp fun hv' => ?_))
      obtain ⟨d', hd', hdv'⟩ := slot_of (h6 v hv).1
      rw [he] at h1 h2
      exact (h3 true v hv').1.after d' (later_after h7 h1 h2.2 ⟨z', h5, hd'⟩) hdv'
  · -- a caller above
    have ho : Occurs (mosaicRequests h) (P873.child r'.address s') := A.occ.up hu
    obtain ⟨u, l1, l2⟩ := P1648.cut_lab (typ_of E.set) ck
    have B : ∀ᶠ j in atTop, ∀ v ∈ Win p ω h m n i s M j, ∃ e c d, mosaicCaller (p.finite j ω) r'.address = some c ∧
        (mosaicTrace (p.finite j ω) r'.address)[birthStep (p.finite j ω) r'.address s']? = some e ∧
        d ∈ range e.child.dart ∧ d ∈ At (p.finite j ω) r'.address (birthStep (p.finite j ω) r'.address s') ∧ sideNumber d = v := by
      filter_upwards [A.win_has M, A.here] with j h1 ⟨c, h2⟩ v hv
      obtain ⟨d, hd, hdv⟩ := h1 v hv
      obtain ⟨e, c', h3, h4, h5, h6⟩ := below_birth hu h2
      exact ⟨e, c', d, h3, h4, h5 hd, h6 (h5 hd), hdv⟩
    cases o
    · -- the inner side
      have none : (∀ᶠ j in atTop, stp p ω h m r'.address (.beforeJump k) j ≠ birthStep (p.finite j ω) r'.address s') →
          ∀ᶠ j in atTop, Uni (Win p ω h m n i s M j) (chunkSlots (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m k r') false) := fun hne => by
        filter_upwards [G, B, hne] with j ⟨c, z, e, h1, h2, _, h3, _⟩ B h4
        refine .inl fun v hv h => ?_
        obtain ⟨e', c', d', _, _, _, h5, h6⟩ := B v hv
        obtain ⟨d, hd, hdv⟩ := slot_of (((h3 false v h).2).2 rfl)
        exact Has.clash (S := At (p.finite j ω) _ _) ⟨d, child_at h1 h2.1 h2.2 hd, hdv⟩ (T := At (p.finite j ω) _ _) ⟨d', h5, h6⟩ (at_disj h1 h4)
      rcases order (typ_of E.set) (named_of_occurs hq) l1 (w := .birth s') ho with k1 | k1 | k1
      · exact none (by filter_upwards [k1, l2] with j a b; exact (lt_of_eq_of_lt b.symm a).ne)
      · have hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m r'.address (P873.child r'.address s') k z e := by
          filter_upwards [k1, l2, trace_pos E (named_of_occurs ho), G] with j a b ⟨d, hd, _⟩ ⟨c, z, e, h1, h2, _⟩
          obtain ⟨c', e', h3, h4, h5⟩ := birth_full hd
          have h6 : stp p ω h m r'.address (.beforeJump k) j = birthStep (p.finite j ω) r'.address s' := b.symm.trans a
          cases h1.symm.trans h3
          have h7 := h2.2
          change (mosaicTrace (p.finite j ω) r'.address)[stp p ω h m r'.address (.beforeJump k) j]? = some e at h7
          rw [h6] at h7
          cases h7.symm.trans h4
          exact ⟨z, e, h2, c, h1, h5 ▸ hd⟩
        have U := A.uni_rimok (M := M) hu (P1648.inner_rim E hk hr (named_of_occurs ho) hb) fun h0 => by
          have := inner_rimK (D := Early p ω h m n i) A.spot (early_start i) hk hr (named_of_occurs ho) hb
          rwa [h0] at this
        filter_upwards [U, G] with j U ⟨c, z, e, _, _, _, _, _, h1⟩
        exact U.congr fun v _ => propext (h1 v)
      · exact none (by filter_upwards [k1, l2] with j a b; exact (lt_of_lt_of_eq a b).ne')
    · -- the outer side
      have U := A.uni_above (M := M) (P1648.outer_anch E hk hr) hu (by
        filter_upwards [P1648.outer_mem E hk hr] with j ⟨c, z, w, _, _, h1, _, h2⟩ v hv
        exact ⟨w, h1, (h2 v hv).1⟩)
      filter_upwards [U, G, B] with j U ⟨c, z, e, h1, h2, _, h3, h4, _⟩ B
      refine U.congr fun v hv => propext ((h4 v).trans (and_iff_left_of_imp fun hv' => ?_))
      obtain ⟨e', c', d', h5, h6, h7, h8, h9⟩ := B v hv
      obtain ⟨k1, k2⟩ := h3 true v hv'
      obtain ⟨z1, hz1, -⟩ := step_data h1 h6
      rcases lt_trichotomy (stp p ω h m r'.address (.beforeJump k) j) (birthStep (p.finite j ω) r'.address s') with l | l | l
      · exact k1.after d' (later_after l h1 h2.2 (at_sub h8)) h9
      · have h10 := h2.2
        change (mosaicTrace (p.finite j ω) r'.address)[stp p ω h m r'.address (.beforeJump k) j]? = some e at h10
        rw [l] at h10
        cases h10.symm.trans h6
        exact absurd (k2.1 (k1.child d' h7 h9)) (by simp)
      · obtain ⟨d, hd, hdv⟩ := k1.dart
        exact (Has.clash (S := At (p.finite j ω) _ _) ⟨d', h8, h9⟩ (T := St (p.finite j ω) _ _) ⟨d, ⟨z, h2.1, hd⟩, hdv⟩ (at_st h1 l)).elim
  · exact off (.of_forall fun j => .inl (by have := hu.length.1; rw [P873.child_length] at this; omega))
  · refine A.uni_apart hd ?_
    filter_upwards [G] with j ⟨c, z, e, h1, h2, _, h3, _⟩ v hv
    exact (RingLabel.st ⟨z, e, h2.1, h2.2, (h3 o v hv).1⟩).mono (st_sub h1 _)

/-- **All slices.** -/
theorem uni_chunk {k : ℕ} {r' : MosaicRequest} (hk : (mosaicRequests h)[k]? = some r') (hr : r'.isChunk = true) (o : Bool) :
    ∀ᶠ j in atTop, Uni (Win p ω h m n i s M j) (chunkSlots (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m k r') o) := by
  rcases P1343.isChunk_cases hr with h | ⟨t, u, rfl⟩
  · exact A.uni_ring hk h o
  · exact A.uni_central hk o

end Jmp
end CriticalFK.P1687
