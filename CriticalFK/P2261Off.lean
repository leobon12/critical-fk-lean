import CriticalFK.P2261Tops

/-! P2261, part 2: the labels created by a ring slice, seen from a caller just before a requested jump: the active slot carries none of them.
`root_off`, `outer_off`, `inner_off` follow the case distinctions of `P1648.root_seen`, `outer_seen`, `inner_seen`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2261
open I01 S08 P799 P965 P1645 P872 P865 P1514 P1647 P1648
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ}

/-- The active slot of the caller n just before the jump i carries no label of S. -/
def Off (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (i : ℕ) : Prop :=
  ∀ᶠ j in atTop, ∀ y, mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some y → y.frame.active ∉ Lb (S j)

variable {S : ℕ → List (ℕ × ℕ)} {i' : ℕ} {r' : MosaicRequest}

theorem off_of (W : Eater p ω h m i' r' (.beforeJump i'))
    (H : ∀ᶠ j in atTop, ∀ y, mosaicState (p.finite j ω) r'.address (stp p ω h m r'.address (.beforeJump i') j) = some y → ∀ v ∈ Lb (S j), v ∉ y.disk.boundary) :
    Off p ω h m S r'.address i' := by
  filter_upwards [H, W.live] with j h1 ⟨c, z, h2, h3, _⟩ y hy hv
  exact h1 y hy _ hv ((mem_boundary (valid_state h2 h3 hy)).2 (.inl rfl))

/-- Labels which are old at an earlier cut of the same caller. -/
theorem off_old (E : Env p ω h m) (N : New p ω h m) (W : Eater p ω h m i' r' (.beforeJump i')) (hj' : r'.isJump = true) {t : MosaicTime} (ht : IsCut h r'.address t)
    (hl : ∀ᶠ j in atTop, stp p ω h m r'.address t j < stp p ω h m r'.address (.beforeJump i') j)
    (H : ∀ᶠ j in atTop, ∃ z, mosaicState (p.finite j ω) r'.address (stp p ω h m r'.address t j) = some z ∧ OldBoundary (Lb (S j)) z.disk) : Off p ω h m S r'.address i' := by
  filter_upwards [fresh_top E W.get rfl hj' N ht, hl, H, W.live] with j h1 h2 ⟨z, hz, h3⟩ ⟨c, _, h4, h5, _⟩ y hy hv
  exact h1 h2 z y hz hy (old_later h4 h2.le hz hy h3 ((mem_boundary (valid_state h4 h5 hy)).2 (.inl rfl)) hv)

/-- From the rim of a caller at or above the piece. -/
theorem off_rim (E : Env p ω h m) (N : New p ω h m) (W : Eater p ω h m i' r' (.beforeJump i')) (hj' : r'.isJump = true) {b : S12.Address} (R : RimOK p ω h m S b)
    (hu : Under b r'.address) : Off p ω h m S r'.address i' := by
  refine off_old E N W hj' .start (jump_pos E W.get rfl hj') ?_
  filter_upwards [(R.down E hu W.get W.cen W.fre .refl).live] with j ⟨c, h1, _, h2⟩
  exact ⟨_, P874.requestState_zero h1, h2⟩

/-- After a jump of the same caller. -/
theorem off_later (E : Env p ω h m) (N : New p ω h m) {i0 : ℕ} {r0 : MosaicRequest} (hi : (mosaicRequests h)[i0]? = some r0) (hj : r0.isJump = true)
    (W : Eater p ω h m i' r' (.beforeJump i')) (hj' : r'.isJump = true) (e : r'.address = r0.address)
    (A : ∀ᶠ j in atTop, AtS p ω h m r0.address (.afterJump i0) j fun z => OldBoundary (Lb (S j)) z.disk)
    (hl : ∀ᶠ j in atTop, stp p ω h m r0.address (.beforeJump i0) j + 1 ≤ stp p ω h m r'.address (.beforeJump i') j) : Off p ω h m S r'.address i' := by
  have V := jump_vl E hi hj
  have hn : ∀ᶠ j in atTop, stp p ω h m r'.address (.beforeJump i') j ≠ stp p ω h m r0.address (.beforeJump i0) j + 1 := by
    have hN := jump_named E hi hj
    rcases order (typ_of E.set) hN (u := .last i0) (w := .first i') ⟨r0, hi, rfl, .inr (.inl hj)⟩ ⟨r', W.get, e, .inr (.inl hj')⟩ with k | k | k
    all_goals have k' := k.and (V.and W.first)
    · filter_upwards [k'] with j ⟨a, b, c⟩
      rw [c]; rw [b.2.1, vl, P1514.val, firstAt_eq W.get] at a; omega
    · refine (not_next E W.get e hj' hi rfl hj ?_).elim
      filter_upwards [k'] with j ⟨a, b, c⟩
      rw [← e, c, e]; rw [b.2.1, vl, P1514.val, firstAt_eq W.get] at a; omega
    · filter_upwards [k'] with j ⟨a, b, c⟩
      rw [c]; rw [b.2.1, vl, P1514.val, firstAt_eq W.get] at a; omega
  refine off_old E N W hj' (e ▸ .after hi rfl hj) (t := .afterJump i0) ?_ ?_
  · filter_upwards [hl, hn, V] with j a b c
    have : stp p ω h m r'.address (.afterJump i0) j = stp p ω h m r0.address (.afterJump i0) j := by rw [e]
    omega
  · rw [e]; exact A

/-- **Labels on the rim of a root.** -/
theorem root_off (E : Env p ω h m) (N : New p ω h m) (W : Eater p ω h m i' r' (.beforeJump i')) (hj' : r'.isJump = true) (hn : n = [] ∨ n = [0]) (R : RimOK p ω h m S n)
    (hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (S j), v ∈ rimB (p.finite j ω) n) : Off p ω h m S r'.address i' := by
  have hN : Named (mosaicRequests h) n := hn.elim .inl fun h => .inr (.inl h)
  by_cases hu : Under n r'.address
  · exact off_rim E N W hj' R hu
  refine off_of W ?_
  filter_upwards [hs, sit_ev (typ_of E.set), E.adm, trace_pos E hN, trace_pos E W.named] with j h1 S hA ⟨c, h2, h3⟩ ⟨c', h4, _⟩ y hy v hv hm
  have h5 := h1 v hv
  rw [rimB_eq h2] at h5
  obtain ⟨d, hd, e⟩ := mem_name h2 (P874.requestState_zero h2) h5
  obtain ⟨d', hd', e'⟩ := mem_name h4 hy hm
  obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
  rcases nest S (births_of S (adm_of hA).unique) hN W.named with k | ⟨s, k⟩ | ⟨s, k⟩ | k
  · exact hu (k ▸ .refl)
  · exact hu (.head ⟨s, rfl⟩ k)
  · have := k.length.1
    rw [P873.child_length] at this
    rcases hn with rfl | rfl
    · simp at this
    · have hl := k.length
      simp only [List.length_cons, List.length_nil] at this
      have h0 : r'.address = [] := List.length_eq_zero_iff.1 (by omega)
      rw [h0] at hd'
      exact Set.disjoint_left.mp (roots_disjoint S) hd' hd
  · exact Set.disjoint_left.mp k hd hd'

section jump
variable (E : Env p ω h m) {i0 : ℕ} {r0 : MosaicRequest} (hi : (mosaicRequests h)[i0]? = some r0) (hj : r0.isJump = true)
include E hi hj

/-- **Labels which are new after a designated jump and on the boundary of the survivor.** -/
theorem outer_off (N : New p ω h m) (W : Eater p ω h m i' r' (.beforeJump i')) (hj' : r'.isJump = true) (A : Anch p ω h m S r0.address (.afterJump i0))
    (mem : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) r0.address = some c ∧
      mosaicState (p.finite j ω) r0.address (stp p ω h m r0.address (.beforeJump i0) j) = some z ∧
      mosaicState (p.finite j ω) r0.address (stp p ω h m r0.address (.afterJump i0) j) = some w ∧
      stp p ω h m r0.address (.afterJump i0) j = stp p ω h m r0.address (.beforeJump i0) j + 1 ∧
      ∀ v ∈ Lb (S j), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary) : Off p ω h m S r'.address i' := by
  have T := typ_of E.set
  have hn := jump_named E hi hj
  have w0 : IsLab (mosaicRequests h) r0.address (.last i0) := ⟨r0, hi, rfl, .inr (.inl hj)⟩
  have V := jump_vl E hi hj
  by_cases e1 : r'.address = r0.address
  · rcases order T hn (u := .last i0) (w := .first i') w0 ⟨r', e1 ▸ W.work⟩ with k | k | k
    rotate_right
    · refine off_of W ?_
      filter_upwards [mem, k, W.first, sit_ev T, V] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 h7 S ⟨_, v2, v3⟩ y hy v hv hm
      refine (h5 v hv).2 (none_above S W.named h1 h2 h3 (by omega) hy (.inl ⟨e1, ?_⟩) (h5 v hv).1 hm)
      rw [h7]
      rw [v2, vl, P1514.val, firstAt_eq W.get] at h6
      omega
    all_goals
      have ev : ∀ᶠ j in atTop, stp p ω h m r0.address (.beforeJump i0) j + 1 ≤ stp p ω h m r'.address (.beforeJump i') j := by
        filter_upwards [k, W.first, V] with j a b c
        rw [c.2.1, vl, P1514.val, firstAt_eq W.get, ← b] at a; omega
      exact off_later E N hi hj W hj' e1 A.old ev
  by_cases e2 : ∃ s, Under (P873.child r0.address s) r'.address
  · obtain ⟨s, hu⟩ := e2
    have hoc : Occurs (mosaicRequests h) (P873.child r0.address s) := (occurs_of W.get W.cen).up hu
    refine off_rim E N W hj' (b := P873.child r0.address s) ?_ hu
    rcases order T hn (u := .last i0) (w := .birth s) w0 hoc with k | k | k
    · exact A.kid E W.get W.cen W.fre hu (.inl (by filter_upwards [k, V] with j a b; change _ < birthStep _ _ _ at a; omega))
    · exact A.kid E W.get W.cen W.fre hu (.inr (by filter_upwards [k, V] with j a b; change _ = birthStep _ _ _ at a; omega))
    · refine .none ?_
      filter_upwards [mem, k, trace_pos E (named_of_occurs hoc), V] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 ⟨c', h7, h8⟩ h9
      refine ⟨c', h7, h8, fun d hd hm => ?_⟩
      obtain ⟨e, c1, -, -, -, k1, k2, -⟩ := birth_data h7
      rw [← nameDarts_eq h7, k1] at hd
      obtain ⟨d', hd', h10⟩ := slot_of (h5 _ hm).1
      obtain rfl := P656.sideNumber_injective h10
      change birthStep _ _ _ < _ at h6
      exact Set.disjoint_left.mp (at_st h1 (by omega)) (k2 hd) ⟨w, h3, hd'⟩
  · refine off_of W ?_
    filter_upwards [mem, sit_ev T, E.adm, trace_pos E W.named] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ S hA ⟨c', h6, _⟩ y hy v hv hm
    rcases nest S (births_of S (adm_of hA).unique) hn W.named with k | k | k | k
    · exact e1 k.symm
    · exact e2 k
    · exact (h5 v hv).2 (none_above S W.named h1 h2 h3 (by omega) hy (.inr k) (h5 v hv).1 hm)
    · obtain ⟨d, hd, e⟩ := mem_name h1 h3 (h5 v hv).1
      obtain ⟨d', hd', e'⟩ := mem_name h6 hy hm
      obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
      exact Set.disjoint_left.mp k hd hd'

/-- **Labels on the rim of the inside of a designated ring.** -/
theorem inner_off (N : New p ω h m) (W : Eater p ω h m i' r' (.beforeJump i')) (hj' : r'.isJump = true)
    (R : ∀ n', Named (mosaicRequests h) n' → (∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m r0.address n' i0 z e) → RimOK p ω h m S n')
    (mem : ∀ᶠ j in atTop, ∃ c z e, mosaicCaller (p.finite j ω) r0.address = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m r0.address i0 z e ∧
      ∀ v ∈ Lb (S j), v ∉ z.disk.boundary ∧ ∃ d ∈ range e.child.dart, sideNumber d = v) : Off p ω h m S r'.address i' := by
  have T := typ_of E.set
  have hn := jump_named E hi hj
  have w0 : IsLab (mosaicRequests h) r0.address (.first i0) := ⟨r0, hi, rfl, .inr (.inl hj)⟩
  have V := jump_vl E hi hj
  -- the labels are taken off by the jump
  have off : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) r0.address = some c ∧
      mosaicState (p.finite j ω) r0.address (stp p ω h m r0.address (.beforeJump i0) j) = some z ∧
      ∀ v ∈ Lb (S j), v ∉ z.disk.boundary ∧ ∃ d ∈ range z.disk.dart, d ∈ At (p.finite j ω) r0.address (stp p ω h m r0.address (.beforeJump i0) j) ∧ sideNumber d = v := by
    filter_upwards [mem] with j ⟨c, z, e, h1, h2, h3⟩
    refine ⟨c, z, h1, h2.1, fun v hv => ⟨(h3 v hv).1, ?_⟩⟩
    obtain ⟨d, h4, h5⟩ := (h3 v hv).2
    have h6 := child_at h1 h2.2 h4
    obtain ⟨z', e', h7, -, h8, -⟩ := id h6
    cases h2.1.symm.trans h7
    exact ⟨d, h8, h6, h5⟩
  by_cases e2 : ∃ s, Under (P873.child r0.address s) r'.address
  · obtain ⟨s, hu⟩ := e2
    have hoc : Occurs (mosaicRequests h) (P873.child r0.address s) := (occurs_of W.get W.cen).up hu
    refine off_rim E N W hj' (b := P873.child r0.address s) ?_ hu
    have far : (∀ᶠ j in atTop, stp p ω h m r0.address (.beforeJump i0) j ≠ birthStep (p.finite j ω) r0.address s) → RimOK p ω h m S (P873.child r0.address s) := by
      intro k
      refine .none ?_
      filter_upwards [off, k, trace_pos E (named_of_occurs hoc)] with j ⟨c, z, h1, h2, h3⟩ h6 ⟨c', h7, h8⟩
      refine ⟨c', h7, h8, fun d hd hm => ?_⟩
      obtain ⟨e, c1, -, -, -, k1, k2, -⟩ := birth_data h7
      rw [← nameDarts_eq h7, k1] at hd
      obtain ⟨-, d', -, h9, h10⟩ := h3 _ hm
      obtain rfl := P656.sideNumber_injective h10
      exact Set.disjoint_left.mp (at_disj h1 h6) h9 (k2 hd)
    rcases order T hn (u := .first i0) (w := .birth s) w0 hoc with k | k | k
    · exact far (by filter_upwards [k, V] with j a b; change _ < birthStep _ _ _ at a; omega)
    · refine R _ (named_of_occurs hoc) ?_
      filter_upwards [k, V, trace_pos E (named_of_occurs hoc)] with j a b ⟨d, hd, _⟩
      change _ = birthStep _ _ _ at a
      have h1 : stp p ω h m r0.address (.beforeJump i0) j = birthStep (p.finite j ω) r0.address s := by omega
      obtain ⟨c, e, h2, h3, rfl⟩ := birth_full hd
      obtain ⟨z, hz, -⟩ := step_data h2 h3
      exact ⟨z, e, ⟨by rw [← h1] at hz; exact hz, by rw [← h1] at h3; exact h3⟩, c, h2, hd⟩
    · exact far (by filter_upwards [k, V] with j a b; change birthStep _ _ _ < _ at a; omega)
  · refine off_of W ?_
    filter_upwards [off, sit_ev T, E.adm] with j ⟨c, z, h1, h2, h3⟩ S hA y hy v hv hm
    obtain ⟨h4, d, h5, h6, rfl⟩ := h3 v hv
    rcases new_seen S (births_of S (adm_of hA).unique) hn W.named h2 h5 h4 hy hm with ⟨k, h7⟩ | k
    · obtain ⟨d', h8, h9⟩ := slot_of hm
      obtain rfl := P656.sideNumber_injective h9
      rw [k] at hy h7
      exact Set.disjoint_left.mp (at_st h1 h7) h6 ⟨y, hy, h8⟩
    · exact e2 k
end jump

end CriticalFK.P2261
