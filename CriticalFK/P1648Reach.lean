import CriticalFK.P1648Source

/-! P1648: labels created by a ring slice, seen from every caller on which a piece works: anchored at arcs, or no common label.
The conclusion has the form of `P1647.seen_by`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1648
open I01 S08 P799 P965 P1645 P872 P865 P1514 P1647
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ}

/-- What a working piece sees: nothing, or arcs at its first state (then its caller has begun to work, or the rim has arcs). -/
def SeenBy (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop :=
  (∀ᶠ j in atTop, ∀ y, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some y → ∀ v ∈ Lb (S j), v ∉ y.disk.boundary) ∨
    (Anch p ω h m S n t ∧ ((∀ᶠ j in atTop, 0 < stp p ω h m n t j) ∨ RimOK p ω h m S n))

/-- A piece which works at the caller `r'.address` from the cut `t'` on. -/
structure Eater (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (i' : ℕ) (r' : MosaicRequest) (t' : MosaicTime) : Prop where
  get : (mosaicRequests h)[i']? = some r'
  cen : ¬ IsCentral r'
  fre : ∀ a, r' ≠ .fresh a
  work : Works (mosaicRequests h) r'.address i' r'
  first : ∀ᶠ j in atTop, stp p ω h m r'.address t' j = (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').first
  cut : IsCut h r'.address t'
  live : Live p ω h m r'.address t'

variable {S : ℕ → List (ℕ × ℕ)} {i' : ℕ} {r' : MosaicRequest} {t' : MosaicTime}

theorem Eater.named (W : Eater p ω h m i' r' t') : Named (mosaicRequests h) r'.address := named_of_occurs (occurs_of W.get W.cen)

/-- From the rim of a caller at or above the piece. -/
theorem of_rim (E : Env p ω h m) (W : Eater p ω h m i' r' t') {b : S12.Address} (R : RimOK p ω h m S b) (hu : Under b r'.address) :
    SeenBy p ω h m S r'.address t' := by
  have R' := R.down E hu W.get W.cen W.fre .refl
  refine .inr ⟨(R'.anch E.set).move E.set W.cut W.live (fun s => E.tops _ _ _ s .start W.cut) ?_, .inr R'⟩
  rcases order (typ_of E.set) W.named (u := .zero) (w := .first i') trivial ⟨r', W.work⟩ with k | k | k
  · exact .inl (by filter_upwards [k, W.first] with j a b; rw [b]; rwa [vl, vl, P1514.val, P1514.val, firstAt_eq W.get] at a)
  · exact .inr (by filter_upwards [k, W.first] with j a b; rw [b]; rwa [vl, vl, P1514.val, P1514.val, firstAt_eq W.get] at a)
  · obtain ⟨j, hj⟩ := k.exists; exact (Nat.not_lt_zero _ hj).elim

/-- **Labels on the rim of a root.** -/
theorem root_seen (E : Env p ω h m) (W : Eater p ω h m i' r' t') (hn : n = [] ∨ n = [0]) (R : RimOK p ω h m S n)
    (hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (S j), v ∈ rimB (p.finite j ω) n) : SeenBy p ω h m S r'.address t' := by
  have hN : Named (mosaicRequests h) n := hn.elim .inl fun h => .inr (.inl h)
  by_cases hu : Under n r'.address
  · exact of_rim E W R hu
  refine .inl ?_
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

theorem jump_named : Named (mosaicRequests h) r0.address :=
  named_of_occurs (occurs_of hi (by rintro ⟨_, _, rfl⟩; cases hj))

/-- The listed step of a designated jump. -/
theorem jump_vl : ∀ᶠ j in atTop, vl p ω h m r0.address (.first i0) j = stp p ω h m r0.address (.beforeJump i0) j ∧
    vl p ω h m r0.address (.last i0) j = stp p ω h m r0.address (.beforeJump i0) j + 1 ∧
    stp p ω h m r0.address (.afterJump i0) j = stp p ω h m r0.address (.beforeJump i0) j + 1 := by
  filter_upwards [E.set.legal.at hi] with j hv
  obtain ⟨h1, h2⟩ := jump_first hj hi hv
  simp [vl, stp, P1514.val, firstAt_eq hi, lastAt_eq hi, requestStep, h1, h2]

/-- **Labels which are new after a designated jump and on the boundary of the survivor.** -/
theorem outer_seen (W : Eater p ω h m i' r' t') (A : Anch p ω h m S r0.address (.afterJump i0))
    (mem : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) r0.address = some c ∧
      mosaicState (p.finite j ω) r0.address (stp p ω h m r0.address (.beforeJump i0) j) = some z ∧
      mosaicState (p.finite j ω) r0.address (stp p ω h m r0.address (.afterJump i0) j) = some w ∧
      stp p ω h m r0.address (.afterJump i0) j = stp p ω h m r0.address (.beforeJump i0) j + 1 ∧
      ∀ v ∈ Lb (S j), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary) : SeenBy p ω h m S r'.address t' := by
  have T := typ_of E.set
  have hn := jump_named E hi hj
  have w0 : IsLab (mosaicRequests h) r0.address (.last i0) := ⟨r0, hi, rfl, .inr (.inl hj)⟩
  have V := jump_vl E hi hj
  by_cases e1 : r'.address = r0.address
  · rcases order T hn (u := .last i0) (w := .first i') w0 ⟨r', e1 ▸ W.work⟩ with k | k | k
    rotate_right
    · refine .inl ?_
      filter_upwards [mem, k, W.first, sit_ev T, V] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 h7 S ⟨_, v2, v3⟩ y hy v hv hm
      refine (h5 v hv).2 (none_above S W.named h1 h2 h3 (by omega) hy (.inl ⟨e1, ?_⟩) (h5 v hv).1 hm)
      rw [h7]
      rw [v2, vl, P1514.val, firstAt_eq W.get] at h6
      omega
    all_goals
      refine .inr ?_
      have ev : ∀ᶠ j in atTop, vl p ω h m r0.address (.first i') j = stp p ω h m r'.address t' j := W.first.mono fun j hj => by
        rw [vl, P1514.val, firstAt_eq W.get, hj]
      have hc' := W.cut
      have hl' := W.live
      rw [e1] at ev hc' hl' ⊢
      refine ⟨A.move E.set hc' hl' (fun s => E.tops _ _ _ s A.cut hc') ?_, .inl ?_⟩
      · first
        | exact .inl (by filter_upwards [k, ev, V] with j a b c; omega)
        | exact .inr (by filter_upwards [k, ev, V] with j a b c; omega)
      · filter_upwards [k, ev, V] with j a b c; omega
  by_cases e2 : ∃ s, Under (P873.child r0.address s) r'.address
  · obtain ⟨s, hu⟩ := e2
    have hoc : Occurs (mosaicRequests h) (P873.child r0.address s) := (occurs_of W.get W.cen).up hu
    refine of_rim E W (b := P873.child r0.address s) ?_ hu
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
  · refine .inl ?_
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
theorem inner_seen (W : Eater p ω h m i' r' t')
    (R : ∀ n', Named (mosaicRequests h) n' → (∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m r0.address n' i0 z e) → RimOK p ω h m S n')
    (mem : ∀ᶠ j in atTop, ∃ c z e, mosaicCaller (p.finite j ω) r0.address = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m r0.address i0 z e ∧
      ∀ v ∈ Lb (S j), v ∉ z.disk.boundary ∧ ∃ d ∈ range e.child.dart, sideNumber d = v) : SeenBy p ω h m S r'.address t' := by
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
    refine of_rim E W (b := P873.child r0.address s) ?_ hu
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
  · refine .inl ?_
    filter_upwards [off, sit_ev T, E.adm] with j ⟨c, z, h1, h2, h3⟩ S hA y hy v hv hm
    obtain ⟨h4, d, h5, h6, rfl⟩ := h3 v hv
    rcases new_seen S (births_of S (adm_of hA).unique) hn W.named h2 h5 h4 hy hm with ⟨k, h7⟩ | k
    · obtain ⟨d', h8, h9⟩ := slot_of hm
      obtain rfl := P656.sideNumber_injective h9
      rw [k] at hy h7
      exact Set.disjoint_left.mp (at_st h1 h7) h6 ⟨y, hy, h8⟩
    · exact e2 k
end jump

end CriticalFK.P1648
