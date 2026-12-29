import CriticalFK.P1345Down

/-! P1345: the labels of a creating interface seen from every caller on which a piece works: no common label, or a cover.
The case distinctions are those of `P1647.seen_by` and of `P1648Reach`. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1345
open I01 S08 P881 P799 P961 P965 P1645 P1647 P1514
open P873 (IsCentral)
open P872 (step_data)
open P865 (Under Occurs firstAt_eq adm_of nameDarts_eq)
open P872 (At at_st at_disj child_at)
open P1648 (Eater rimB rimB_eq new_seen)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks}
  {δ : IntVec c.key.schema.chunks} {y : IntVec c.key.schema.first.length} {n n' : S12.Address} {S : ℕ → List (ℕ × ℕ)} {B : ℤ}

/-- What a working piece sees at its first state: nothing, a cover of the rim of its caller (and of the slots, if the caller is active),
or a cover of the slots at a positive time. -/
def SeenC (p : PrimaryData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) (δ : IntVec c.key.schema.chunks)
    (y : IntVec c.key.schema.first.length) (B : ℤ) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop :=
  Apart p z.1 c.key.requests z.2 S n t ∨ (RimC p c z δ y B S n ∧ (Active c n → AnchC p c z δ y B S n t)) ∨
    ((∀ᶠ j in atTop, 0 < stp p z.1 c.key.requests z.2 n t j) ∧ AnchC p c z δ y B S n t)

variable {i' : ℕ} {r' : MosaicRequest} {t' : MosaicTime}

theorem of_rimC (H : Ctx p c z δ y) (W : Eater p z.1 c.key.requests z.2 i' r' t') {b : S12.Address} (R : RimC p c z δ y B S b)
    (hu : Under b r'.address) : SeenC p c z δ y B S r'.address t' := by
  have R' := R.down H hu W.get W.cen W.fre .refl
  refine .inr (.inl ⟨R', fun hn => (R'.anch H hn).move W.cut W.live ?_⟩)
  rcases order (typ_of H.env.set) W.named (u := .zero) (w := .first i') trivial ⟨r', W.work⟩ with k | k | k
  · exact .inl (by filter_upwards [k, W.first] with j a b; rw [b]; rwa [vl, vl, P1514.val, P1514.val, firstAt_eq W.get] at a)
  · exact .inr (by filter_upwards [k, W.first] with j a b; rw [b]; rwa [vl, vl, P1514.val, P1514.val, firstAt_eq W.get] at a)
  · obtain ⟨j, hj⟩ := k.exists; exact (Nat.not_lt_zero _ hj).elim

/-- **Labels on the rim of a root.** -/
theorem root_seenC (H : Ctx p c z δ y) (W : Eater p z.1 c.key.requests z.2 i' r' t') (hn : n = [] ∨ n = [0]) (R : RimC p c z δ y B S n)
    (hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (S j), v ∈ rimB (p.finite j z.1) n) : SeenC p c z δ y B S r'.address t' := by
  have E := H.env
  have hN : Named (mosaicRequests c.key.requests) n := hn.elim .inl fun h => .inr (.inl h)
  by_cases hu : Under n r'.address
  · exact of_rimC H W R hu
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

/-- **Labels which a piece creates on the boundary of its caller**: new at the time t (the listed step u), compared with the step l. -/
theorem own_seenC (H : Ctx p c z δ y) (W : Eater p z.1 c.key.requests z.2 i' r' t') (hn : Named (mosaicRequests c.key.requests) n)
    {t : MosaicTime} {u : Lab} (w0 : IsLab (mosaicRequests c.key.requests) n u) (A : AnchC p c z δ y B S n t) {l : ℕ → ℕ}
    (V : ∀ᶠ j in atTop, vl p z.1 c.key.requests z.2 n u j = stp p z.1 c.key.requests z.2 n t j)
    (mem : ∀ᶠ j in atTop, ∃ d x w, mosaicCaller (p.finite j z.1) n = some d ∧ mosaicState (p.finite j z.1) n (l j) = some x ∧
      mosaicState (p.finite j z.1) n (stp p z.1 c.key.requests z.2 n t j) = some w ∧ l j < stp p z.1 c.key.requests z.2 n t j ∧
      ∀ v ∈ Lb (S j), v ∈ w.disk.boundary ∧ v ∉ x.disk.boundary)
    (early : r'.address = n → (∀ᶠ j in atTop, vl p z.1 c.key.requests z.2 n (.first i') j < vl p z.1 c.key.requests z.2 n u j) →
      ∀ᶠ j in atTop, stp p z.1 c.key.requests z.2 n t' j ≤ l j) : SeenC p c z δ y B S r'.address t' := by
  have E := H.env
  have T := typ_of E.set
  by_cases e1 : r'.address = n
  · rcases order T hn (u := u) (w := .first i') w0 ⟨r', e1 ▸ W.work⟩ with k | k | k
    rotate_right
    · refine .inl ?_
      filter_upwards [mem, early e1 k, sit_ev T] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 S y hy v hv hm
      refine (h5 v hv).2 (none_above S W.named h1 h2 h3 h4.le hy (.inl ⟨e1, ?_⟩) (h5 v hv).1 hm)
      rw [e1]; exact h6
    all_goals
      refine .inr (.inr ?_)
      have ev : ∀ᶠ j in atTop, vl p z.1 c.key.requests z.2 n (.first i') j = stp p z.1 c.key.requests z.2 r'.address t' j := W.first.mono fun j hj => by
        rw [vl, P1514.val, firstAt_eq W.get, hj]
      have hc' := W.cut
      have hl' := W.live
      rw [e1] at ev hc' hl' ⊢
      refine ⟨by filter_upwards [k, ev, V, mem] with j a b c ⟨_, _, _, _, _, _, d, _⟩; omega, A.move hc' hl' ?_⟩
      first
      | exact .inl (by filter_upwards [k, ev, V] with j a b c; omega)
      | exact .inr (by filter_upwards [k, ev, V] with j a b c; omega)
  by_cases e2 : ∃ s, Under (P873.child n s) r'.address
  · obtain ⟨s, hu⟩ := e2
    have hoc : Occurs (mosaicRequests c.key.requests) (P873.child n s) := (occurs_of W.get W.cen).up hu
    refine of_rimC H W (b := P873.child n s) ?_ hu
    rcases order T hn (u := u) (w := .birth s) w0 hoc with k | k | k
    · exact A.kid H W.get W.cen W.fre hu (.inl (by filter_upwards [k, V] with j a b; change _ < birthStep _ _ _ at a; omega))
    · exact A.kid H W.get W.cen W.fre hu (.inr (by filter_upwards [k, V] with j a b; change _ = birthStep _ _ _ at a; omega))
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
    · exact (h5 v hv).2 (none_above S W.named h1 h2 h3 h4.le hy (.inr k) (h5 v hv).1 hm)
    · obtain ⟨d, hd, e⟩ := mem_name h1 h3 (h5 v hv).1
      obtain ⟨d', hd', e'⟩ := mem_name h6 hy hm
      obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
      exact Set.disjoint_left.mp k hd hd'

/-- **Labels on the rim of the inside of a designated ring.** -/
theorem inner_seenC (H : Ctx p c z δ y) {i0 : ℕ} {r0 : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i0]? = some r0) (hj : r0.isJump = true)
    (W : Eater p z.1 c.key.requests z.2 i' r' t')
    (R : ∀ n', Named (mosaicRequests c.key.requests) n' → (∀ᶠ j in atTop, ∃ w e, BornAt (p.finite j z.1) (p.scale j) c.key.requests z.2 r0.address n' i0 w e) →
      RimC p c z δ y B S n')
    (mem : ∀ᶠ j in atTop, ∃ d w e, mosaicCaller (p.finite j z.1) r0.address = some d ∧ jumpAt (p.finite j z.1) (p.scale j) c.key.requests z.2 r0.address i0 w e ∧
      ∀ v ∈ Lb (S j), v ∉ w.disk.boundary ∧ ∃ d ∈ range e.child.dart, sideNumber d = v) : SeenC p c z δ y B S r'.address t' := by
  have E := H.env
  have T := typ_of E.set
  have hn := P1648.jump_named E hi hj
  have w0 : IsLab (mosaicRequests c.key.requests) r0.address (.first i0) := ⟨r0, hi, rfl, .inr (.inl hj)⟩
  have V := P1648.jump_vl E hi hj
  have off : ∀ᶠ j in atTop, ∃ c' w, mosaicCaller (p.finite j z.1) r0.address = some c' ∧
      mosaicState (p.finite j z.1) r0.address (stp p z.1 c.key.requests z.2 r0.address (.beforeJump i0) j) = some w ∧
      ∀ v ∈ Lb (S j), v ∉ w.disk.boundary ∧ ∃ d ∈ range w.disk.dart,
        d ∈ At (p.finite j z.1) r0.address (stp p z.1 c.key.requests z.2 r0.address (.beforeJump i0) j) ∧ sideNumber d = v := by
    filter_upwards [mem] with j ⟨c, z, e, h1, h2, h3⟩
    refine ⟨c, z, h1, h2.1, fun v hv => ⟨(h3 v hv).1, ?_⟩⟩
    obtain ⟨d, h4, h5⟩ := (h3 v hv).2
    have h6 := child_at h1 h2.2 h4
    obtain ⟨z', e', h7, -, h8, -⟩ := id h6
    cases h2.1.symm.trans h7
    exact ⟨d, h8, h6, h5⟩
  by_cases e2 : ∃ s, Under (P873.child r0.address s) r'.address
  · obtain ⟨s, hu⟩ := e2
    have hoc : Occurs (mosaicRequests c.key.requests) (P873.child r0.address s) := (occurs_of W.get W.cen).up hu
    refine of_rimC H W (b := P873.child r0.address s) ?_ hu
    have far : (∀ᶠ j in atTop, stp p z.1 c.key.requests z.2 r0.address (.beforeJump i0) j ≠ birthStep (p.finite j z.1) r0.address s) →
        RimC p c z δ y B S (P873.child r0.address s) := by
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
      have h1 : stp p z.1 c.key.requests z.2 r0.address (.beforeJump i0) j = birthStep (p.finite j z.1) r0.address s := by omega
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

end CriticalFK.P1345
