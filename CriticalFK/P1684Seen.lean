import CriticalFK.P1684Target
import CriticalFK.P1648Reach

/-! P1684: the labels of a creating interface seen from every caller on which a piece works: no common label, or long runs, and the target is
common only with many slots beside it. The case distinctions are those of `P1338Seen`; the target is added. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1684
open P1338
open I01 S08 P799 P965 P1645 P1647 P1514
open P873 (IsCentral)
open P872 (step_data)
open P865 (Under Occurs firstAt_eq adm_of nameDarts_eq)
open P872 (At at_st at_disj child_at)
open P1648 (Eater rimB rimB_eq new_seen)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- The target is not common, or many slots beside it on the left side are. -/
def TSide (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop :=
  (∀ᶠ j in atTop, AtS p ω h m n t j fun z => z.frame.target ∉ Lb (S j)) ∨
    ∀ N : ℕ, ∀ᶠ j in atTop, AtS p ω h m n t j fun z => ∀ q < N, ∃ d, Rel z.frame.left (S j) (q : ℕ) d

/-- What a working piece sees at its first state: nothing, or runs on the slots (then its caller has begun to work, or there are runs on its rim). -/
def SeenT (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop :=
  Apart p ω h m S n t ∨ (FatS p ω h m S n t ∧ ((∀ᶠ j in atTop, 0 < stp p ω h m n t j) ∨ FatR p ω h m S n) ∧ TSide p ω h m S n t)

variable {i' : ℕ} {r' : MosaicRequest} {t' : MosaicTime}

theorem of_rimT (G : P1338.Good p ω h m) (W : Eater p ω h m i' r' t') {b : S12.Address} (R : FatR p ω h m S b)
    (hu : Under b r'.address) : SeenT p ω h m S r'.address t' := by
  have R' := R.down G hu W.get W.cen W.fre .refl
  refine .inr ⟨(R'.start G W.named).move G.env W.cut W.live ?_, .inr R', target_side G R' W.named W.cut W.live⟩
  rcases order (typ_of G.env.set) W.named (u := .zero) (w := .first i') trivial ⟨r', W.work⟩ with k | k | k
  · exact .inl (by filter_upwards [k, W.first] with j a b; rw [b]; rwa [vl, vl, P1514.val, P1514.val, firstAt_eq W.get] at a)
  · exact .inr (by filter_upwards [k, W.first] with j a b; rw [b]; rwa [vl, vl, P1514.val, P1514.val, firstAt_eq W.get] at a)
  · obtain ⟨j, hj⟩ := k.exists; exact (Nat.not_lt_zero _ hj).elim

/-- **Labels on the rim of a root.** -/
theorem root_seenT (G : P1338.Good p ω h m) (W : Eater p ω h m i' r' t') (hn : n = [] ∨ n = [0]) (R : FatR p ω h m S n)
    (hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (S j), v ∈ rimB (p.finite j ω) n) : SeenT p ω h m S r'.address t' := by
  have E := G.env
  have hN : Named (mosaicRequests h) n := hn.elim .inl fun h => .inr (.inl h)
  by_cases hu : Under n r'.address
  · exact of_rimT G W R hu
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
theorem own_seenT (G : P1338.Good p ω h m) (W : Eater p ω h m i' r' t') (hn : Named (mosaicRequests h) n)
    {t : MosaicTime} {u : Lab} (w0 : IsLab (mosaicRequests h) n u) (A : FatS p ω h m S n t) {l : ℕ → ℕ}
    (V : ∀ᶠ j in atTop, vl p ω h m n u j = stp p ω h m n t j)
    (mem : ∀ᶠ j in atTop, ∃ d x w, mosaicCaller (p.finite j ω) n = some d ∧ mosaicState (p.finite j ω) n (l j) = some x ∧
      mosaicState (p.finite j ω) n (stp p ω h m n t j) = some w ∧ l j < stp p ω h m n t j ∧
      ∀ v ∈ Lb (S j), v ∈ w.disk.boundary ∧ v ∉ x.disk.boundary)
    (early : r'.address = n → (∀ᶠ j in atTop, vl p ω h m n (.first i') j < vl p ω h m n u j) →
      ∀ᶠ j in atTop, stp p ω h m n t' j ≤ l j) : SeenT p ω h m S r'.address t' := by
  have E := G.env
  have T := typ_of E.set
  by_cases e1 : r'.address = n
  · rcases order T hn (u := u) (w := .first i') w0 ⟨r', e1 ▸ W.work⟩ with k | k | k
    rotate_right
    · refine .inl ?_
      filter_upwards [mem, early e1 k, sit_ev T] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 S y hy v hv hm
      refine (h5 v hv).2 (none_above S W.named h1 h2 h3 h4.le hy (.inl ⟨e1, ?_⟩) (h5 v hv).1 hm)
      rw [e1]; exact h6
    all_goals
      refine .inr ?_
      have ev : ∀ᶠ j in atTop, vl p ω h m n (.first i') j = stp p ω h m r'.address t' j := W.first.mono fun j hj => by
        rw [vl, P1514.val, firstAt_eq W.get, hj]
      have hc' := W.cut
      have hl' := W.live
      rw [e1] at ev hc' hl' ⊢
      refine ⟨A.move E hc' hl' ?_, .inl (by filter_upwards [k, ev, V, mem] with j a b c ⟨_, _, _, _, _, _, d, _⟩; omega), .inl ?_⟩
      rotate_left
      · filter_upwards [hl', mem] with j ⟨c1, y, g1, g2, g3⟩ ⟨c, z, w, h1, h2, h3, h4, h5⟩
        refine ⟨y, g3, fun hm => (h5 _ hm).2 ?_⟩
        cases g1.symm.trans h1
        rw [target_later h1 h2 g3]
        exact (mem_boundary (valid_state h1 g2 h2)).2 (.inr (.inl rfl))
      first
      | exact .inl (by filter_upwards [k, ev, V] with j a b c; omega)
      | exact .inr (by filter_upwards [k, ev, V] with j a b c; omega)
  by_cases e2 : ∃ s, Under (P873.child n s) r'.address
  · obtain ⟨s, hu⟩ := e2
    have hoc : Occurs (mosaicRequests h) (P873.child n s) := (occurs_of W.get W.cen).up hu
    refine of_rimT G W (b := P873.child n s) ?_ hu
    rcases order T hn (u := u) (w := .birth s) w0 hoc with k | k | k
    · exact A.kid G W.get W.cen W.fre hu (.inl (by filter_upwards [k, V] with j a b; change _ < birthStep _ _ _ at a; omega))
    · exact A.kid G W.get W.cen W.fre hu (.inr (by filter_upwards [k, V] with j a b; change _ = birthStep _ _ _ at a; omega))
    · refine .none (.of ?_)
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
theorem inner_seenT (G : P1338.Good p ω h m) {i0 : ℕ} {r0 : MosaicRequest} (hi : (mosaicRequests h)[i0]? = some r0) (hj : r0.isJump = true)
    (W : Eater p ω h m i' r' t')
    (R : ∀ n', Named (mosaicRequests h) n' → (∀ᶠ j in atTop, ∃ w e, BornAt (p.finite j ω) (p.scale j) h m r0.address n' i0 w e) →
      FatR p ω h m S n')
    (mem : ∀ᶠ j in atTop, ∃ d w e, mosaicCaller (p.finite j ω) r0.address = some d ∧ jumpAt (p.finite j ω) (p.scale j) h m r0.address i0 w e ∧
      ∀ v ∈ Lb (S j), v ∉ w.disk.boundary ∧ ∃ d ∈ range e.child.dart, sideNumber d = v) : SeenT p ω h m S r'.address t' := by
  have E := G.env
  have T := typ_of E.set
  have hn := P1648.jump_named E hi hj
  have w0 : IsLab (mosaicRequests h) r0.address (.first i0) := ⟨r0, hi, rfl, .inr (.inl hj)⟩
  have V := P1648.jump_vl E hi hj
  have off : ∀ᶠ j in atTop, ∃ c' w, mosaicCaller (p.finite j ω) r0.address = some c' ∧
      mosaicState (p.finite j ω) r0.address (stp p ω h m r0.address (.beforeJump i0) j) = some w ∧
      ∀ v ∈ Lb (S j), v ∉ w.disk.boundary ∧ ∃ d ∈ range w.disk.dart,
        d ∈ At (p.finite j ω) r0.address (stp p ω h m r0.address (.beforeJump i0) j) ∧ sideNumber d = v := by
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
    refine of_rimT G W (b := P873.child r0.address s) ?_ hu
    have far : (∀ᶠ j in atTop, stp p ω h m r0.address (.beforeJump i0) j ≠ birthStep (p.finite j ω) r0.address s) →
        FatR p ω h m S (P873.child r0.address s) := by
      intro k
      refine .none (.of ?_)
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

end CriticalFK.P1684
