import CriticalFK.P2148Clock

/-! P2148, part 5 (deterministic): addresses. What lies behind a child or a ring which is seen in W lies behind its partner too (`under_near`, `under_ring`). The first point of a ring is a place of the route of its parent,
so it has a partner as soon as it lies in W, and this is the first point of the other ring (`Ring.base_eq`, `Ring.birth`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2148
open K13 P1832 P1855 P2082
open P598 (BornAt KidMatch SameChild SamePassage)
open P1996 (span)
open P2067 (Alive)

variable {W : Window} {r r' : Tour} {V V' : S12.Address → Visit} {a a' b b' d d' g g' : S12.Address} {i i' j : ℕ} {τ τ' : ℝ≥0}

theorem kid_two (h : P598.kid a i = P598.kid b j) : a = b ∧ i = j := by
  have e : a = b := by
    unfold P598.kid P598.below' at h
    split_ifs at h with h1 h2 h2
    · rw [h1, h2]
    · cases b with | nil => exact absurd rfl h2 | cons k t => simp at h
    · cases a with | nil => exact absurd rfl h1 | cons k t => simp at h
    · exact (List.append_inj' h rfl).1
  subst e
  exact ⟨rfl, P2067.kid_inj h⟩

theorem prefix_kid (hd : d ≠ []) (h : d <+: P598.kid b i) : d = P598.kid b i ∨ d <+: b := by
  by_cases hb : b = []
  · subst hb
    refine .inl ?_
    have e : P598.kid [] i = [i + 1] := rfl
    rw [e] at h ⊢
    exact h.eq_of_length (le_antisymm h.length_le (List.length_pos_iff.2 hd))
  · rw [show P598.kid b i = b ++ [i] from kid_of hb i] at h ⊢
    exact List.prefix_concat_iff.1 h

theorem kid_long (h : P598.kid a i <+: b) (h' : b <+: a) : False := by
  have k := (h.trans h').length_le
  by_cases ha : a = []
  · subst ha; exact absurd k (by simp [P598.kid, P598.below'])
  · rw [show P598.kid a i = a ++ [i] from kid_of ha i] at k; simp at k

theorem prefix_up (hb : b ≠ []) (h : P598.kid b i <+: d) : b <+: d := by
  rw [show P598.kid b i = b ++ [i] from kid_of hb i] at h
  exact (List.prefix_append _ _).trans h

/-- Cells below. -/
theorem core_below (h : Good r V) (hd : d ≠ []) (hb : d <+: b) : K13.core r.1 b ⊆ K13.core r.1 d := by
  obtain ⟨e, rfl⟩ := hb
  rw [h.core, h.core]
  exact closure_minimal (cell_below h.nest hd e) isClosed_closure

/-- **Behind a cell which is seen in W.** -/
theorem under_near (L : Link W r r' V V') (hN : Near W r.1 r'.1 b τ b' τ') (hd : d ≠ []) (hd' : d' ≠ []) (hc : K13.core r.1 d ∩ onSphere W = K13.core r'.1 d' ∩ onSphere W) (h : d <+: b) : d' <+: b' := by
  obtain ⟨s, s', u, ℓ, rfl, rfl, h3, h4, h5, h6, h7, h8⟩ := hN.match
  obtain ⟨i, j, k, k', σ, σ', hij, p1, p2, p3, q1, q2, q3⟩ := two_kids L.one (add_lt_add_right h4 s) h5
  have one : ∀ {i : ℕ} {k : Fin 2} {σ : ℝ≥0}, BornAt r.1 b i k σ → s + u < σ → σ < s + ℓ → ∃ x i', σ = s + x ∧ BornAt r'.1 b' i' k (s' + x) ∧ d' <+: P598.kid b' i' := fun {i k σ} p1 p2 p3 => by
    obtain ⟨x, rfl⟩ := exists_add_of_le (le_self_add.trans p2.le)
    have hin := (P1996.kid_span p1 p2 p3).trans h7
    obtain ⟨i', g1, g2⟩ := h8.fwd x i k (h3.trans ((add_lt_add_iff_left s).1 p2)) ((add_lt_add_iff_left s).1 p3) p1
    have e := P1996.SameChild.core_eq (g2 hin)
    refine ⟨x, i', rfl, g1, ?_⟩
    refine (inside_all L.two.good hd' fun y hy => ?_).resolve_right fun k => (kid_ne b' i').1 k.2
    have y1 : y ∈ K13.core r'.1 (P598.kid b' i') := by rw [L.two.good.core]; exact subset_closure hy
    have y2 : y ∈ K13.core r.1 (P598.kid b i) := e.superset y1
    have hb : b ≠ [] := fun k => hd (List.prefix_nil.1 (k ▸ h))
    refine (hc.subset ⟨core_below L.one.good hd (h.trans ?_) y2, hin y2⟩).1
    rw [show P598.kid b i = b ++ [i] from kid_of hb i]; exact List.prefix_append _ _
  obtain ⟨x, i', rfl, g1, g2⟩ := one p1 p2 p3
  obtain ⟨y, j', rfl, f1, f2⟩ := one q1 q2 q3
  rcases prefix_kid hd' g2 with e | e
  · rcases prefix_kid hd' f2 with e' | e'
    · obtain ⟨-, rfl⟩ := kid_two (e.symm.trans e')
      have := add_left_cancel (L.two.tree.once _ _ _ _ _ _ g1 f1)
      subst this
      exact absurd (L.one.tree.apart _ _ _ _ _ _ p1 q1) hij
    · exact e'
  · exact e

/-- Signs of matching children. -/
theorem kid_signs (L : Link W r r' V V') {X : Set ℂ} (h : KidMatch .marks X r.1 b r'.1 b') : (V b).positive = (V' b').positive ∧ (V b).up = (V' b').up := by
  have e := h.2.2.2
  rw [L.one.good.signs, L.two.good.signs] at e
  exact Prod.mk.inj (Option.some.inj e)

/-- Matching positive children are matching rings. -/
theorem kid_ring (L : Link W r r' V V') (h : KidMatch .marks (points W) r.1 (P598.kid a i) r'.1 (P598.kid a' i')) (hp : (V (P598.kid a i)).positive = true)
    (hm : (loop r (V (P598.kid a i)) ∩ onSphere W).Nonempty) : Ring W r r' V V' (P598.kid a i) (P598.kid a' i') :=
  ⟨hp, (kid_signs L h).1.symm.trans hp, iff_of_false (kid_ne a i).1 (kid_ne a' i').1, iff_of_false (kid_ne a i).2 (kid_ne a' i').2, h.2.2.1, (kid_signs L h).2, hm⟩

/-- **Rings behind a child which is seen in W.** -/
theorem under_ring (L : Link W r r' V V') (hR : Ring W r r' V V' g g') (hN : Near W r.1 r'.1 a τ a' τ') (hK : KidMatch .marks (points W) r.1 (P598.kid a i) r'.1 (P598.kid a' i'))
    (h : P598.kid a i <+: g) (hne : P598.kid a i ≠ g) : P598.kid a' i' <+: g' ∧ P598.kid a' i' ≠ g' := by
  have hO : IsOpen (onSphere W) := P223.open_on W
  have hc : K13.core r.1 (P598.kid a i) ∩ onSphere W = K13.core r'.1 (P598.kid a' i') ∩ onSphere W := hK.2.2.1
  have d0 := (kid_ne a i).1
  have d0' := (kid_ne a' i').1
  have hg : g ≠ [] := fun k => d0 (List.prefix_nil.1 (k ▸ h))
  have hg' : g' ≠ [] := mt hR.nil.2 hg
  constructor
  · refine (inside L.two.good d0' ?_ ?_).resolve_right fun k => hg' k.2
    · obtain ⟨y, y1, y2⟩ := hR.meet
      have y3 := loop_core L.one.good hR.pos y1
      rw [L.one.good.core] at y3
      obtain ⟨z, z1, z2⟩ := mem_closure_iff.1 y3 _ hO y2
      have z3 : z ∈ cell r' (V' g') := ((hR.cells L).subset ⟨z2, z1⟩).1
      have z4 : z ∈ K13.core r.1 g := by rw [L.one.good.core]; exact subset_closure z2
      exact ⟨z, z3, (hc.subset ⟨core_below L.one.good d0 h z4, z1⟩).1⟩
    · rintro ⟨j, hj⟩
      have k : g' <+: a' := by
        rcases prefix_kid (kid_ne g' j).1 hj with e | e
        · rw [(kid_two e).1]
        · exact prefix_up hg' e
      exact kid_long h (under_near L.symm hN.symm hg' hg hR.core.symm k)
  · intro e
    have hp' : (V' (P598.kid a' i')).positive = true := e ▸ hR.pos'
    have hp := (kid_signs L hK).1.trans hp'
    have hl := loops_eq L hp hp' hc
    have hm : (loop r (V (P598.kid a i)) ∩ onSphere W).Nonempty := by rw [hl, e, ← hR.loops L]; exact hR.meet
    exact hne ((e ▸ kid_ring L hK hp hm : Ring W r r' V V' _ g').only' L hR)

/-! ### The first point of a ring -/

theorem base_point (h : Fine r V) {k : Fin 2} (hb : BornAt r.1 a i k τ) (hp : (V (P598.kid a i)).positive = true) : base r (V (P598.kid a i)) = point r V a τ := by
  have hc := h.good.ready.at_nd (P598.kid a i)
  exact (P2067.enters_kid h.good.facts h.good.tour hb hc ((h.good.ready.signs _).1.trans hp)).touch

theorem born_alive {v : I01.SurfaceInput} {k : Fin 2} (hb : BornAt v a i k τ) : 0 < τ ∧ Alive v a τ := by
  obtain ⟨p, _, h, -, -, h0, h4, -⟩ := hb; exact ⟨h0, p, h, h4⟩

/-- **A ring whose first point lies in W**: its birth has a partner, which is the birth of the partner. -/
theorem Ring.birth (L : Link W r r' V V') (h : Ring W r r' V V' (P598.kid a i) b') (hb : base r (V (P598.kid a i)) ∈ onSphere W) :
    ∃ k τ a' i' τ', b' = P598.kid a' i' ∧ BornAt r.1 a i k τ ∧ BornAt r'.1 a' i' k τ' ∧ Near W r.1 r'.1 a τ a' τ' ∧ KidMatch .marks (points W) r.1 (P598.kid a i) r'.1 (P598.kid a' i') := by
  obtain ⟨k, τ, hB⟩ := P2082.birth L.one.good a i
  have e := base_point L.one hB h.pos
  have hal := born_alive hB
  obtain ⟨a', τ', hN⟩ := near_of_mem L hal.1 hal.2 (e ▸ hb)
  obtain ⟨i', hB', hK⟩ := hN.born hB
  exact ⟨k, τ, a', i', τ', h.only L (kid_ring L hK h.pos h.meet), hB, hB', hN, hK⟩

/-- **The first points agree** if one of them lies in W. (The red root has no ring of its own.) -/
theorem Ring.base_eq (L : Link W r r' V V') (h : Ring W r r' V V' b b') (h0 : b ≠ [0]) (hb : base r (V b) ∈ onSphere W ∨ base r' (V' b') ∈ onSphere W) : base r (V b) = base r' (V' b') := by
  have key : ∀ {r r' : Tour} {V V' : S12.Address → Visit} {b b' : S12.Address}, Link W r r' V V' → Ring W r r' V V' b b' → b ≠ [0] → base r (V b) ∈ onSphere W → base r (V b) = base r' (V' b') := by
    intro r r' V V' b b' L h h0 hb
    rcases P1311.address_cases b with rfl | rfl | ⟨a, i, rfl⟩
    · obtain rfl := h.nil.1 rfl
      have e : ∀ {r : Tour} {V : S12.Address → Visit}, Good r V → base r (V []) = r.2.2 := fun {r V} g => by
        unfold base; rw [g.tour.tour.blue.caller, g.tour.tour.blue.touch]
      rw [e L.one.good] at hb ⊢
      rw [e L.two.good]; exact L.root (.inl hb)
    · exact absurd rfl h0
    · rw [show P873.child a i = P598.kid a i from (P1860.kid_child a i).symm] at h hb ⊢
      obtain ⟨k, τ, a', i', τ', rfl, hB, hB', hN, -⟩ := h.birth L hb
      rw [base_point L.one hB h.pos, base_point L.two hB' h.pos', hN.point_eq L]
  rcases hb with hb | hb
  · exact key L h h0 hb
  · exact (key L.symm (h.symm L) (mt h.red.2 h0) hb).symm

/-- The slope and the arcs, without a condition. -/
theorem Ring.maps (L : Link W r r' V V') (h : Ring W r r' V V' b b') (h0 : b ≠ [0]) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ φ ψ, 0 ≤ φ → φ < ψ → ψ ≤ 1 → P2067.ringPath r.1 r.2 V b '' Icc φ ψ ⊆ onSphere W →
      ∃ d, (∀ T ∈ Icc φ ψ, κ * T + d ∈ Icc (0 : ℝ) 1 ∧ P2067.ringPath r'.1 r'.2 V' b' (κ * T + d) = P2067.ringPath r.1 r.2 V b T) ∧ (φ = 0 ↔ κ * φ + d = 0) ∧ (ψ = 1 ↔ κ * ψ + d = 1) :=
  h.arcs L (h.base_eq L h0)

/-- The other side of the central loop. -/
theorem Ring.other (L : Link W r r' V V') (h : Ring W r r' V V' [] []) : K13.core r.1 [0] ∩ onSphere W = K13.core r'.1 [0] ∩ onSphere W := by
  have hp := L.one.good.tour.tour.red.positive
  obtain ⟨b', hb⟩ := ring_partner L hp (by rw [root_loop L.one.good (.inr rfl), ← root_loop L.one.good (.inl rfl)]; exact h.meet)
  obtain rfl := hb.red.1 rfl
  exact hb.core

end CriticalFK.P2148
