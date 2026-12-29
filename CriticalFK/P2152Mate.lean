import CriticalFK.P2152Tree

/-! P2152, part 2 (deterministic, two tours): `P1548.SamePart` for two parts which exist gives `P2148.Mate` (`mate_of_same`), so the partners in the hypotheses of `P1548.Gap18` are partners in the strong sense. A child is known from the trace of its closed cell in W
and from the point where it is cut off (`kid_only`). Partners show the same closed set (`body_eq`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2152
open K13 (Visit)
open P1832 P1855 P2082 P1548 P2148
open P598 (BornAt nodeAt KidMatch)
open P1996 (span)
open P2067 (Alive ringPath)

variable {W : Window} {r r' : Full} {V V' : S12.Address → Visit} {a a' b b' : S12.Address} {i j : ℕ} {k k' : Fin 2} {τ τ' : ℝ≥0}

/-- A child is cut off at a point of its closed cell. -/
theorem touch_kid (h : Fine (tt r) V) (hb : BornAt r.1.1 a i k τ) : point (tt r) V a τ ∈ K13.core r.1.1 (P598.kid a i) := by
  have := h.good.ready.touch h.good.core ((h.good.ready.born a i k τ).1 hb)
  rw [show P598.kid a i = P873.child a i from P1860.kid_child a i]; exact this

theorem not_behind (h : Fine (tt r) V) (h1 : BornAt r.1.1 b j k' τ') (p1 : point (tt r) V b τ' ∈ onSphere W)
    (hc : K13.core r.1.1 (P598.kid a i) ∩ onSphere W = K13.core r.1.1 (P598.kid b j) ∩ onSphere W) (hp : P598.kid a i <+: b) : False := by
  have hal := born_alive h1
  obtain ⟨s, u, ℓ, rfl, q1, q2, q3, -, q5, -⟩ := around h hal.1 hal.2 p1
  obtain ⟨m, -, k₁, -, σ, -, -, g1, g2, g3, -⟩ := two_kids h (lt_add_of_pos_right s q1) hal.2
  have hne : m ≠ j := by rintro rfl; exact g3.ne (h.tree.once _ _ _ _ _ _ g1 h1)
  have hb : b ≠ [] := fun e => (kid_ne a i).1 (List.prefix_nil.1 (e ▸ hp))
  have hs : K13.core r.1.1 (P598.kid b m) ⊆ K13.core r.1.1 (P598.kid b j) := fun z hz =>
    (hc.subset ⟨core_below h.good (kid_ne a i).1 (hp.trans (prefix_up hb List.prefix_rfl)) hz, q5 (P1996.kid_span g1 g2 g3 hz)⟩).1
  obtain ⟨z, hz⟩ := cell_ne h.good.tour.tour (P598.kid b m)
  have hz' : z ∈ closure (cell (tt r) (V (P598.kid b j))) := (h.good.core (P598.kid b j)).subset (hs ((h.good.core (P598.kid b m)).superset (subset_closure hz)))
  exact disjoint_left.1 ((h.good.nest.apart b m j hne).closure_right (h.good.nest.opens _)) hz hz'

/-- **A child is known from its trace in W and the point where it is cut off.** -/
theorem kid_only (h : Fine (tt r) V) (h1 : BornAt r.1.1 a i k τ) (h2 : BornAt r.1.1 b j k' τ') (p1 : point (tt r) V a τ ∈ onSphere W) (p2 : point (tt r) V b τ' ∈ onSphere W)
    (hc : K13.core r.1.1 (P598.kid a i) ∩ onSphere W = K13.core r.1.1 (P598.kid b j) ∩ onSphere W) : a = b ∧ i = j ∧ τ = τ' := by
  have fin : P598.kid a i = P598.kid b j → a = b ∧ i = j ∧ τ = τ' := fun e => by
    obtain ⟨rfl, rfl⟩ := kid_two e
    exact ⟨rfl, rfl, h.tree.once _ _ _ _ _ _ h1 h2⟩
  have q : point (tt r) V a τ ∈ closure (cell (tt r) (V (P598.kid a i))) := (h.good.core (P598.kid a i)).subset (touch_kid h h1)
  obtain ⟨z, z1, z2⟩ := mem_closure_iff.1 q _ (P223.open_on W) p1
  have z3 : z ∈ closure (cell (tt r) (V (P598.kid b j))) := (h.good.core (P598.kid b j)).subset (hc.subset ⟨(h.good.core (P598.kid a i)).superset (subset_closure z2), z1⟩).1
  obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 z3 _ (h.good.nest.opens _) z2
  rcases position h.good.nest (kid_ne a i).1 (kid_ne a i).2 (P598.kid b j) with g | ⟨n, g⟩ | g
  · exact (prefix_kid (kid_ne a i).1 g).elim fin fun g => (not_behind h h2 p2 hc g).elim
  · exact (prefix_kid (kid_ne b j).1 (prefix_up (kid_ne b j).1 g)).elim (fun e => fin e.symm) fun g => (not_behind h h1 p1 hc.symm g).elim
  · exact absurd y1 (disjoint_left.1 g y2)

/-- Stops of the same kind at corresponding places. -/
theorem stop_of (h' : P2067.TreeFine r'.1.1) {s s' : ℝ≥0} {e e' : Stop} (h1 : e.At r.1.1 a s) (h2 : e'.At r'.1.1 a' s') (hS : SameStop e e') (hN : 0 < s → Near W r.1.1 r'.1.1 a s a' s') :
    StopMate W r.1.1 r'.1.1 a a' s e s' e' := by
  cases e <;> cases e' <;> try exact hS.elim
  · obtain rfl : s = 0 := h1
    obtain rfl : s' = 0 := h2
    exact .start
  · obtain ⟨k, h1⟩ := h1
    obtain ⟨k', h2⟩ := h2
    have hN := hN (born_alive h1).1
    obtain ⟨i', g, -⟩ := hN.born h1
    obtain rfl := h'.apart _ _ _ _ _ _ g h2
    exact .jump hN h1 g
  · obtain ⟨rfl, g1, g2⟩ := h1
    obtain ⟨rfl, g1', g2'⟩ := h2
    obtain rfl : _ = _ := hS
    exact .mark _ (hN g1) g2 g2'

theorem cut_only (h : Good (tt r) V) (hp : (V b).positive = true) {e e₁ e₂ : Cut} (h1 : SameCut e e₁) (h2 : SameCut e e₂) (i1 : e₁.Inner) (i2 : e₂.Inner)
    (hr : ringPath r.1.1 r.2 V b e₁.pos = ringPath r.1.1 r.2 V b e₂.pos) : e₁ = e₂ := by
  cases e <;> cases e₁ <;> (try exact h1.elim) <;> cases e₂ <;> (try exact h2.elim) <;> try rfl
  obtain rfl : _ = _ := h1
  obtain rfl : _ = _ := h2
  obtain rfl := ring_once h hp _ i1 _ (Ioo_subset_Icc_self i2) hr
  rfl

/-- The ends of equal arcs. -/
theorem arc_ends (h : Good (tt r) V) (h' : Good (tt r') V') {e f e' f' : Cut} (hS : SameArc r r' b b' e f e' f') :
    ringPath r.1.1 r.2 V b e.pos = ringPath r'.1.1 r'.2 V' b' e'.pos ∧ ringPath r.1.1 r.2 V b f.pos = ringPath r'.1.1 r'.2 V' b' f'.pos := by
  have k0 := hS.2.2 0 0 le_rfl le_rfl zero_le_one
  have k1 := hS.2.2 1 1 zero_le_one le_rfl le_rfl
  rw [arc_eq h, arc_eq h'] at k0 k1
  simp only [zero_mul, one_mul, add_zero, add_sub_cancel, Icc_self, image_singleton, singleton_eq_singleton_iff] at k0 k1
  exact ⟨k0, k1⟩

/-- Equal arcs on matching rings. -/
theorem arc_mate_of (L : Link W (tt r) (tt r') V V') (hR : Ring W (tt r) (tt r') V V' b b') (h0 : b ≠ [0]) {e f e' f' : Cut} (ho : CutsOk e f) (ho' : CutsOk e' f')
    (hin : ringPath r.1.1 r.2 V b '' Icc e.pos f.pos ⊆ onSphere W) (hS : SameArc r r' b b' e f e' f') : ∃ κ d, ArcMate W r r' V V' κ d b e f b' e' f' := by
  obtain ⟨b₁, κ, d, e₁, f₁, -, hA⟩ := arc_mate L hR.pos h0 ho hin
  obtain rfl := hA.ring.only L hR
  obtain ⟨k0, k1⟩ := arc_ends L.one.good L.two.good hS
  obtain ⟨l0, l1⟩ := arc_ends L.one.good L.two.good (hA.arcs L)
  obtain rfl := cut_only L.two.good hR.pos' hA.first hS.1 hA.ok'.1 ho'.1 (l0.symm.trans k0)
  obtain rfl := cut_only L.two.good hR.pos' hA.last hS.2.1 hA.ok'.2.1 ho'.2.1 (l1.symm.trans k1)
  exact ⟨κ, d, hA⟩

/-- **The same part seen in W is the partner.** -/
theorem mate_of_same (L : Link W (tt r) (tt r') V V') {P P' : Part} (hP : Proper r.1.1 P) (hP' : Proper r'.1.1 P') (hin : body r P ⊆ onSphere W) (hS : SamePart (points W) r r' P P') : Mate W r r' V V' P P' := by
  cases P <;> cases P' <;> try exact hS.elim
  · rename_i a e f a' e' f'
    obtain ⟨s1, s2, s, t, s', g1, g2, g3, g4, g5, g6⟩ := hS
    obtain ⟨x, y, p, h1, h2, h3, h4, h5⟩ := hP
    obtain rfl := at_only L.one.tree g1 h2
    obtain rfl := at_only L.one.tree g2 h3
    have hin : span r.1.1 a s t ⊆ onSphere W := by rw [← sweep_bulk L.one.tree h2 h3]; exact hin
    obtain ⟨ℓ, rfl⟩ := exists_add_of_le h4.le
    have h0 : 0 < ℓ := pos_of_lt_add_right h4
    have ha : Alive r.1.1 a (s + ℓ) := ⟨p, h1, h5⟩
    have hM := match_of_passage g6
    rw [add_tsub_cancel_left] at g5
    refine .sweep h0 (stop_of L.two.tree g1 g4 s1 fun k => ?_) (stop_of L.two.tree g2 g5 s2 fun k => near_in L hM ha hin h0 le_rfl k) g6 ha hin
    have := near_in L hM ha hin h0 (zero_le) (by rwa [add_zero]); rwa [add_zero, add_zero] at this
  · rename_i a e a' e'
    obtain ⟨s1, s, s', g1, g2, g3⟩ := hS
    obtain ⟨x, p, h1, h2, h3, h4⟩ := hP
    obtain rfl := at_only L.one.tree g1 h2
    have hin : P598.rest .marks r.1.1 a s ⊆ onSphere W := by rw [← rest_bulk L.one.tree h2]; exact hin
    obtain ⟨ℓ, h0, ha⟩ := alive_more ⟨p, h1, h3⟩
    refine .rest (stop_of L.two.tree g1 g2 s1 fun k => ?_) g3 ⟨p, h1, h3⟩ hin
    have := near_in L (match_of_end g3 ha) ha (rest_span.trans hin) h0 (zero_le) (by rwa [add_zero]); rwa [add_zero, add_zero] at this
  · rename_i a i a' i'
    obtain ⟨⟨k, τ, τ', h1, h2, h3⟩, h4⟩ := hS
    have al := born_alive h1
    have al' := born_alive h2
    have e1 : turn r.1.1 a τ = {point (tt r) V a τ} := turn_point L.one al.1 al.2
    have e2 : turn r'.1.1 a' τ' = {point (tt r') V' a' τ'} := turn_point L.two al'.1 al'.2
    rw [bridge_body L.one.tree h1, e1] at hin
    rw [bridge_body L.one.tree h1, bridge_body L.two.tree h2, e1, e2, singleton_eq_singleton_iff] at h4
    have hp := hin rfl
    obtain ⟨a₁, τ₁, hN⟩ := near_of_mem L al.1 al.2 hp
    obtain ⟨i₁, g1, g2⟩ := hN.born h1
    have p1 := hN.point_eq L
    obtain ⟨rfl, rfl, rfl⟩ := kid_only L.two g1 h2 (W := W) (p1 ▸ hp) (h4 ▸ hp) (g2.2.2.1.symm.trans h3.2.2.1)
    obtain ⟨_, _, c, -, c1, c2⟩ := hP
    obtain ⟨c', d1, d2⟩ := kid_positive L.one.good (P598.kid a i)
    cases Option.some.inj (c1.symm.trans d1)
    exact .bridge hN h1 h2 h3 (d2.symm.trans c2) ((kid_signs L h3).1.symm.trans (d2.symm.trans c2))
  · rename_i a i e f a' i' e' f'
    obtain ⟨-, h2, h3, h4⟩ := hS
    obtain ⟨⟨_, _, c, -, c1, c2⟩, ho⟩ := hP
    obtain ⟨-, ho'⟩ := hP'
    obtain ⟨c', d1, d2⟩ := kid_positive L.one.good (P598.kid a i)
    cases Option.some.inj (c1.symm.trans d1)
    have hp := d2.symm.trans c2
    rw [L.one.good.signs, L.two.good.signs] at h2
    obtain ⟨s1, s2⟩ := Prod.mk.inj (Option.some.inj h2)
    have hin' : ringPath r.1.1 r.2 V (P598.kid a i) '' Icc e.pos f.pos ⊆ onSphere W := by rw [← arc_eq L.one.good]; exact hin
    have hR : Ring W (tt r) (tt r') V V' (P598.kid a i) (P598.kid a' i') := ⟨hp, s1.symm.trans hp, iff_of_false (kid_ne a i).1 (kid_ne a' i').1, iff_of_false (kid_ne a i).2 (kid_ne a' i').2, h3, s2,
      ⟨_, ring_mem L.one.good hp e.pos, hin' (mem_image_of_mem _ (left_mem_Icc.2 ho.2.2.le))⟩⟩
    obtain ⟨κ, d, hA⟩ := arc_mate_of L hR (kid_ne a i).2 ho ho' hin' h4
    exact .slice κ d hA
  · rename_i e f e' f'
    have hp := L.one.good.tour.tour.blue.positive
    have hin' : ringPath r.1.1 r.2 V [] '' Icc e.pos f.pos ⊆ onSphere W := by rw [← arc_eq L.one.good]; exact hin
    obtain ⟨b', κ, d, e₁, f₁, -, hA⟩ := arc_mate L hp (by simp) hP hin'
    obtain rfl := hA.ring.nil.1 rfl
    obtain ⟨κ, d, hA⟩ := arc_mate_of L hA.ring (by simp) hP hP' hin' hS
    exact .central κ d hA

/-- **Partners show the same set.** -/
theorem body_eq (L : Link W (tt r) (tt r') V V') {P P' : Part} (h : Mate W r r' V V' P P') : body r' P' = body r P := by
  have hb := h.bulk_eq L
  have key : ∀ {κ d : ℝ} {b b' : S12.Address} {e f e' f' : Cut}, ArcMate W r r' V V' κ d b e f b' e' f' → arc r' b' e'.pos f'.pos = arc r b e.pos f.pos := fun hA => by
    rw [arc_eq L.one.good, arc_eq L.two.good, hA.begins, hA.ends, hA.image le_rfl le_rfl]
  cases h with
  | sweep => exact hb
  | rest => exact hb
  | bridge h1 h2 h3 => rw [bridge_body L.one.tree h2, bridge_body L.two.tree h3]; exact (h1.turn_eq L).symm
  | slice κ d hA => exact key hA
  | central κ d hA => exact key hA

end CriticalFK.P2152
