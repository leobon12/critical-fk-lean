import CriticalFK.P2281Walk

/-! P2281: a slice of a ring in one scene, with the rims of the ring (`View`, `view_of`). The root of the ring is known from what the slice at the root takes (`Takes`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2281
open I01 S03 P1856 P2051 P2052 P2246 P2129
open P865 (request_eq isRing)
open P2128 (Loop lb)

/-- What one scene shows at the slice E of a ring. -/
structure View (S : Scene) (E : ℕ) {N : ℕ} (w : Fin N → Bool) (δ : Fin N → Bool → TutteSide S.map) (β : Bool) (A : TutteSide S.map) (r : Fin N) : Prop where
  rims : Rims w δ β A r (front S E) (rear S E true) (rear S E false)
  own : ∀ a t, S.flag a = some t → a.1 = E → ∃ i x, δ i x = .inl t
  live : ∃ a t, S.flag a = some t ∧ a.1 = E
  nodup : (front S E).Nodup
  locF : ∀ d d', Cyc (front S E) (lb d) (lb d') → sideOrigin S.map d' = sideOrigin S.map (tutteFlip S.map d)
  locU : ∀ d d', Cyc (rear S E false) (lb d) (lb d') → sideOrigin S.map d' = sideOrigin S.map (tutteFlip S.map d)
  out : ∀ a x t, S.flag a = some t → δ r x = .inl t → a.2.1 = 0 ∧ (Bridge S a.1 ∨ Ring S a.1) ∧ ∃ y, (lb A,0) ∈ port S a.1 false y
  into : ∀ a j x t v, S.flag a = some t → δ j x = .inl t → a.2.1 = 0 → Takes S a.1 v → j = r ∧ v = lb A
  free : ∀ a x t c u, S.flag a = some t → δ r x = .inl t → S.flag c = some u → label S u = lb A → ∃ y p, (label S u,p) ∈ port S c.1 true y

section
variable {S : Scene}

/-- In a rim the next side begins where the last one ends. -/
theorem rim_origin {D : EmbeddedDisk S.map} (hD : P659.Located D) {d d' : TutteSide S.map} (h : Cyc D.boundary (lb d) (lb d')) : sideOrigin S.map d' = sideOrigin S.map (tutteFlip S.map d) := by
  obtain ⟨i, h, h'⟩ := h
  have hx' := P1118.located_exact hD
  have hi : i < D.filling.1 := by rw [← P656.boundary_length]; exact (List.getElem?_eq_some_iff.1 h).1
  obtain ⟨a, ha⟩ := P487.bd_exists D.filling.2 (by omega) i
  have hb := P487.bd_next D.filling.2 ha
  rw [← P160.boundary_mod] at hb
  rw [P656.boundary_length] at h'
  have e1 := Option.some.inj (h.symm.trans (P656.boundary_get_eq D hi ha))
  have e2 := Option.some.inj (h'.symm.trans (P656.boundary_get_eq D (Nat.mod_lt _ (by omega)) hb))
  have hv := hD.vertex.next a
  rw [hx'.1] at hv
  rwa [← P656.sideNumber_injective e1, ← P656.sideNumber_injective e2] at hv

theorem ring_num {E : ℕ} (h : P2246.Ring S E) : ∃ i r, Num S E i r ∧ isRing r = true := by
  rcases h with ⟨a, ε, h⟩ | ⟨a, ε, t, u, h⟩
  · obtain ⟨i, H⟩ := num_of_request h; exact ⟨i, _, H, rfl⟩
  · obtain ⟨i, H⟩ := num_of_request h; exact ⟨i, _, H, rfl⟩
theorem num_ring {E i r} (H : Num S E i r) (h : isRing r = true) : P2246.Ring S E := by
  cases r <;> simp only [isRing, Bool.false_eq_true] at h
  · exact .inl ⟨_, _, H.req⟩
  · exact .inr ⟨_, _, _, _, H.req⟩

/-- **The view of a slice.** -/
theorem view_of (hF : S.Fit) {E i q} (H : Num S E i q) (hr : isRing q = true) :
    ∃ (N : ℕ) (w : Fin N → Bool) (δ : Fin N → Bool → TutteSide S.map) (A : TutteSide S.map) (r : Fin N), View S E w δ (addressBlue q.address) A r := by
  have hV := (adm hF).valid i q H.2
  obtain ⟨z, e, s, runs, a1, a2, G, a3, a4, a5, a6, a7, a8, a9⟩ := P2247.ring_piece hF H.piece (by rw [request_eq]; exact hr)
  rw [request_eq] at a1 a2 a3
  obtain ⟨z₁, e₁, j1, j2, j3, j4⟩ := P865.jump_before H.2 (P865.ring_jump hr).1 hV
  cases a1.symm.trans j1
  cases a2.symm.trans j2
  obtain ⟨z₁, e₁, s₁, runs₁, φ, Sl⟩ := H.sliced hF hr
  cases a1.symm.trans Sl.state
  cases a2.symm.trans Sl.trace
  obtain ⟨δ, A, R⟩ := P2128.ringed_of G a4
  obtain ⟨r, V⟩ := rims_of G a4 R
  have L := V.loop
  have gone := act_gone G R.act
  have hf : front S E = z.disk.boundary := by
    unfold front; rw [H.piece]; simp only [Option.bind_some, request_eq]
    cases q <;> simp only [isRing, Bool.false_eq_true] at hr <;> simp only [show (pc S i _).before = some z from j3, Option.map_some, Option.getD_some]
  have hc : rear S E true = e.child.boundary := by
    unfold rear; rw [H.piece]; simp only [Option.bind_some, request_eq]
    cases q <;> simp only [isRing, Bool.false_eq_true] at hr <;> simp only [ite_true, show (pc S i _).events = [e] from j4, List.head?_cons, Option.map_some, Option.getD_some]
  have hu : rear S E false = e.after.disk.boundary := by
    unfold rear; rw [H.piece]; simp only [Option.bind_some, request_eq]
    cases q <;> simp only [isRing, Bool.false_eq_true] at hr <;> simp only [Bool.false_eq_true, ite_false, Sl.after, Option.map_some, Option.getD_some]
  obtain ⟨b₀, t₀, l1, l2⟩ := ring_live hF (num_ring H hr)
  -- what the ring uses up
  have at_ {d : TutteSide S.map} (h1 : d ∈ range z.disk.dart) (h2 : d ∉ range e.child.dart) (h3 : d ∉ range e.after.disk.dart) : d ∈ Cs S i q :=
    (ring_cons hr).2 ⟨e, a2, (at_iff a2).2 ⟨⟨z, a1, h1⟩, h3⟩, h2⟩
  have hA0 : A ∈ range z.disk.dart := by
    obtain ⟨a, -, h⟩ := P1312.mem_boundary.1 (P874.active_boundary G.ev.1)
    exact ⟨a, P656.sideNumber_injective (h.trans R.act.symm)⟩
  have hA : A ∈ Cs S i q := at_ hA0 gone.1 gone.2.1
  have side₀ : P2045.Side (P1856.rawSides (pc S i q)) t₀ := (H.place t₀).1 ⟨b₀, l1, l2⟩
  -- a place which shows a letter of the ring belongs to a slice of it
  have spot {a t j x} (ha : S.flag a = some t) (hj : δ j x = .inl t) : ∃ i' q', Num S a.1 i' q' ∧ isRing q' = true ∧ q'.address = q.address ∧ (pc S i' q').first = (pc S i q).first ∧
      P2045.Side (P1856.rawSides (pc S i' q')) t := by
    obtain ⟨i', q', H', g⟩ := num_of_flag ha
    have h1 : .inl t ∈ Cs S i q := by
      have := R.mine j x
      rw [hj] at this
      exact at_ this.1 this.2.1 this.2.2
    refine ⟨i', q', H', ?_⟩
    by_cases hk : a.1 = E
    · obtain rfl : i = i' := Option.some.inj (H.1.symm.trans (hk ▸ H'.1))
      obtain rfl : q = q' := Option.some.inj (H.2.symm.trans H'.2)
      exact ⟨hr, rfl, rfl, g⟩
    by_cases hc : ∃ x y, q' = .central x y
    · obtain ⟨x, y, rfl⟩ := hc
      exact (P2247.central_off hF H' H g (.inr (.inr hr)) h1).elim
    · obtain ⟨-, h2, h3, h4⟩ := cons_meet hF H H' (Ne.symm hk) side₀ g h1 (H'.side_cons hF (fun x y h => hc ⟨x, y, h⟩) g)
      exact ⟨h2, h3.symm, h4.symm, g⟩
  have same {a i' q'} (H' : Num S a i' q') (h : q'.address = q.address) (h' : (pc S i' q').first = (pc S i q).first) {d} (hr' : isRing q' = true) (hd : d ∈ Cs S i q) : d ∈ Cs S i' q' := by
    obtain ⟨e', h1, h2⟩ := (ring_cons hr).1 hd
    exact (ring_cons hr').2 ⟨e', by rw [h, h']; exact h1, by rw [h, h']; exact h2⟩
  have root_bs {x t} (h : δ r x = .inl t) : bs S.map t = tutteFlip S.map A := (base_flag L h).symm.trans V.root
  refine ⟨_, _, δ, A, r, ⟨by rw [hf, hc, hu, ← a3]; exact V, fun a t ha hE => ?_, ⟨b₀, t₀, l2, l1⟩, hf ▸ P656.boundary_nodup _ G.ev.1.1, fun d d' h => rim_origin G.loc (hf ▸ h),
    fun d d' h => rim_origin G.after (hu ▸ h), fun a x t ha hx => ?_, fun a j x t v ha hj h0 ht => ?_, fun a x t c u ha hx hc hl => ?_⟩⟩
  · obtain ⟨i', q', H', g⟩ := num_of_flag ha
    obtain rfl : i = i' := Option.some.inj (H.1.symm.trans (hE ▸ H'.1))
    obtain rfl : q = q' := Option.some.inj (H.2.symm.trans H'.2)
    have h1 := (H.place t).2 g
    obtain ⟨⟨k, n, b⟩, rfl, h2⟩ := h1
    have h3 : S.flag (k,n,b) = P2128.fl (P2128.rawSides (pc S i q)) n b := P2128.flag_piece H.piece n b
    rw [h3, a9, a8, R.panel, P2128.sides_panel L] at h2
    obtain ⟨j, -, h4⟩ := (P2128.fl_ring L).1 h2
    exact ⟨j, _, h4⟩
  · obtain ⟨i', q', H', h1, h2, h3, g⟩ := spot ha hx
    have hb : bs S.map t ∈ Cs S i' q' := same H' h2 h3 h1 (by rw [root_bs hx]; exact cons_flip.2 hA)
    obtain ⟨h4, ⟨y, h5⟩, -⟩ := P2247.root_out hF H' h1 (n := a.2.1) (b := a.2.2) ha hb
    refine ⟨h4, .inr (num_ring H' h1), y, ?_⟩
    have : label S (opp S t) = lb A := by
      change sideNumber (bs S.map (opp S t)) = _
      rw [opp_bs, root_bs hx, P70.tutteFlip_involutive]; rfl
    rwa [this] at h5
  · obtain ⟨i', q', H', h1, h2, h3, g⟩ := spot ha hj
    obtain ⟨-, y, p, hp⟩ := id ht
    obtain ⟨-, h4⟩ := P2247.root_in hF H' h1 hp
    have h5 := h4 a.2.2 t (by rw [← h0]; exact ha)
    obtain ⟨i₂, q₂, z₂, e₂, H₂, -, -, -, s1, s2, -, s3, s4, s5⟩ := jump_state hF ht
    obtain rfl : i' = i₂ := Option.some.inj (H'.1.symm.trans H₂.1)
    obtain rfl : q' = q₂ := Option.some.inj (H'.2.symm.trans H₂.2)
    rw [h2, h3] at s1 s2
    cases a1.symm.trans s1
    cases a2.symm.trans s2
    have hb : bs S.map (opp S t) = tutteFlip S.map (base (P2128.rw' s runs) δ j) := by rw [opp_bs, base_flag L hj]
    have hv : v = lb (tutteFlip S.map (base (P2128.rw' s runs) δ j)) := by rw [← hb]; exact h5.symm
    have keep := P1343.step_keep G.ev s3
    have hj' : j = r := by
      by_contra hne
      cases hw : (P2128.rw' s runs) j with
      | false =>
        obtain ⟨a, -, h6⟩ := R.inner j hw
        refine s5 (keep.1 ⟨tutteFlip S.map (base (P2128.rw' s runs) δ j), (P2128.range_flip G.child.toPlaced).2 ⟨a, h6.symm⟩, hv.symm⟩)
      | true =>
        have h6 : P490.ct (runWord s runs) true j.val ≠ 0 := fun h6 => by
          have h7 : base (P2128.rw' s runs) δ j = tutteFlip S.map A := R.root j hw h6
          exact hne (base_inj L (congrArg lb (h7.trans V.root.symm)))
        obtain ⟨d, -, h7⟩ := P1312.mem_boundary.1 (List.mem_of_getElem? (R.outer j hw h6))
        have h7 := P656.sideNumber_injective h7
        exact s4 (keep.2 ⟨tutteFlip S.map (base (P2128.rw' s runs) δ j), (P2128.range_flip G.after.toPlaced).2 ⟨d, h7⟩, hv.symm⟩)
    refine ⟨hj', ?_⟩
    rw [hv, hj', V.root, P70.tutteFlip_involutive]
  · obtain ⟨i', q', H', h1, h2, h3, g⟩ := spot ha hx
    obtain ⟨j', q₁, H₁, g₁⟩ := num_of_flag hc
    refine (H₁.used_or_open hF g₁).resolve_left fun hv => ?_
    have hbu : bs S.map u = A := P656.sideNumber_injective hl
    have hs : isRing q₁ = true ∧ q₁.address = q.address ∧ (pc S j' q₁).first = (pc S i q).first := by
      by_cases hk : a.1 = c.1
      · obtain rfl : i' = j' := Option.some.inj (H'.1.symm.trans (hk ▸ H₁.1))
        obtain rfl : q' = q₁ := Option.some.inj (H'.2.symm.trans H₁.2)
        exact ⟨h1, h2, h3⟩
      · obtain ⟨-, k1, k2, k3⟩ := cons_meet hF H' H₁ hk g g₁ (same H' h2 h3 h1 hA) (hbu ▸ hv)
        exact ⟨k1, k2.symm.trans h2, k3.symm.trans h3⟩
    obtain ⟨-, -, h4⟩ := P2247.root_out hF H₁ hs.1 (n := c.2.1) (b := c.2.2) hc hv
    have h5 := h4 z (by rw [hs.2.1, hs.2.2]; exact a1)
    rw [← R.act] at h5
    have h6 : bs S.map (opp S u) = A := P656.sideNumber_injective h5
    rw [opp_bs, hbu] at h6
    exact P70.tutteFlip_ne S.map A h6
end
end CriticalFK.P2281
#print axioms CriticalFK.P2281.view_of
