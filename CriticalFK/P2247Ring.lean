import CriticalFK.P2247Head
import CriticalFK.P2247Next

/-! P2247: **the contact over the crossed side is the same in both scenes** (`crossed_same`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2247
open I01 I01.Wiring S03 P1856 P2051 P2052 P2129
open P865 (request_eq isRing)
variable {S S' : Scene}

/-- Two slices of one ring in one scene. -/
theorem two_of (hF : S.Fit) {k i r l j r'} (H : Num S k i r) (H' : Num S l j r') (h : ((∃ x y, r = .central x y) ∧ ∃ x y, r' = .central x y) ∨
      (isRing r = true ∧ isRing r' = true ∧ r.address = r'.address ∧ (pc S i r).first = (pc S j r').first)) :
    ∃ (N : ℕ) (w : Fin N → Bool) (δ : Fin N → Bool → TutteSide S.map) (s e s' e' : ℕ),
      Two S k l (pc S i r) (pc S j r') (if ∃ x y, r = .central x y then true else addressBlue r.address) w δ s e s' e' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · rw [ite_eq_left h1]
    exact two_central hF H.piece H'.piece ((isC_iff H).2 h1) ((isC_iff H').2 h2)
  · have hn : ¬ ∃ x y, r = .central x y := by rintro ⟨x, y, rfl⟩; cases h1
    rw [ite_eq_right hn]
    have la {k i r} (H : Num S k i r) (h : isRing r = true) : (pc S i r).last = (pc S i r).first + 1 := by
      obtain ⟨-, -, -, -, -, -, -, -, -, h5, -⟩ := P865.ring_read h ((adm hF).valid i r H.2)
      exact h5
    have g1 := la H h1
    have g2 := la H' h2
    have := two_face hF H.piece H'.piece (by rw [request_eq]; exact h1) (by rw [request_eq]; exact h2) (by rw [request_eq, request_eq]; exact h3) h4 (by omega) (by omega)
    rwa [request_eq] at this

/-- Slices which touch are the same or follow each other. -/
theorem Two.follow {k l : ℕ} {p q : MosaicPiece S.real.sample} {β : Bool} {N : ℕ} {w : Fin N → Bool} {δ : Fin N → Bool → TutteSide S.map} {s e s₁ e₁ : ℕ} (T : Two S k l p q β w δ s e s₁ e₁)
    {n m : ℕ} {b c : Bool} {t : Fl S} (ht : S.flag (k,n,b) = some t) (hu : S.flag (l,m,c) = some (ST1.across S.map.1.val 1 t)) (e1 : up S β t = true) : k = l ∨ Follows p q := by
  obtain ⟨j, ⟨a1, a2⟩, a3⟩ := (T.one.flag _ _ _).1 ht
  obtain ⟨i, ⟨b1, b2⟩, b3⟩ := (T.two.flag _ _ _).1 hu
  rw [(read_up T.loop a3).1, e1] at a3
  have h1 := T.loop.flip j
  rw [a3] at h1
  obtain ⟨rfl, h2⟩ := T.loop.inj _ _ _ _ (b3.trans h1)
  rcases (next_iff T.one.lt T.one.le T.two.lt T.two.le T.one.head T.two.head T.same T.apart a1 b1 a2).1 b2 with h | h
  · exact .inl h.2.1
  · exact .inr (T.next.1 h.2.2)

variable {η : ℝ} {Z : Set ℂ} {N : ℕ}

theorem up_same (T : Twins S S' η Z N) {a : Spot} {t : Fl S} {t' : Fl S'} (h : S.flag a = some t) (h' : S'.flag a = some t') (β : Bool) : up S' β t' = up S β t := by
  obtain ⟨u, h1, h2, h3⟩ := T.shape a h
  obtain rfl := Option.some.inj (h1.symm.trans h')
  unfold up hueOf; rw [h2, h3]

theorem num_right (h : S.data = S'.data) {k i r} (H : Num S k i r) : ∃ i' r', Num S' k i' r' := by
  have h1 := P2128.kc_same h k
  unfold P2128.kc at h1
  rw [H.req, Option.map_some] at h1
  obtain ⟨r', h2, -⟩ := Option.map_eq_some_iff.1 h1.symm
  obtain ⟨j', h3⟩ := num_of_request h2
  exact ⟨j', r', h3⟩

/-- One direction of the ring. -/
theorem ring_up (P : Pair S S' η Z N) (hC : Closed S Z) {a c : Spot} {t : Fl S} {t' u' : Fl S'} (ha : S.flag a = some t) (hc : S.flag c = some (ST1.across S.map.1.val 1 t))
    (ha' : S'.flag a = some t') (hc' : S'.flag c = some u') {i r j r'} (H : Num S a.1 i r) (H' : Num S c.1 j r')
    (hr : ((∃ x y, r = .central x y) ∧ ∃ x y, r' = .central x y) ∨ (isRing r = true ∧ isRing r' = true ∧ r.address = r'.address ∧ (pc S i r).first = (pc S j r').first))
    (e1 : up S (if ∃ x y, r = .central x y then true else addressBlue r.address) t = true) : u' = ST1.across S'.map.1.val 1 t' := by
  obtain ⟨N₀, w, δ, s, e, s₁, e₁, T⟩ := two_of P.fits.1 H H' hr
  obtain ⟨i₁, r₁, G⟩ := num_right P.data H
  obtain ⟨j₁, r₁', G'⟩ := num_right P.data H'
  obtain ⟨m1, m2, -, -, m3⟩ := kinds P.data H G
  obtain ⟨m1', m2', -, -, -⟩ := kinds P.data H' G'
  have hF : FoundRight (pc S i r) ↔ FoundRight (pc S' i₁ r₁) := P.sided _ _ _ H.piece G.piece
  have link : Follows (pc S i r) (pc S j r') → Follows (pc S' i₁ r₁) (pc S' j₁ r₁') := by
    unfold Follows
    rw [if_congr hF rfl rfl]
    split_ifs
    · exact (P.linked _ _ _ _ _ _ H'.piece H.piece G'.piece G.piece).2.1
    · exact (P.linked _ _ _ _ _ _ H.piece H'.piece G.piece G'.piece).2.1
  have hr' : ((∃ x y, r₁ = .central x y) ∧ ∃ x y, r₁' = .central x y) ∨ (isRing r₁ = true ∧ isRing r₁' = true ∧ r₁.address = r₁'.address ∧ (pc S' i₁ r₁).first = (pc S' j₁ r₁').first) := by
    refine hr.imp (fun h => ⟨m2.1 h.1, m2'.1 h.2⟩) fun h => ⟨m1.1 h.1, m1'.1 h.2.1, ?_⟩
    rcases T.follow (n := a.2.1) (b := a.2.2) (m := c.2.1) (c := c.2.2) ha hc e1 with hk | hk
    · obtain rfl : i₁ = j₁ := Option.some.inj (G.1.symm.trans (hk ▸ G'.1))
      obtain rfl : r₁ = r₁' := Option.some.inj (G.2.symm.trans G'.2)
      exact ⟨rfl, rfl⟩
    · have := link hk
      unfold Follows Wiring.Joined at this
      rw [request_eq, request_eq] at this
      split_ifs at this
      · exact ⟨this.2.2.1.symm, this.2.2.2.1.symm⟩
      · exact ⟨this.2.2.1, this.2.2.2.1⟩
  obtain ⟨N₁, w', δ', s', e', s₁', e₁', T'⟩ := two_of P.fits.2 G G' hr'
  rw [← if_congr m2 rfl rfl, ← m3] at T'
  exact T.move T' P.twins.isSome (front_same P.fits.1 P.fits.2 P.data P.head hC H G) (front_same P.fits.1 P.fits.2 P.data P.head hC H' G') link (n := a.2.1) (b := a.2.2) (m := c.2.1) (c := c.2.2)
    ha hc ha' hc' e1 (up_same P.twins ha ha' _) (up_same P.twins hc hc' _)

/-- **The neighbour over the crossed side is the same.** -/
theorem crossed_same (P : Pair S S' η Z N) (hC : Closed S Z) {a c : Spot} (h : To S a 1 c) : To S' a 1 c := by
  obtain ⟨t, ha, hc⟩ := h
  obtain ⟨i, r, j, r', H, H', hm⟩ := mate P.fits.1 ha hc
  obtain ⟨t', ha', -⟩ := P.twins.shape a ha
  obtain ⟨u', hc', -⟩ := P.twins.shape c hc
  have back : ST1.across S.map.1.val 1 (ST1.across S.map.1.val 1 t) = t := P70.across_involutive S.map.1.val 1 t
  rcases hm with ⟨hf, hk⟩ | hr
  · exact (inner_same P.fits.1 P.fits.2 P.data H.req hf rfl hk.symm fun u _ h1 => absurd h1 (by unfold side; split_ifs <;> decide)).1 ⟨t, ha, hc⟩
  · refine ⟨t', ha', ?_⟩
    rw [hc']; congr 1
    cases e1 : up S (if ∃ x y, r = .central x y then true else addressBlue r.address) t with
    | true => exact ring_up P hC ha hc ha' hc' H H' hr e1
    | false =>
      have hr' : ((∃ x y, r' = .central x y) ∧ ∃ x y, r = .central x y) ∨ (isRing r' = true ∧ isRing r = true ∧ r'.address = r.address ∧ (pc S j r').first = (pc S i r).first) :=
        hr.imp And.symm fun h => ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩
      have hβ : (if ∃ x y, r' = .central x y then true else addressBlue r'.address) = if ∃ x y, r = .central x y then true else addressBlue r.address := by
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2, h3, -⟩
        · rw [ite_eq_left h1, ite_eq_left h2]
        · rw [ite_eq_right (by rintro ⟨x, y, rfl⟩; cases h2), ite_eq_right (by rintro ⟨x, y, rfl⟩; cases h1), h3]
      have e2 : up S (if ∃ x y, r' = .central x y then true else addressBlue r'.address) (ST1.across S.map.1.val 1 t) = true := by
        rw [hβ]
        obtain ⟨N₀, w, δ, s, e, s₁, e₁, T⟩ := two_of P.fits.1 H H' hr
        obtain ⟨j₀, -, a3⟩ := (T.one.flag a.2.1 a.2.2 t).1 ha
        rw [(read_up T.loop a3).1, e1] at a3
        have h1 := T.loop.flip' j₀
        rw [a3] at h1
        exact (read_up T.loop h1.symm).1.symm
      have h2 := ring_up P hC hc (hc := by rw [back]; exact ha) hc' ha' H' H hr' e2
      rw [h2]; exact (P70.across_involutive S'.map.1.val 1 u').symm
end CriticalFK.P2247
