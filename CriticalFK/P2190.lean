import CriticalFK.P2190Same

/-! P2190: **the places of x are the places of y**. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2190
open I01 P701 P1621 P1622 P598 P1998 P1995 P2067 P2069 P2114 P1645
open P1153 (path)

/-- The text of `P2114.Gap7` since its correction (premise 0 < m). -/
def Gap7New : Prop := ∀ (v v' : SurfaceInput) (D D' : K13.Data) (V V' : S12.Address → K13.Visit) (z a : ℂ) (ha : a ≠ 0) (m : ℕ) (φ : S12.Address → S12.Address) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0),
  Ready v D V → Ready v' D' V' → Function.Injective v.2.1.1.1.2 → affineSphere z a D'.2 = D.2 → Partners m (reframe z a v) v' φ θ → 0 < m →
  ∃ g, Twinned v v' (fun d c => (P1991.move z a ha).symm (ringPath v D V d c)) (ringPath v' D' V') m φ θ g

/-! ### One point in many sets -/

theorem only_uniq {q q' : ST1.Sphere} {ι : Type} {P : ι → Prop} {A : ι → Set ST1.Sphere} (h : Only q P A) (h' : Only q' P A) : q = q' := (h' q).1 ((h q).2 rfl)

theorem only_iff {q : ST1.Sphere} {ι ι' : Type} {P : ι → Prop} {A : ι → Set ST1.Sphere} {P' : ι' → Prop} {A' : ι' → Set ST1.Sphere} (e : ι ≃ ι') (hP : ∀ i, P' (e i) ↔ P i) (hA : ∀ i, P i → A' (e i) = A i) :
    Only q P A ↔ Only q P' A' := by
  refine forall_congr' fun q' => iff_congr ?_ Iff.rfl
  constructor
  · intro h i hi
    obtain ⟨i,rfl⟩ := e.surjective i
    rw [hA i ((hP i).1 hi)]; exact h i ((hP i).1 hi)
  · intro h i hi
    rw [← hA i hi]; exact h _ ((hP i).2 hi)

theorem only_move {z a : ℂ} (ha : a ≠ 0) {q : ST1.Sphere} {ι : Type} {P : ι → Prop} {A B : ι → Set ST1.Sphere} (h : Only q P A) (hB : ∀ i, B i = affineSphere z a ⁻¹' A i) : Only ((P1991.move z a ha).symm q) P B := fun q' => by
  simp only [hB, mem_preimage, ← P1991.move_apply ha]
  rw [h, Homeomorph.eq_symm_apply]

section
variable {v v' : SurfaceInput} {D D' : K13.Data} {V V' : S12.Address → K13.Visit} {z a : ℂ} (ha : a ≠ 0) {m : ℕ} {φ : S12.Address → S12.Address} {θ : S12.Address → ℝ≥0 ≃o ℝ≥0}

theorem ix_side (k : Fin 2) : ix (if k = 0 then F14.Side.left else .right) = k := by fin_cases k <;> rfl

/-- Births of partners. -/
theorem births (P : Partners m (reframe z a v) v' φ θ) {b : S12.Address} (hb : Encodable.encode b < m) {n : ℕ} {s : F14.Side} {τ : ℝ≥0} {f : Bool} {L : ℝ} (h : Kid v b n s τ f L) :
    ∃ n' L', Kid v' (φ b) n' s (θ b τ) f L' ∧ core .marks v' (kid (φ b) n') = core .marks (reframe z a v) (kid b n) ∧ (nodeAt v' (kid (φ b) n')).map signOf = (nodeAt v (kid b n)).map signOf := by
  obtain ⟨h1,c,h2,h3,h4⟩ := h
  obtain ⟨n',k1,k2,k3⟩ := (P.route b hb).kids n (ix s) τ h1
  obtain ⟨_,c',-,g2,-⟩ := id k1
  replace k3 : (nodeAt v' (kid (φ b) n')).map signOf = (nodeAt v (kid b n)).map signOf := k3
  have e := k3
  rw [g2, h2] at e
  exact ⟨n',perimOf c',⟨k1,c',g2,(congrArg Prod.fst (Option.some.inj e)).trans h3,rfl⟩,k2,k3⟩

theorem births' (R' : Ready v' D' V') (P : Partners m (reframe z a v) v' φ θ) {b : S12.Address} (hb : Encodable.encode b < m) {n' : ℕ} {s : F14.Side} {τ : ℝ≥0} {f : Bool} {L' : ℝ}
    (h : Kid v' (φ b) n' s (θ b τ) f L') : ∃ n L, Kid v b n s τ f L := by
  obtain ⟨n,k1,-⟩ := (P.route b hb).kids' n' (ix s) τ h.1
  obtain ⟨_,c,-,g2,-⟩ := id k1
  obtain ⟨n₁,L₁,j,-⟩ := births P hb (⟨k1,c,g2,rfl,rfl⟩ : Kid v b n s τ c.2.1 (perimOf c))
  obtain ⟨-,-,-,e,-⟩ := kid_uniq R' h j (.inr rfl)
  exact ⟨n,_,k1,c,g2,e.symm,rfl⟩

/-- **Partners among the rings run through the same arcs.** -/
theorem pair_match (R : Ready v D V) (R' : Ready v' D' V') (hi : Function.Injective v.2.1.1.1.2) (hroot : affineSphere z a D'.2 = D.2) (P : Partners m (reframe z a v) v' φ θ) (hm : 0 < m)
    {d d' : S12.Address} (h : RingPair v v' m φ θ d d') : ∃ f, RingMatch (fun c => (P1991.move z a ha).symm (ringPath v D V d c)) (ringPath v' D' V' d') f := by
  have F := R.facts
  have F' := R'.facts
  have T := R.toured
  have T' := R'.toured
  have M := (T.ready F).tour.met
  have M' := (T'.ready F').tour.met
  rcases h with ⟨rfl,rfl⟩ | ⟨b,n,n',s,τ,L,L',hb,rfl,rfl,h1,h2⟩
  · have hC := (P.route [] (by simpa using hm)).cell.trans (P1991.core_reframe ha hi [])
    rw [P.blue] at hC
    exact ring_tours T T' ha (whole_of T.tour.blue) (whole_of T'.tour.blue) M M' hroot hC rfl
  obtain ⟨n₁,L₁,j1,j2,j3⟩ := births P hb h1
  obtain ⟨rfl,-⟩ := kid_uniq R' h2 j1 (.inr rfl)
  have hC := j2.trans (P1991.core_reframe ha hi (kid b n))
  obtain ⟨b1,c,g1,g2,-⟩ := h1
  obtain ⟨b2,c',g1',g2',-⟩ := h2
  rw [g1, g1'] at j3
  have hs : signOf c' = signOf c := Option.some.inj j3
  have ht : turned v' (kid (φ b) n') = turned v (kid b n) := by
    unfold turned
    rw [ite_eq_right (kid_ne _ _), ite_eq_right (kid_ne _ _)]
    have lb : ∀ {w : SurfaceInput} {x r}, nodeAt w x = some r → P1867.leftBit w.1 x = !(signOf r).2 := fun {w x r} hr => by
      unfold P1867.leftBit; rw [P2036.nodeAt_inr hr]; rfl
    rw [lb g1, lb g1', hs]
  refine ring_tours T T' ha (enters_kid F T b1 g1 g2) (enters_kid F' T' b2 g1' g2') M M' ?_ hC ht
  have route := P.route b hb
  have h0 : 0 < τ := by obtain ⟨_,_,-,-,-,h,-⟩ := b1; exact h
  have hal : Alive (reframe z a v) b τ := by obtain ⟨p,_,h,-,-,-,h4,-⟩ := b1; exact ⟨p,h,h4⟩
  refine (track_only F T h0 hal _).1 fun s t hs ht' hat => ?_
  have h0' : 0 < θ b τ := by have := (θ b).lt_iff_lt.2 h0; rwa [show θ b 0 = 0 from map_bot (θ b)] at this
  have := (track_only F' T' h0' (alive_same route hal) _).2 rfl (θ b s) (θ b t) ((θ b).lt_iff_lt.2 hs) ((θ b).lt_iff_lt.2 ht') (alive_same route hat)
  rw [route.trunk s t (hs.trans ht') (fun p hp => by obtain ⟨p',q1,q2⟩ := hat; cases Option.some.inj (q1.symm.trans hp); exact q2), P1991.trunk_reframe ha hi] at this
  exact this

/-- The partner of a ring is unique. -/
theorem pair_uniq (R : Ready v D V) (R' : Ready v' D' V') {d d₁ d₂ : S12.Address} (h : RingPair v v' m φ θ d d₁) (h' : RingPair v v' m φ θ d d₂) : d₁ = d₂ := by
  rcases h with ⟨rfl,rfl⟩ | ⟨b,n,n',s,τ,L,L',hb,rfl,rfl,h1,h2⟩ <;> rcases h' with ⟨e,rfl⟩ | ⟨b',n₁,n₁',s',τ',L₁,L₁',hb',e,rfl,h1',h2'⟩
  · rfl
  · exact absurd e.symm (kid_ne _ _)
  · exact absurd e (kid_ne _ _)
  · obtain ⟨rfl,rfl⟩ := kid_inj2 e
    obtain ⟨-,-,rfl,-⟩ := kid_uniq R h1 h1' (.inl rfl)
    rw [(kid_uniq R' h2 h2' (.inr rfl)).1]

theorem alive_iff (P : Partners m (reframe z a v) v' φ θ) {b : S12.Address} (hb : Encodable.encode b < m) (t : ℝ≥0) : Alive v' (φ b) (θ b t) ↔ Alive v b t := by
  obtain ⟨p,p',g1,g2,-,-,g3,-⟩ := (P.route b hb).nodes
  constructor
  · rintro ⟨q,h1,h2⟩
    cases Option.some.inj (g2.symm.trans h1)
    exact ⟨p,g1,(g3 t).1 h2⟩
  · rintro ⟨q,h1,h2⟩
    cases Option.some.inj ((show nodeAt v b = some p from g1).symm.trans h1)
    exact ⟨p',g2,(g3 t).2 h2⟩

theorem trunk_partner (P : Partners m (reframe z a v) v' φ θ) {b : S12.Address} (hb : Encodable.encode b < m) {s t : ℝ≥0} (hst : s < t) (ht : Alive v b t) :
    trunk .marks v' (φ b) (θ b s) (θ b t) = trunk .marks (reframe z a v) b s t :=
  (P.route b hb).trunk s t hst fun p hp => by obtain ⟨p',q1,q2⟩ := ht; cases Option.some.inj (q1.symm.trans hp); exact q2

/-- The point of the trunk of w at the time τ. -/
def Spot (w : SurfaceInput) (b : S12.Address) (τ : ℝ≥0) (q : ST1.Sphere) : Prop := Only q (fun t : ℝ≥0 × ℝ≥0 => t.1 < τ ∧ τ < t.2 ∧ Alive w b t.2) fun t => trunk .marks w b t.1 t.2

/-- **The two surfaces have in common what `Duo` asks.** -/
theorem duo_of (R : Ready v D V) (R' : Ready v' D' V') (hi : Function.Injective v.2.1.1.1.2) (hroot : affineSphere z a D'.2 = D.2) (P : Partners m (reframe z a v) v' φ θ) (hm : 0 < m) :
    ∃ g, Duo v v' (fun d c => (P1991.move z a ha).symm (ringPath v D V d c)) (ringPath v' D' V') (Spot (reframe z a v)) (Spot v') m φ θ g := by
  have hg : ∀ d, ∃ f, ∀ d', RingPair v v' m φ θ d d' → RingMatch (fun c => (P1991.move z a ha).symm (ringPath v D V d c)) (ringPath v' D' V' d') f := fun d => by
    by_cases h : ∃ d', RingPair v v' m φ θ d d'
    · obtain ⟨d',h⟩ := h
      obtain ⟨f,hf⟩ := pair_match ha R R' hi hroot P hm h
      exact ⟨f,fun d₂ h₂ => pair_uniq R R' h h₂ ▸ hf⟩
    · exact ⟨id,fun d' h' => absurd ⟨d',h'⟩ h⟩
  choose g hg using hg
  have t0 : ∀ b, θ b 0 = 0 := fun b => map_bot (θ b)
  have p0 : ∀ b t, 0 < θ b t ↔ 0 < t := fun b t => by have := (θ b).lt_iff_lt (x := 0) (y := t); rwa [t0] at this
  refine ⟨g,?_⟩
  constructor
  · intro d d' c c' hd hd' hc hc' e
    have e := (P1991.move z a ha).symm.injective e
    by_cases h : d = d'
    · subst h; exact ⟨rfl,R.apart.once d hd hc hc' e⟩
    · exact absurd e (R.apart.rings d d' hd hd' h c hc c' hc')
  · intro d d' c c' hd hd' hc hc' e
    by_cases h : d = d'
    · subst h; exact ⟨rfl,R'.apart.once d hd hc hc' e⟩
    · exact absurd e (R'.apart.rings d d' hd hd' h c hc c' hc')
  · intro b p n s τ L hp hk
    obtain ⟨d,c,h1,h2⟩ := R.land.jump b p n s τ L hp hk
    exact ⟨_,⟨d,c,h1,rfl⟩,only_move ha h2 fun t => P1991.trunk_reframe ha hi b t.1 t.2⟩
  · intro b p n s τ L hp hk
    obtain ⟨d,c,h1,h2⟩ := R'.land.jump b p n s τ L hp hk
    exact ⟨_,⟨d,c,h1,rfl⟩,h2⟩
  · exact P.blue
  · exact P.red
  · exact fun d d' h => hg d d' h
  · intro b p p' hb hp hp' s
    obtain ⟨q,q',g1,g2,-,-,g3,-⟩ := (P.route b hb).nodes
    cases Option.some.inj (hp.symm.trans g1)
    cases Option.some.inj (hp'.symm.trans g2)
    exact g3 s
  · intro b n s τ f L hb h
    obtain ⟨n',L',k,-⟩ := births P hb h
    exact ⟨n',L',k⟩
  · intro b n' s τ f L' hb h
    exact births' R' P hb h
  · intro b n s τ f L hb hk h
    obtain ⟨n',e,k⟩ := P.kids b n hb hk
    obtain ⟨n₁,L₁,j,-⟩ := births P hb h
    obtain rfl : n' = n₁ := R'.fine.apart _ _ _ _ _ _ (k _ _ h.1) j.1
    exact ⟨n',L₁,e,j⟩
  · intro b τ q hb _ _
    refine only_iff ((θ b).toEquiv.prodCongr (θ b).toEquiv) (fun t => ?_) fun t ht => ?_
    · exact and_congr (θ b).lt_iff_lt (and_congr (θ b).lt_iff_lt (alive_iff P hb t.2))
    · exact trunk_partner P hb (ht.1.trans ht.2.1) ht.2.2
  · exact fun b τ q q' h h' => only_uniq h h'
  · intro b p p' hb hp hp'
    obtain ⟨q,q',g1,g2,-,g3,-⟩ := (P.route b hb).nodes
    cases Option.some.inj (hp.symm.trans g1)
    cases Option.some.inj (hp'.symm.trans g2)
    by_cases h : sourceOf p = 0
    · exact .inl ⟨by simp [srcOf, h],by simp [srcOf, g3.2 h]⟩
    · obtain ⟨d,c,h1,h2⟩ := R.land.source b p hp h
      obtain ⟨d',c',h1',h2'⟩ := R'.land.source (φ b) p' hp' fun h' => h (g3.1 h')
      have k := (only_iff (P := fun t : ℝ≥0 => 0 < t ∧ Alive v b t) (P' := fun t : ℝ≥0 => 0 < t ∧ Alive v' (φ b) t) (A := fun t => trunk .marks (reframe z a v) b 0 t) (A' := fun t => trunk .marks v' (φ b) 0 t) (θ b).toEquiv
        (fun t => and_congr (p0 b t) (alive_iff P hb t))
        (fun t ht => by have := trunk_partner P hb ht.1 ht.2; rwa [t0] at this)).1 (only_move ha h2 fun t => P1991.trunk_reframe ha hi b 0 t)
      exact .inr ⟨_,⟨d,c,h1,rfl⟩,⟨d',c',h1',only_uniq h2' k⟩⟩
  · intro b p p' hb hp hp'
    obtain ⟨d,c,h1,h2⟩ := R.land.aim b p hp
    obtain ⟨d',c',h1',h2'⟩ := R'.land.aim (φ b) p' hp'
    have k := (only_iff (P := fun t : ℝ≥0 => Alive v b t) (P' := fun t : ℝ≥0 => Alive v' (φ b) t) (A := fun t => rest .marks (reframe z a v) b t) (A' := fun t => rest .marks v' (φ b) t) (θ b).toEquiv
      (fun t => alive_iff P hb t) (fun t ht => rest_same (P.route b hb) ht)).1 (only_move ha h2 fun t => P1991.rest_reframe ha hi b t)
    exact ⟨_,⟨d,c,h1,rfl⟩,⟨d',c',h1',only_uniq h2' k⟩⟩
end

/-- A ring which is seen at a caller with a number below m has a partner. -/
theorem partner_of {v v' : SurfaceInput} {P P' : S12.Address → ℝ → ST1.Sphere} {Q Q' : S12.Address → ℝ≥0 → ST1.Sphere → Prop} {m : ℕ} {φ : S12.Address → S12.Address} {θ : S12.Address → ℝ≥0 ≃o ℝ≥0}
    {g : S12.Address → ℝ → ℝ} (U : Duo v v' P P' Q Q' m φ θ g) {b : S12.Address} {l : At} {H : ℝ} {d : S12.Address} {c : ℝ} (h : Here v b l H d c) (hb : Encodable.encode b < m) : ∃ d', RingPair v v' m φ θ d d' := by
  have ring : ∀ {b n s τ L}, Encodable.encode b < m → Kid v b n s τ true L → ∃ d', RingPair v v' m φ θ (kid b n) d' := fun {b n s τ L} hb hk => by
    obtain ⟨n',L',k⟩ := U.birth b n s τ true L hb hk
    exact ⟨_,.inr ⟨b,n,n',s,τ,L,L',hb,rfl,rfl,hk,k⟩⟩
  induction h with
  | blue => exact ⟨[],.inl ⟨rfl,rfl⟩⟩
  | red => exact ⟨[],.inl ⟨rfl,rfl⟩⟩
  | whole h _ _ => exact ring ((P1991.encode_kid _ _).trans_lt hb) h
  | start _ _ _ ih => exact ih hb
  | ring _ h _ _ => exact ring hb h
  | stay _ _ _ _ _ ih => exact ih hb
  | born _ _ _ _ _ ih => exact ih ((P1991.encode_kid _ _).trans_lt hb)

/-- **The gap, with the premise 0 < m.** -/
theorem Gap7New_of : Gap7New := by
  intro v v' D D' V V' z a ha m φ θ R R' hi hroot N hm
  obtain ⟨g,U⟩ := duo_of ha R R' hi hroot N hm
  refine ⟨g,?_⟩
  set P : S12.Address → ℝ → ST1.Sphere := fun d c => (P1991.move z a ha).symm (ringPath v D V d c)
  set P' := ringPath v' D' V'
  have pt : ∀ {d d' c}, RingPair v v' m φ θ d d' → c ∈ Ioo (0:ℝ) 1 → P' d' (g d c) = P d c ∧ g d c ∈ Ioo (0:ℝ) 1 := fun h hc =>
    ⟨ring_point (U.ring _ _ h) (U.sep.inj (pair_rings h).1) ⟨hc.1.le,hc.2.le⟩,ring_maps' (U.ring _ _ h) hc⟩
  -- a common point is a point of partners
  have key : ∀ {b l H d c l' H'}, Encodable.encode b < m → Here v b l H d c → Place v' P' (φ b) l' H' (P d c) → ∃ d', RingPair v v' m φ θ d d' ∧ Here v' (φ b) l' H' d' (g d c) := fun {b l H d c l' H'} hb h h' => by
    obtain ⟨d',hd⟩ := partner_of U h hb
    obtain ⟨d₁,c₁,k1,k2⟩ := h'
    have r := (here_rim R h).1
    have r' := (here_rim R' k1).1
    obtain ⟨a1,a2⟩ := pt hd r.2
    obtain ⟨rfl,rfl⟩ := U.sep' _ _ _ _ r'.1 (pair_rings hd).2 r'.2 a2 (k2.trans a1.symm)
    exact ⟨d₁,hd,k1⟩
  constructor
  · intro d d' h
    have r := pair_rings h
    exact ⟨U.ring d d' h,ring_cont (U.ring d d' h) (U.sep.inj r.1) (U.sep'.inj r.2)⟩
  · intro b l H d c hb h
    obtain ⟨H',h'⟩ := (place_same U R R' b hb l).fwd H _ ⟨d,c,h,rfl⟩
    exact ⟨H',key hb h h'⟩
  · intro b l H' d' c' hb h
    obtain ⟨H,d,c,k1,k2⟩ := (place_same U R R' b hb l).back H' _ ⟨d',c',h,rfl⟩
    obtain ⟨d₁,j1,j2⟩ := key hb k1 ⟨d',c',h,k2.symm⟩
    have r := (here_rim R k1).1
    obtain ⟨a1,a2⟩ := pt j1 r.2
    have r' := (here_rim R' h).1
    obtain ⟨rfl,rfl⟩ := U.sep' _ _ _ _ r'.1 (pair_rings j1).2 r'.2 a2 (k2.symm.trans a1.symm)
    exact ⟨H,d,c,j1,rfl,k1⟩
  · intro b l H₁ d₁ c₁ H₂ d₂ c₂ H₁' d₁' H₂' d₂' hb h1 h2 p1 p2 h1' h2'
    exact (place_same U R R' b hb l).order _ _ _ _ _ _ ⟨_,_,h1,rfl⟩ ⟨_,_,h2,rfl⟩ ⟨_,_,h1',(pt p1 (here_rim R h1).1.2).1⟩ ⟨_,_,h2',(pt p2 (here_rim R h2).1.2).1⟩
  · intro b p p' hb hp hp'
    rcases U.source b p p' hb hp hp' with h | ⟨q,⟨d,c,h1,rfl⟩,h2⟩
    · exact .inl h
    · obtain ⟨d',k1,k2⟩ := key hb h1 h2
      exact .inr ⟨d,d',c,k1,h1,k2⟩
  · intro b p p' hb hp hp'
    obtain ⟨q,⟨d,c,h1,rfl⟩,h2⟩ := U.aim b p p' hb hp hp'
    obtain ⟨d',k1,k2⟩ := key hb h1 h2
    exact ⟨d,d',c,k1,h1,k2⟩

theorem Gap7_of : CriticalFK.P2114.Gap7 := Gap7New_of

end CriticalFK.P2190
#print axioms CriticalFK.P2190.Gap7_of
