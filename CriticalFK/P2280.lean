import CriticalFK.P2280Shape

/-! P2280: **the doors of a bridge** (`P2246.Gap5`). In both scenes the bridge uses up the same two labels p, q, the two sides of one edge, on the same side (`same_ends`): the raw rows name them, and they are open (`open_of_eaten`).
A new pair a, b behind the bridge: a, b were the outer neighbours of p, q (survivor), or the inner ones (child). All these corners are one point, so `Corners` of the frontier of the bridge carries them to S'. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2280
open I01 S03 P1856 P2051 P2052 P2129 P2246

/-- The row of a port and a jump: the same label of the same input port in both scenes. -/
theorem same_port {S S' : Scene} (hF : S.Fit) (hF' : S'.Fit) (hD : S.data = S'.data) {η Z N} (T : Twins S S' η Z N) {a : Spot} {u : Fl S} {u' : Fl S'}
    (h : S.flag a = some u) (h' : S'.flag a = some u') (ho : ∃ y p, Open S a y p) {F y : ℕ} (hk : Bridge S F) (H : ∃ n, (label S u,n) ∈ port S F false y) :
    ∃ n, (label S' u',n) ∈ port S' F false y := by
  obtain ⟨y₁, q, u₁, h1, h2⟩ := ho
  obtain rfl := Option.some.inj (h.symm.trans h1)
  obtain ⟨p, h3⟩ := H
  obtain rfl := zero_pos hF (.inl hk) h3
  obtain ⟨u₂, h4, h5⟩ := ((T.rigid a.1).rim a.2.1 a.2.2 y₁ q).1 ⟨u, h, out_rim S h2⟩
  obtain rfl := Option.some.inj (h'.symm.trans h4)
  have hz := (mem_values (rev := transportReversed (port S a.1 true y₁) (port S F false y))).2 ⟨_, _, _, h2, h3, rfl⟩
  obtain ⟨j, r, g1, g2⟩ := row_of hF (K19.plain_of hF) hz
  obtain ⟨j', -, g3, g4⟩ := row_same hD j
  obtain ⟨g5, g6⟩ := row_back hF' (g3.trans g1)
  rw [g4, g2] at g6
  obtain ⟨v, a₀, b₀, k1, k2, k3⟩ := mem_values.1 g6
  obtain rfl := zero_pos hF' (.inl (bridge_iff hD hk)) k2
  obtain rfl : q = a₀ := by split_ifs at k3 <;> push_cast at k3 <;> omega
  obtain rfl := T.facts'.portOne _ _ _ _ _ (out_rim S' k1) h5
  exact ⟨0, k2⟩

/-- The base after t begins where the base of t ends. -/
theorem org_next {S : Scene} {D : EmbeddedDisk S.map} (hD : P659.Located D) {t u : Fl S} (h : Cyc D.boundary (label S t) (label S u)) :
    org S u = S.real.placement (sideOrigin S.map (tutteFlip S.map (bs S.map t))) := by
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
  rw [← P656.sideNumber_injective e1, ← P656.sideNumber_injective e2] at hv
  exact congrArg S.real.placement hv

section two
variable {S S' : Scene} {η : ℝ} {Z : Set ℂ} {N : ℕ}

/-- **The bridge uses up the same two labels in both scenes, on the same side.** -/
theorem same_ends (H : Pair S S' η Z N) {E : ℕ} (hE : Bridge S E) {σ σ' : F14.Side} {p' q' : ℕ} {ap aq : Spot} {tp tq : Fl S} {tp' tq' : Fl S'}
    (hp : S.flag ap = some tp) (hq : S.flag aq = some tq) (hp' : S'.flag ap = some tp') (hq' : S'.flag aq = some tq')
    (W : Shape S E σ (label S tp) (label S tq)) (W' : Shape S' E σ' p' q') : p' = label S' tp' ∧ q' = label S' tq' := by
  have hne : label S' tp' ≠ label S' tq' := fun h => W.cut.gone.1 ((label_iff H.twins hp hq hp' hq').2 h)
  have take : ∀ {v y}, (∃ n, (v,n) ∈ port S E false y) → Takes S E v := fun ⟨n, h⟩ => ⟨.inl hE, _, n, h⟩
  have mv : ∀ {a t t'}, S.flag a = some t → S'.flag a = some t' → ∀ {y}, (∃ n, (label S t,n) ∈ port S E false y) → ∃ n, (label S' t',n) ∈ port S' E false y :=
    fun h h' _ g => same_port H.fits.1 H.fits.2 H.data H.twins h h' (open_of_eaten H.fits.1 hE h (take g)) hE g
  have y0 : P1793.sd 0 = .left := rfl
  have y1 : P1793.sd 1 = .right := rfl
  have pp := fun y g => (W'.ports y _).1 (mv hp hp' (y := y) ((W.ports y _).2 g))
  have qq := fun y g => (W'.ports y _).1 (mv hq hq' (y := y) ((W.ports y _).2 g))
  have p0 := pp 0; have p1 := pp 1; have q0 := qq 0; have q1 := qq 1
  rw [y0] at p0 q0
  rw [y1] at p1 q1
  cases σ <;> cases σ' <;> simp at p0 p1 q0 q1 <;> clear pp qq mv take
  all_goals (refine ⟨?_, ?_⟩ <;> grind)

/-- One corner of the frontier of the bridge goes over to S'. -/
theorem carry {P : ST1.Sphere} {E : ℕ} (C : Corners S S' η P E) {a b : Spot} {t u : Fl S} {t' u' : Fl S'} (W : Two S S' a b t u t' u') (d : Bool)
    (hP : corner S d t u = P) (h : Beside S E d (label S t) (label S u)) (hf : label S' t' ∈ front S' E) :
    Beside S' E d (label S' t') (label S' u') ∨ Worse S S' η P E := C d a b t u t' u' W hP h hf

/-- `Passes` in the direction true: b follows a behind the bridge. -/
theorem pass (hη : 0 ≤ η) (H : Pair S S' η Z N) {P : ST1.Sphere} {E : ℕ} (hZ : Room Z P (20 * η)) (hE : Bridge S E) (C : Corners S S' η P E) (c : Bool)
    {a b : Spot} {t u : Fl S} {t' u' : Fl S'} (W : Two S S' a b t u t' u') (hP : org S u = P) (hn : Cyc (rear S E c) (label S t) (label S u))
    (ho : ¬ Cyc (front S E) (label S t) (label S u)) : Cyc (rear S' E c) (label S' t') (label S' u') ∨ Worse S S' η P E := by
  have hF := H.fits.1
  have T := H.twins
  obtain ⟨σ, p, q, X⟩ := shape hF hE
  obtain ⟨σ', p', q', X'⟩ := shape H.fits.2 (bridge_iff H.data hE)
  obtain ⟨D, hD, hf⟩ := X.loc
  have hx := P1118.located_exact hD
  have mp : p ∈ front S E := X.cut.mem.2 (.inr (.inr (.inl rfl)))
  have mq : q ∈ front S E := X.cut.mem.2 (.inr (.inr (.inr rfl)))
  obtain ⟨tp, rfl⟩ : ∃ tp : Fl S, label S tp = p := rim_base hx (hf ▸ mp)
  obtain ⟨tq, rfl⟩ : ∃ tq : Fl S, label S tq = q := rim_base hx (hf ▸ mq)
  -- the two sides of one edge
  have fl : tutteFlip S.map (bs S.map tq) = bs S.map tp ∧ tutteFlip S.map (bs S.map tp) = bs S.map tq := by
    obtain ⟨A, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := X.edge
    · have e1 : bs S.map tp = A := P656.sideNumber_injective e1
      have e2 : bs S.map tq = tutteFlip S.map A := P656.sideNumber_injective e2
      rw [e1, e2, P70.tutteFlip_involutive]; exact ⟨rfl, rfl⟩
    · have e1 : bs S.map tq = A := P656.sideNumber_injective e1
      have e2 : bs S.map tp = tutteFlip S.map A := P656.sideNumber_injective e2
      rw [e1, e2, P70.tutteFlip_involutive]; exact ⟨rfl, rfl⟩
  have oq : ∀ {v}, Cyc (front S E) (label S tq) (label S v) → org S v = org S tp := fun h => by
    rw [org_next hD (hf ▸ h), fl.1]; rfl
  have op : ∀ {v}, Cyc (front S E) (label S tp) (label S v) → org S v = org S tq := fun h => by
    rw [org_next hD (hf ▸ h), fl.2]; rfl
  -- a triangle near P has a place
  have spot : ∀ {v : Fl S}, (∀ x ∈ S.tile v, dist x P ≤ 2 * η) → ∃ (a : Spot) (v' : Fl S'), S.flag a = some v ∧ S'.flag a = some v' := fun {v} h => by
    obtain ⟨x, hx⟩ := tile_nonempty S v
    obtain ⟨a, ha⟩ := T.cover.seen Z T.covers v ⟨x, hx, hZ x (by linarith [h x hx])⟩
    obtain ⟨v', hv', -, -⟩ := T.shape a ha
    exact ⟨a, v', ha, hv'⟩
  have near : ∀ {v w : Fl S}, Cyc (front S E) (label S v) (label S w) → org S w = P → (∀ x ∈ S.tile v, dist x P ≤ 2 * η) ∧ ∀ x ∈ S.tile w, dist x P ≤ 2 * η := fun {v w} h e => by
    have := near_corner (d := true) hF T.fine h
    rwa [show corner S true v w = P from e] at this
  cases c
  · -- the survivor
    obtain ⟨g1, g2⟩ := X.cut.out hn ho
    have e1 : org S tp = P := (oq g2).symm.trans hP
    obtain ⟨ap, tp', hp, hp'⟩ := spot (near g1 e1).2
    obtain ⟨aq, tq', hq, hq'⟩ := spot (near g2 hP).1
    obtain ⟨rfl, rfl⟩ := same_ends H hE hp hq hp' hq' X X'
    rcases carry C ⟨hp, W.one, hp', W.one'⟩ false e1 g1 (X'.cut.mem.2 (.inr (.inr (.inl rfl)))) with k1 | k1
    · rcases carry C ⟨hq, W.two, hq', W.two'⟩ true hP g2 (X'.cut.mem.2 (.inr (.inr (.inr rfl)))) with k2 | k2
      · exact .inl (X'.cut.out_back k1 k2)
      · exact .inr k2
    · exact .inr k1
  · -- the child
    obtain ⟨g1, g2⟩ := X.cut.kid hn ho
    have e1 : org S tq = P := (op g2).symm.trans hP
    obtain ⟨aq, tq', hq, hq'⟩ := spot (near g1 e1).2
    obtain ⟨ap, tp', hp, hp'⟩ := spot (near g2 hP).1
    obtain ⟨rfl, rfl⟩ := same_ends H hE hp hq hp' hq' X X'
    rcases carry C ⟨hq, W.one, hq', W.one'⟩ false e1 g1 (X'.cut.mem.2 (.inr (.inr (.inr rfl)))) with k1 | k1
    · rcases carry C ⟨hp, W.two, hp', W.two'⟩ true hP g2 (X'.cut.mem.2 (.inr (.inr (.inl rfl)))) with k2 | k2
      · exact .inl (X'.cut.kid_back k1 k2)
      · exact .inr k2
    · exact .inr k1
end two

/-- **The doors of a bridge.** -/
theorem Gap5_of : CriticalFK.P2246.Gap5 := by
  intro _ S S' η Z N hη H _ _ P E c hZ hE _ hC d a a' t u t' u' W hP hn hnew _
  have h0 : ¬ Central S E := by
    rintro ⟨x, y, h⟩
    obtain ⟨n, ε, h'⟩ := hE
    cases h.symm.trans h'
  cases d
  · exact (pass hη H hZ hE (hC h0) c ⟨W.two, W.one, W.two', W.one'⟩ hP hn (hnew h0)).imp id .inr
  · exact (pass hη H hZ hE (hC h0) c W hP hn (hnew h0)).imp id .inr
end CriticalFK.P2280
