import CriticalFK.P2247Ring
import CriticalFK.P2247Root
import CriticalFK.P2247Bridge

/-! P2247: **the contact over the base is the same in both scenes** (`base_same`), if the slots of the two bases are filled alike. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2247
open I01 S03 P1856 P2051 P2052 P2129
open P865 (request_eq isRing)
variable {S S' : Scene} {η : ℝ} {Z : Set ℂ} {N : ℕ}

theorem port_rim {k y : ℕ} {e : ℕ × ℕ} (h : e ∈ port S k true y) : e ∈ P2051.rim S k y := by
  cases hp : S.piece k with
  | none =>
    exfalso
    obtain ⟨-, i, hi, h2⟩ := port_mem h
    rw [h2] at h
    unfold chartInterface at h
    rw [show (finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks)[((i,true,y) : BoundaryPort).1]? = none from (P2138.piece_of hi).symm.trans hp] at h
    simp at h
  | some p =>
    rw [P2128.port_piece hp, ite_eq_left rfl] at h
    unfold P2051.rim
    rw [hp, Option.map_some, Option.getD_some]
    have ring (hr : p.outputs = match p.after with
        | some w => [(p.panel.interface p.outerStart p.outerStop true).filter (fun a => a.1 ∈ w.disk.boundary), p.panel.interface p.outerStart p.outerStop false]
        | none => []) : e ∈ ([p.panel.interface p.outerStart p.outerStop true,p.panel.interface p.outerStart p.outerStop false][y]?).getD [] := by
      rw [hr] at h
      cases ha : p.after with
      | none => simp [ha] at h
      | some w =>
        rw [ha] at h
        match y with
        | 0 => exact (List.mem_filter.1 h).1
        | 1 => exact h
        | y+2 => simp at h
    cases hq : p.request with
    | face a ε => exact ring (by unfold MosaicPiece.outputs; rw [hq]; dsimp only; cases p.after <;> rfl)
    | chunk a ε t u => exact ring (by unfold MosaicPiece.outputs; rw [hq]; dsimp only; cases p.after <;> rfl)
    | _ => exact h

theorem opp_label {x y : Fl S} (h : label S x = label S (opp S y)) : label S y = label S (opp S x) := by
  rcases label_cases S h with e | e
  · rw [← e, opp_opp]
  · have := congrArg (fun t => label S (opp S t)) e
    simp only [opp_opp, opp_seam, label_seam] at this
    exact this

theorem opp_ne (t : Fl S) : label S t ≠ label S (opp S t) := fun h => by
  have h1 : bs S.map (opp S t) = bs S.map t := (P656.sideNumber_injective h).symm
  rw [opp_bs] at h1
  exact P70.tutteFlip_ne S.map _ h1

/-- **A base which a sweep or a terminal disk uses up is not open.** -/
theorem fan_closed (hF : S.Fit) {k i r} (H : Num S k i r) (hf : Fan r) {a t} (ha : S.flag a = some t) (hk : a.1 = k) (hu : bs S.map t ∈ Cs S i r) : ¬ Op S t := by
  rintro ⟨a', y, p, h1, t', h2, h3⟩
  obtain rfl := Option.some.inj (h1.symm.trans h2)
  rw [held_apart hF a' a t h1 ha, hk] at h3
  rcases hf with ⟨n, x, u, rfl⟩ | ⟨n, x, rfl⟩
  · obtain ⟨z, w, W⟩ := H.swept hF
    obtain ⟨-, h4, -⟩ := (W.out _ _ _).1 h3
    have h5 := label_on W.after W.alive h4
    obtain ⟨d, -, h6⟩ := P1312.mem_boundary.1 h5
    exact (W.cons.1 hu).2 ⟨d, P656.sideNumber_injective h6⟩
  · rw [H.ports, ite_eq_left rfl] at h3
    simp [MosaicPiece.outputs, request_eq] at h3

/-- **A label at the position 0 of an input is found again in the other scene.** -/
theorem move (P : Pair S S' η Z N) {c : Spot} {u : Fl S} {u' : Fl S'} (hc : S.flag c = some u) (hc' : S'.flag c = some u') {k y₀ y p : ℕ} (h1 : (label S u,p) ∈ port S c.1 true y₀)
    (h2 : (label S u,0) ∈ port S k false y) (h0 : ∀ v q, (v,q) ∈ port S' k false y → q = 0) : (label S' u',0) ∈ port S' k false y := by
  have hP := K19.plain_of P.fits.1
  set rev := transportReversed (port S c.1 true y₀) (port S k false y) with hrev
  have m1 : ((0:ℕ):ℤ) - (if rev then -1 else 1) * p ∈ transportValues (port S c.1 true y₀) (port S k false y) rev := mem_values.2 ⟨_, p, 0, h1, h2, rfl⟩
  obtain ⟨j, r, g1, g2⟩ := row_of P.fits.1 hP m1
  obtain ⟨j', -, g3, g4⟩ := row_same P.data j
  obtain ⟨g5, g6⟩ := row_back P.fits.2 (g3.trans g1)
  rw [g4, g2, ← hrev] at g6
  obtain ⟨v, a, b, m2, m3, m4⟩ := mem_values.1 g6
  obtain rfl := h0 _ _ m3
  obtain rfl : a = p := by split_ifs at m4 <;> omega
  obtain ⟨u₁, q1, q2⟩ := ((P.twins.rigid c.1).rim c.2.1 c.2.2 y₀ a).1 ⟨u, hc, port_rim h1⟩
  obtain rfl := Option.some.inj (hc'.symm.trans q1)
  rw [P.twins.facts'.portOne _ _ _ _ _ q2 (port_rim m2)]
  exact m3

/-- One of the two bases is used up by its own piece. -/
theorem used_case (P : Pair S S' η Z N) {a c : Spot} {t : Fl S} {t' u' : Fl S'} (ha : S.flag a = some t) (hc : S.flag c = some (opp S t)) (ha' : S'.flag a = some t') (hc' : S'.flag c = some u')
    {i r} (H : Num S a.1 i r) (g : P2045.Side (P1856.rawSides (pc S i r)) t) (hu : bs S.map t ∈ Cs S i r) (su : ∀ k y n, Slot S k y n (label S (opp S t)) → Same S S' k y n) :
    label S' u' = label S' (opp S' t') := by
  have hF := P.fits.1
  have hF' := P.fits.2
  have hu2 : bs S.map (opp S t) ∈ Cs S i r := by rw [opp_bs]; exact cons_flip.2 hu
  obtain ⟨j, r', H', g'⟩ := num_of_flag hc
  have hr : Real r := H.real hF g (by rintro x y rfl; exact hu)
  by_cases hf : Fan r
  · by_cases hk : c.1 = a.1
    · -- both flags lie in the sweep
      have h1 := (inner_same hF hF' P.data H.req hf rfl hk (i := side S t) fun t₁ h1 h2 => by
        obtain rfl := Option.some.inj (ha.symm.trans h1)
        exact ⟨fan_closed hF H hf ha rfl hu, fan_closed hF H hf hc hk hu2⟩).1 ⟨t, ha, hc⟩
      obtain ⟨t₁, h2, h3⟩ := h1
      obtain rfl := Option.some.inj (ha'.symm.trans h2)
      obtain ⟨t₂, h4, -, h5⟩ := P.twins.shape a ha
      obtain rfl := Option.some.inj (ha'.symm.trans h4)
      rw [← h5] at h3
      rw [Option.some.inj (hc'.symm.trans h3)]; rfl
    · -- the other base stands at a slot of the sweep
      have h1 : .inl (opp S t) ∉ Cs S i r := fun h => by
        obtain ⟨c₁, h2, h3⟩ := (H.place _).2 (H.cons_side hF hf h)
        exact hk ((held_apart hF c c₁ _ hc h3).trans h2)
      obtain ⟨y, b, hs⟩ := (H.slot_iff hF hf _).2 ⟨hu2, h1⟩
      have hs' := (su _ _ _ hs c _ _ hc hc').1 hs
      obtain ⟨-, t₁, h2, h3⟩ := ((P.twins.rigid a.1).back a.2.1 a.2.2 y b).1 ⟨rfl, t, ha, hs⟩
      obtain rfl := Option.some.inj (ha'.symm.trans h2)
      exact P.twins.facts'.slotOne _ _ _ _ _ hs' h3
  · have hring : isRing r = true := by rcases hr with h | h | h; exacts [absurd (.inl h) hf, absurd (.inr h) hf, h]
    obtain ⟨n0, ⟨y, hy⟩, hact⟩ := root_out hF H hring (n := a.2.1) (b := a.2.2) ha hu
    -- the other base is open
    have ho : ∃ y p, (label S (opp S t),p) ∈ port S c.1 true y := by
      refine (H'.used_or_open hF g').resolve_left fun hv => ?_
      have hsame : isRing r' = true ∧ r.address = r'.address ∧ (pc S i r).first = (pc S j r').first := by
        by_cases hk : a.1 = c.1
        · obtain rfl : i = j := Option.some.inj (H.1.symm.trans (hk ▸ H'.1))
          obtain rfl : r = r' := Option.some.inj (H.2.symm.trans H'.2)
          exact ⟨hring, rfl, rfl⟩
        · exact (cons_meet hF H H' hk g g' hu2 hv).2
      obtain ⟨-, -, hact'⟩ := root_out hF H' hsame.1 (n := c.2.1) (b := c.2.2) hc hv
      obtain ⟨z, e, -, -, -, -, -, a1, -⟩ := ring_read' hF H hring
      have e1 := hact z a1
      have e2 := hact' z (by rw [← hsame.2.1, ← hsame.2.2]; exact a1)
      rw [opp_opp] at e2
      exact opp_ne t (e2.trans e1.symm)
    obtain ⟨y₀, p, ho⟩ := ho
    obtain ⟨i₁, r₁, G⟩ := num_right P.data H
    have hring' := (kinds P.data H G).1.1 hring
    have h1 := move P hc hc' ho hy fun v q h => (root_in hF' G hring' h).1
    have h2 := (root_in hF' G hring' h1).2 a.2.2 t' (by rw [← n0]; exact ha')
    exact h2.symm

/-- **The neighbour over the base is the same.** -/
theorem base_same (P : Pair S S' η Z N) (hC : Closed S Z) {a c : Spot} {t : Fl S} (ha : S.flag a = some t) (hc : S.flag c = some (opp S t)) (hZ : (S.tile t ∩ IGBlueprint.pt '' Z).Nonempty)
    (st : ∀ k y n, Slot S k y n (label S t) → Same S S' k y n) (su : ∀ k y n, Slot S k y n (label S (opp S t)) → Same S S' k y n) : To S' a (side S t) c := by
  have hF := P.fits.1
  obtain ⟨t', ha', b1, s1⟩ := P.twins.shape a ha
  obtain ⟨u', hc', b2, -⟩ := P.twins.shape c hc
  suffices h : label S' u' = label S' (opp S' t') by
    refine ⟨t', ha', ?_⟩
    rw [hc', label_bit S' h (by rw [b2, opp_bit, opp_bit, b1]), ← s1]; rfl
  obtain ⟨i, r, H, g⟩ := num_of_flag ha
  obtain ⟨j, r', H', g'⟩ := num_of_flag hc
  rcases H.used_or_open hF g with h1 | ⟨y₁, p₁, h1⟩
  · exact used_case P ha hc ha' hc' H g h1 su
  rcases H'.used_or_open hF g' with h2 | ⟨y₂, p₂, h2⟩
  · exact (opp_label (used_case P hc (by rw [opp_opp]; exact ha) hc' ha' H' g' h2 (by rw [opp_opp]; exact st)))
  -- both bases are open: one piece uses them up
  obtain ⟨k, ⟨y, n, y', n', h3, h4⟩ | ⟨⟨x, ε, hq⟩, ⟨y, q, h3⟩, y', q', h4⟩⟩ := hC.used t hZ (open_of ha h1) (open_of hc h2)
  · have h3' := (st _ _ _ h3 a _ _ ha ha').1 h3
    have h4' := (su _ _ _ h4 c _ _ hc hc').1 h4
    obtain ⟨v, g1, g2⟩ := ((P.twins.rigid k).glue y n y' n').1 ⟨t, h3, h4⟩
    rw [P.twins.facts'.slotOne _ _ _ _ _ h4' g2]
    rcases label_cases S' (P.twins.facts'.slotOne _ _ _ _ _ g1 h3') with h | h
    · rw [h]
    · rw [h, opp_seam, label_seam]
  · obtain ⟨m, G⟩ := num_of_request hq
    obtain ⟨A, hA⟩ := bridge_in hF G
    obtain ⟨m', r₁, G'⟩ := num_right P.data G
    obtain ⟨x', ε', rfl⟩ := (kinds P.data G G').2.2.2.1.1 ⟨_, _, rfl⟩
    obtain ⟨A', hA'⟩ := bridge_in P.fits.2 G'
    obtain rfl := (hA _ _ _ h3).1
    obtain rfl := (hA _ _ _ h4).1
    have k1 := (hA' _ _ _ (move P ha ha' h1 h3 fun v q h => (hA' _ _ _ h).1)).2
    have k2 := (hA' _ _ _ (move P hc hc' h2 h4 fun v q h => (hA' _ _ _ h).1)).2
    have hne : label S' t' ≠ label S' u' := fun h => opp_ne t ((label_iff P.twins ha hc ha' hc').2 h)
    have e (v : Fl S') : label S' (opp S' v) = sideNumber (tutteFlip S'.map (bs S'.map v)) := by rw [← opp_bs]; rfl
    rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2
    · exact absurd (k1.trans k2.symm) hne
    · rw [e, show bs S'.map t' = A' from P656.sideNumber_injective k1]; exact k2
    · rw [e, show bs S'.map t' = tutteFlip S'.map A' from P656.sideNumber_injective k1, P70.tutteFlip_involutive]; exact k2
    · exact absurd (k1.trans k2.symm) hne
end CriticalFK.P2247
