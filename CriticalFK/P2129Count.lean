import CriticalFK.P2129Open

/-! P2129: every flag stands at most once in the list of sides of a piece (`sides_once`), so it has at most two places (`fibre_le`). The number of the pieces of the block
is seen in the number of the local type (`pieces_lt`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2129
open I01 S03 P1856 P2051 P872 P873 P2045 P2138
open P865 (Adm request_eq isRing)

theorem ring_nodup {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {φ} (R : Ringed r φ) (lo hi : ℕ) : (r.sides lo hi).Nodup := by
  refine List.Nodup.map (fun _ _ h => Sum.inl.inj h) (List.Nodup.filterMap (fun i j v hi hj => ?_) ((List.nodup_finRange _).filter _))
  obtain ⟨b, hb⟩ := R.flag i
  obtain ⟨c, hc⟩ := R.flag j
  rw [hb] at hi; rw [hc] at hj
  exact (R.inj i b j c ((Option.some.inj hi).trans (Option.some.inj hj).symm)).1

theorem same_place {α : Type*} {L : List α} (h : L.Nodup) {n n' : ℕ} {v} (h1 : L[n]? = some v) (h2 : L[n']? = some v) : n = n' := by
  obtain ⟨a1, a2⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 h2
  exact (List.Nodup.getElem_inj_iff h).1 (a2.trans b2.symm)

section sweep
variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {p : MosaicPiece x} {j : ℕ} {a : S12.Address} {t u : MosaicTime}

/-- The sides of one step are different. -/
theorem step_nodup {i z e} (H : Step p a i z e) : (P2046.stepSides (some z) e (facePanel x.2.1)).Nodup := by
  obtain ⟨c, hc⟩ := P1118.caller_of_trace H.trace
  obtain ⟨z', hz', -, -, hsp, -⟩ := step_data hc H.trace
  cases H.state.symm.trans hz'
  have f1 := P1118.state_fit H.state
  have f2 := P1118.child_fit H.trace
  have a1 : z.activeSides.Nodup := ((darts_nodup _).map f1.injective).filter _
  have a2 : e.child.sides.Nodup := (darts_nodup _).map f2.injective
  have a3 : ∀ d ∈ z.activeSides, d ∉ e.child.sides := fun d hd hd' =>
    hsp.slot d (.inl (mem_sides.1 hd')) (by simpa using (List.mem_filter.1 hd).2)
  cases hs : e.step with
  | bridge s l =>
    have : P2046.stepSides (some z) e (facePanel x.2.1) = z.activeSides ++ e.child.sides := by unfold P2046.stepSides; simp only [hs, List.append_nil]
    rw [this]
    exact List.nodup_append.2 ⟨a1, a2, fun d hd d' hd' e => a3 d hd (e ▸ hd')⟩
  | face s runs =>
    have : P2046.stepSides (some z) e (facePanel x.2.1) = z.activeSides ++ (facePanel x.2.1 z e).sides 0 (facePanel x.2.1 z e).outer ++ e.child.sides := by
      unfold P2046.stepSides; simp only [hs]
    rw [this]
    obtain ⟨φ, R⟩ := face_ringed H.exact H.valid hs
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨a1, ring_nodup R _ _, fun d hd d' hd' e => ?_⟩, a2, fun d hd d' hd' e' => ?_⟩
    · subst e
      obtain ⟨t, rfl⟩ := ring_crossed hd'
      exact active_base (P874.active_boundary H.valid.1) H.exact hd
    · subst e'
      rcases List.mem_append.1 hd with hd | hd
      · exact a3 d hd hd'
      · obtain ⟨t, rfl⟩ := ring_crossed hd
        exact (exposed_at hc H.trace H.state (ring_side ⟨s, runs, hs, hd⟩ ⟨P874.centre, rfl⟩)).2 (mem_sides.1 hd')

theorem step_at {i z e} (H : Step p a i z e) {l : ℕ} {v} (h1 : (P2046.stepSides (some z) e (facePanel x.2.1))[l]? = some (.inl v)) :
    (.inl v : TutteSide _) ∈ At x a (p.first + i) := by
  obtain ⟨c, hc⟩ := P1118.caller_of_trace H.trace
  rcases (step_get H _ _).1 h1 with ⟨-, h5 | h5, -⟩ | ⟨l', -, h5⟩
  · exact absurd h5 (active_base (P874.active_boundary H.valid.1) H.exact)
  · exact (exposed_at hc H.trace H.state (ring_side h5 ⟨_, rfl⟩)).1
  · exact child_at hc H.trace (mem_sides.1 (List.mem_of_getElem? h5))

theorem sweep_once (hr : p.request = .sweep a t u) (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.sweep a t u)) {n n' : ℕ} {v}
    (h1 : p.sides[n]? = some (.inl v)) (h2 : p.sides[n']? = some (.inl v)) : n = n' := by
  obtain ⟨i, z, e, l, H, g1, rfl⟩ := (sweep_get hr hp _ _).1 h1
  obtain ⟨i', z', e', l', H', g1', rfl⟩ := (sweep_get hr hp _ _).1 h2
  obtain ⟨c, hc⟩ := P1118.caller_of_trace H.trace
  obtain rfl : i = i' := by
    by_contra hi
    exact disjoint_left.1 (at_disj hc (show p.first + i ≠ p.first + i' by omega)) (step_at H g1) (step_at H' g1')
  obtain rfl := Option.some.inj (H.event.symm.trans H'.event)
  obtain rfl := Option.some.inj (H.state.symm.trans H'.state)
  rw [same_place (step_nodup H) g1 g1']
end sweep

section scene
variable {S : Scene}

/-- **A flag stands once in the list of sides.** -/
theorem Num.sides_once (hF : S.Fit) {k i r} (H : Num S k i r) {n n' : ℕ} {v} (h1 : (P1856.rawSides (pc S i r))[n]? = some (.inl v))
    (h2 : (P1856.rawSides (pc S i r))[n']? = some (.inl v)) : n = n' := by
  by_cases hc : ∃ a b, r = .central a b
  · obtain ⟨a, b, rfl⟩ := hc
    obtain ⟨φ, R⟩ := central_ringed S.real.sample
    have hp : (pc S i (.central a b)).panel = centralPanel S.real.sample := by unfold MosaicPiece.panel; rw [request_eq]
    have h3 := raw_perm (p := pc S i (.central a b)) (request_eq _ _)
    rw [hp] at h3
    exact same_place (h3.nodup_iff.2 (ring_nodup R _ _)) h1 h2
  rcases H.real hF ⟨v, List.mem_of_getElem? h1, .inl rfl⟩ (fun a b h => hc ⟨a, b, h⟩) with ⟨n, a, b, rfl⟩ | ⟨n, a, rfl⟩ | hr
  · have e : P1856.rawSides (pc S i (.sweep n a b)) = (pc S i (.sweep n a b)).sides := by simp only [P1856.rawSides, request_eq]
    rw [e] at h1 h2
    exact sweep_once (request_eq _ _) rfl h1 h2
  · obtain ⟨D, hD, f, -⟩ := H.term hF
    simp only [P1856.rawSides, request_eq, hD, Option.map_some, Option.getD_some] at h1 h2
    exact same_place ((darts_nodup _).map f.injective) h1 h2
  · obtain ⟨z, e, s, runs, φ, L⟩ := H.sliced hF hr
    cases r with
    | face a ε =>
      simp only [P1856.rawSides, MosaicPiece.sides, request_eq] at h1 h2
      rw [L.panel] at h1 h2
      exact same_place (ring_nodup L.ringed _ _) h1 h2
    | chunk a ε t' u =>
      simp only [P1856.rawSides, MosaicPiece.sides, request_eq] at h1 h2
      rw [L.panel] at h1 h2
      exact same_place (ring_nodup L.ringed _ _) h1 h2
    | _ => simp [isRing] at hr

/-- **A flag has at most two places.** -/
theorem fibre_le (hF : S.Fit) (t : Fl S) : {a | S.flag a = some t}.encard ≤ 2 := by
  have key : ∀ b, {a : Spot | S.flag a = some t ∧ a.2.2 = b}.encard ≤ 1 := fun b => by
    refine Set.encard_le_one_iff.2 ?_
    rintro ⟨k, n, c⟩ ⟨k', n', c'⟩ ⟨h1, rfl⟩ ⟨h2, h3⟩
    dsimp only at h3; subst h3
    obtain rfl := held_apart hF _ _ _ h1 h2
    obtain ⟨u, g1, g2⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨u', g1', g2'⟩ := Option.map_eq_some_iff.1 h2
    obtain rfl : u = u' := by
      have h4 := g2.trans g2'.symm
      cases c'
      · exact h4
      · exact (P70.seam_involutive S.map).injective h4
    obtain ⟨d, h3, h4⟩ := Option.bind_eq_some_iff.1 g1
    obtain ⟨d', h3', h4'⟩ := Option.bind_eq_some_iff.1 g1'
    obtain ⟨i, r, H, -⟩ := num_of_flag h1
    rw [show S.piece _ = _ from H.piece, Option.bind_some, P874.crossed_some h4] at h3
    rw [show S.piece _ = _ from H.piece, Option.bind_some, P874.crossed_some h4'] at h3'
    exact congrArg (fun n => (k, n, c')) (H.sides_once hF h3 h3')
  have : {a | S.flag a = some t} = {a : Spot | S.flag a = some t ∧ a.2.2 = false} ∪ {a : Spot | S.flag a = some t ∧ a.2.2 = true} := by
    ext a; cases h : a.2.2 <;> simp [h]
  rw [this]
  exact (encard_union_le _ _).trans ((add_le_add (key _) (key _)).trans (by norm_num))

/-- Number of the pieces, seen in the data. -/
def many (d : ℕ) : ℕ := (kindsOf d).length

theorem member_lt {k i} (h : member S k = some i) : k < many S.data.1 := by
  have : kindsOf S.data.1 = blockKinds ⟨S.code,S.block⟩ := kinds_number _
  unfold many; rw [this]
  unfold blockKinds
  rw [List.length_map]
  exact (List.getElem?_eq_some_iff.1 h).1
end scene
end CriticalFK.P2129
