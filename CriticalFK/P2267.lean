import CriticalFK.P2267Open
import CriticalFK.P2267Star
import CriticalFK.P2267Lost
import CriticalFK.P2129Touch
import CriticalFK.P2052Plan

/-! P2267: `P2052.Gap5`: **no step is left out.** If the code has a good realization (`Best`), every scene of the code which fits and covers Z is `P2247.Closed` near Z (`closed_of`). Otherwise its charts have
small mass at large sizes (copy of `P2244.Gap1_of`). -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2267
open I01 S03 P1856 P2051 P873 P872 P1514 P2244 P2129
open P865 (request_eq isRing firstAt)
open P866 (moves)

variable {S : Scene} {x₀ : PalmSample} {P₀ : ℝ} {m₀ : MosaicMarks}

theorem map_get {α β : Type*} (g : α → β) (L : List (List α)) (y : ℕ) : ((L.map fun l => l.map g)[y]?).getD [] = ((L[y]?).getD []).map g := by
  rw [List.getElem?_map]; cases L[y]? <;> rfl

/-- What a bridge uses up on the rim stands in its inputs. -/
theorem bridge_port (hF : S.Fit) {k i : ℕ} {n : S12.Address} {ε : ℚ} (H : Num S k i (.bridge n ε)) {z e} (hz : mosaicState S.real.sample n (pc S i (.bridge n ε)).first = some z)
    (he : (mosaicTrace S.real.sample n)[(pc S i (.bridge n ε)).first]? = some e) {u : Fl S} (h1 : label S u ∈ z.disk.boundary)
    (h2 : bs S.map u ∉ range e.after.disk.dart) (h3 : bs S.map u ∉ range e.child.dart) : ∃ y p, (label S u,p) ∈ port S k false y := by
  obtain ⟨z', e', g1, g2, g3, g4⟩ := P865.jump_before H.2 rfl ((adm hF).valid i _ H.2)
  cases hz.symm.trans g1
  cases he.symm.trans g2
  have A := P1793.alive_step he
  obtain ⟨c, hc⟩ := P1118.caller_of_trace he
  obtain ⟨-, -, -, -, -, hw⟩ := step_data hc he
  have f1 := P1118.state_fit hw
  have f2 := P1118.child_fit he
  have o1 : label S u ∉ e.after.disk.boundary := fun h => h2 ((bd_iff f1.exact f1.injective).1 h).1
  have o2 : label S u ∉ e.child.boundary := fun h => h3 ((bd_iff f2.exact f2.injective).1 h).1
  obtain ⟨y, b, h4, h5⟩ := on_label hz A h1 fun hT => o1 (by
    obtain ⟨w', hw', h⟩ := ((P1649.isT_iff A ⟨z, hz⟩ ⟨_, hw⟩).1 hT).bd A
    cases hw.symm.trans hw'; exact h)
  have hin : (pc S i (.bridge n ε)).inputs = (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1,0) := by
    unfold MosaicPiece.inputs
    rw [request_eq, show (pc S i (.bridge n ε)).before = _ from g3, show (pc S i (.bridge n ε)).events = _ from g4]; rfl
  refine ⟨y, 0, ?_⟩
  rw [H.ports, ite_eq_right (by simp), hin, map_get]
  exact List.mem_map.2 ⟨(label S u,b), (fresh_iff z _ y _ b).2 ⟨h4, h5, by rw [List.mem_append, not_or]; exact ⟨o1, o2⟩⟩, rfl⟩

/-- A triangle whose base is open is not used up by a sweep or a terminal which uses the base up. -/
theorem open_out (hF : S.Fit) {k i : ℕ} {r : MosaicRequest} (H : Num S k i r) (hr : (∃ n t u, r = .sweep n t u) ∨ ∃ n t, r = .terminal n t) {u : Fl S} (ho : Op S u)
    (hb : bs S.map u ∈ Cs S i r) : .inl u ∉ Cs S i r := by
  intro hu
  obtain ⟨c, h1, h2⟩ := (H.place u).2 (H.cons_side hF hr hu)
  obtain ⟨a, y, p, ha, u', ha', hp⟩ := ho
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  rw [← held_apart hF c a u h2 ha, h1] at hp
  rcases hr with ⟨n, t, v, rfl⟩ | ⟨n, t, rfl⟩
  · obtain ⟨z, w, W⟩ := H.swept hF
    have f := P1118.state_fit W.after
    have h3 := label_on W.after W.alive ((W.out _ _ _).1 hp).2.1
    exact (W.cons.1 hb).2 ((bd_iff f.exact f.injective).1 h3).1
  · rw [H.ports, ite_eq_left rfl] at hp; simp [MosaicPiece.outputs, request_eq] at hp

/-- **Two open bases which are glued together are used up by one piece of the block.** -/
theorem used_of (hF : S.Fit) {Z : Set ℂ} (hZ : S.Covers Z) (B : Best S.code x₀ P₀ m₀) (t : Fl S) (ht : (S.tile t ∩ pt '' Z).Nonempty) (o : Op S t) (o' : Op S (opp S t)) : ∃ k,
    (∃ y n y' n', Slot S k y n (label S t) ∧ Slot S k y' n' (label S (opp S t))) ∨
    ((∃ a ε, request S k = some (.bridge a ε)) ∧ (∃ y p, (label S t,p) ∈ port S k false y) ∧ ∃ y p, (label S (opp S t),p) ∈ port S k false y) := by
  have A := adm hF
  obtain ⟨i, r, hi, hr, hd, hn⟩ := op_eaten hF B o
  obtain ⟨i', r', hi', hr', hd', hn'⟩ := op_eaten hF B o'
  have hd2 : bs S.map t ∈ Cs S i' r' := by rw [opp_bs] at hd'; exact cons_flip.1 hd'
  have hd3 : bs S.map (opp S t) ∈ Cs S i r := by rw [opp_bs]; exact cons_flip.2 hd
  by_cases hj : r.isJump = true
  · have sub := jump_only A hi hj hi' hr' hd hd2
    have n2 : .inl (opp S t) ∉ Cs S i r := fun h => hn' (cons_first A.toFine hi' hr' (sub h))
    obtain ⟨e, he, h1, h2⟩ := (jump_cons hj).1 hd
    obtain ⟨-, -, h1', h2'⟩ := (jump_cons hj).1 hd3
    obtain ⟨z, -, hz, -, h3, -⟩ := id h1
    obtain ⟨-, h4⟩ := (at_iff he).1 h1
    obtain ⟨⟨z', hz', h3'⟩, h4'⟩ := (at_iff he).1 h1'
    cases hz.symm.trans hz'
    obtain ⟨c, hc⟩ := P1118.caller_of_trace he
    obtain ⟨z', hz', hev, hx, -, hw⟩ := step_data hc he
    cases hz.symm.trans hz'
    have h2' : bs S.map (opp S t) ∉ range e.child.dart := fun h => h2 (by rw [opp_bs] at h; exact (flip_iff (child_exact he)).1 h)
    have u1 : .inl t ∉ range z.disk.dart := fun h => hn (by rw [P865.firstAt_eq hi]; exact ⟨z, hz, h⟩)
    have u2 : .inl (opp S t) ∉ range z.disk.dart := fun h => n2 ((jump_cons hj).2 ⟨e, he,
      (at_iff he).2 ⟨⟨z, hz, h⟩, fun h5 => h4' (base_mem (st_exact hw) h5)⟩, fun h5 => h2' (base_mem (child_exact he) h5)⟩)
    by_cases hg : isRing r = true
    · exfalso
      obtain ⟨-, e', z', s, runs, -, he', hz', -, -, hs, l1, l2, -⟩ := P865.ring_read hg (A.valid i r hi)
      cases he.symm.trans he'
      rcases lost_ring ⟨state_located hF hz, hev⟩ hs (by omega) h3 h2 h4 with h | h
      · exact u1 h
      · exact u2 h
    obtain ⟨n, ε, rfl⟩ : ∃ n ε, r = .bridge n ε := by cases r <;> first | exact ⟨_, _, rfl⟩ | exact absurd rfl hg | cases hj
    obtain ⟨k, H⟩ := near_member hF hZ hi rfl hd ht
    have f := P1118.state_fit hz
    exact ⟨k, .inr ⟨⟨n, ε, H.req⟩, bridge_port hF H hz he ((bd_iff f.exact f.injective).2 ⟨h3, u1⟩) h4 h2,
      bridge_port hF H hz he ((bd_iff f.exact f.injective).2 ⟨h3', u2⟩) h4' h2'⟩⟩
  · have hk : (∃ n t u, r = .sweep n t u) ∨ ∃ n t, r = .terminal n t := by
      rcases kinds hr with ⟨t, u, h⟩ | h | ⟨t, h⟩
      · exact .inl ⟨_, t, u, h⟩
      · exact absurd h hj
      · exact .inr ⟨_, t, h⟩
    have hg : isRing r = false := by rcases hk with ⟨n, t, u, rfl⟩ | ⟨n, t, rfl⟩ <;> rfl
    obtain ⟨k, H⟩ := near_member hF hZ hi hg hd ht
    obtain ⟨y, b, h1⟩ := (H.slot_iff hF hk t).2 ⟨hd, open_out hF H hk o hd⟩
    obtain ⟨y', b', h2⟩ := (H.slot_iff hF hk (opp S t)).2 ⟨hd3, open_out hF H hk o' hd3⟩
    exact ⟨k, .inl ⟨y, b, y', b', h1, h2⟩⟩

/-- **The central ring begins with `.start`.** -/
theorem start_of (hF : S.Fit) (B : Best S.code x₀ P₀ m₀) (k : ℕ) (p) (t u : MosaicTime) (hp : S.piece k = some p) (hr : p.request = .central t u) (h0 : p.outerStart = 0) : t = .start := by
  obtain ⟨i, r, H, rfl⟩ := num_of_piece hp
  rw [request_eq] at hr
  subst hr
  have hi := P865.mem_centrals.2 ⟨t, u, H.2⟩
  refine (B.firm.good.shut_central.prev i hi _ H.2).resolve_right ?_
  rintro ⟨j, hj, r', hr', e⟩
  have C := cyc_central (adm hF)
  obtain ⟨a1, -⟩ := C.read i _ hi H.2
  obtain ⟨-, b2, b3, -⟩ := C.read j r' hj hr'
  rw [e, ← a1] at b2
  have h0 : (readMosaicPiece S.real.sample S.real.scale (rq S) S.real.marks i (.central t u)).outerStart = 0 := h0
  omega

/-- **No step is left out**, if the code has a good realization. -/
theorem closed_of (hF : S.Fit) {Z : Set ℂ} (hZ : S.Covers Z) (B : Best S.code x₀ P₀ m₀) : P2247.Closed S Z := ⟨used_of hF hZ B, start_of hF B⟩

/-- **`P2052.Gap5`.** -/
theorem Gap5_of : CriticalFK.P2052.Gap5 := by
  intro hB C Z _ bound θ hθ
  by_cases hM : ∃ x P m, Best C.c x P m
  · obtain ⟨x, P, m, M⟩ := hM
    refine ⟨1, one_pos, .of_forall fun j => ?_⟩
    refine (measure_mono (t := ∅) ?_).trans (by simp)
    rintro s ⟨hs, Λ, S', c, c', hn⟩
    exact hn (closed_of (S := C.scene j s) c.fit c.covers M)
  · refine ⟨1, one_pos, ?_⟩
    have hz : ∀ᵐ z ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), ∀ᶠ j in atTop, z ∉ (fun _ : ℕ => (univ : Set (C.Ω × MosaicMarks))) j := by
      obtain ⟨mf, -⟩ := P865.Products.surface_measurable C.blocks.1
      have hS : MeasurableSet (stableChartEvent C.x.primary C.c bound) := measurableSet_setOfPred.2
        (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable C.x.primary C.c bound j (mf j)))
      refine (ae_restrict_iff' hS).2 ?_
      filter_upwards [best_ae C hB.1 hB.2.1] with z hz h1
      exact absurd (hz ((h1 : ∀ᶠ j in atTop, _).mono fun j hj => hj.2)) hM
    filter_upwards [(P2046.case_stable C bound).vanish (C := fun _ => univ) (fun _ => .univ) hz hθ] with j hj
    exact (measure_mono (subset_univ _)).trans hj

end CriticalFK.P2267
#print axioms CriticalFK.P2267.Gap5_of
