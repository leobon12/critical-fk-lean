import CriticalFK.P2115Sweep
import CriticalFK.P1648Outer

/-! P2115: slices of designated rings: their ends are marked heights just after the jump, and `holdsRoot` settles. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2115.Duo
open I01 S08 P965 P873 P1514 P1649 P1995
open P2069 (Stage Tick Loc Spot)
open P865 (isRing)

variable {D : Duo} {n : Bool × ℕ → S12.Address}

theorem ring_kinds {r : MosaicRequest} (hR : isRing r = true) : r.isJump = true ∧ P866.explores r = true ∧ P866.moves r = true ∧ r.isChunk = true ∧
    ((∃ a ε, r = .face a ε) ∨ ∃ a ε t u, r = .chunk a ε t u) := by
  cases r with
  | face a ε => exact ⟨rfl, rfl, rfl, rfl, .inl ⟨_, _, rfl⟩⟩
  | chunk a ε t u => exact ⟨rfl, rfl, rfl, rfl, .inr ⟨_, _, _, _, rfl⟩⟩
  | _ => cases hR

/-- **The ends of a slice, one sequence.** -/
theorem ends_one {b : Bool} {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A b).h)[i]? = some r) (hR : isRing r = true) :
    ∀ᶠ j in atTop, ∀ y e s runs, P965.jumpAt ((D.A b).stage j).x ((D.A b).stage j).P (D.A b).h (D.A b).m r.address i y e → e.step = .face s runs →
      ((D.A b).stage j).slice i false = ⌊(runs.length : ℝ) * (cuts (D.A b).m r).1⌋₊ ∧ ((D.A b).stage j).slice i true = ⌊(runs.length : ℝ) * (cuts (D.A b).m r).2⌋₊ ∧
      ((D.A b).stage j).slice i false < ((D.A b).stage j).slice i true ∧ ((D.A b).stage j).slice i true ≤ runs.length ∧
      ((D.A b).stage j).ring i = runs.length ∧
      ((pc ((D.A b).stage j) i r).holdsRoot ↔ if s = .left then ((D.A b).stage j).slice i false = 0 else ((D.A b).stage j).slice i true = runs.length) := by
  have hj := (ring_kinds hR).1
  filter_upwards [valid_at hr, jump_side hr hj, P1647.jump_facts (D.E b).seen hr rfl hj] with j hv h1 ⟨c, y', e', g1, g2, g3, g4, g5, g6, g7⟩ y e s runs h2 hs
  obtain rfl : y = y' := Option.some.inj (h2.1.symm.trans g4.1)
  obtain rfl : e = e' := Option.some.inj (h2.2.symm.trans g4.2)
  have hp := P2110.piece_eq (S := (D.A b).stage j) hr
  have h3 : (mosaicTrace ((D.A b).stage j).x r.address)[(pc ((D.A b).stage j) i r).first]? = some e := by
    refine Eq.trans ?_ h2.2; exact congrArg (fun l => (mosaicTrace ((D.A b).stage j).x r.address)[l]?) g7
  obtain ⟨k1, k2⟩ := ring_outer hR hv h3 hs
  have s1 : ((D.A b).stage j).slice i false = (pc ((D.A b).stage j) i r).outerStart := by unfold Stage.slice; rw [hp]; rfl
  have s2 : ((D.A b).stage j).slice i true = (pc ((D.A b).stage j) i r).outerStop := by unfold Stage.slice; rw [hp]; rfl
  obtain ⟨y1, e1, s', runs', q1, -, q3, q4, q5, -⟩ := P1648.face_read hr hR hv
  obtain rfl : y = y1 := Option.some.inj (h2.1.symm.trans q1.1)
  obtain rfl : e = e1 := Option.some.inj (h2.2.symm.trans q1.2)
  cases hs.symm.trans q3
  rw [← k1, ← k2] at q4
  rw [← k2] at q5
  have face0 : (∃ a ε, r = .face a ε) → (pc ((D.A b).stage j) i r).outerStart = 0 ∧ (pc ((D.A b).stage j) i r).outerStop = runs.length ∧ ((D.A b).stage j).ring i = (pc ((D.A b).stage j) i r).outerStop := by
    rintro ⟨a, ε, rfl⟩
    have k1 : (pc ((D.A b).stage j) i (.face a ε)).outerStart = ⌊(runs.length : ℝ) * 0⌋₊ := k1
    have k2 : (pc ((D.A b).stage j) i (.face a ε)).outerStop = ⌊(runs.length : ℝ) * 1⌋₊ := k2
    rw [mul_zero, Nat.floor_zero] at k1
    rw [mul_one, Nat.floor_natCast] at k2
    refine ⟨k1, k2, ?_⟩
    unfold Stage.ring; rw [hp, Option.map_some, Option.getD_some, P865.request_eq]
  have cring : ((D.A b).stage j).ring i = runs.length := by
    rcases (ring_kinds hR).2.2.2.2 with hf | ⟨a, ε, t, u, rfl⟩
    · exact (face0 hf).2.2.trans (face0 hf).2.1
    obtain ⟨⟨k, e2⟩, he⟩ := Option.isSome_iff_exists.1 (P1311.jump_piece (f := true) rfl hv)
    have he' : mosaicJump ((D.A b).stage j).x a ((D.A b).stage j).P ε true (((D.A b).stage j).m.2[i]?.getD 0) = some (k, e2) := he
    obtain ⟨c1, -, c3⟩ := P2110.jump_steps (S := (D.A b).stage j) hr rfl he'
    have : some e2 = some e := c3.symm.trans (h1.2.2.2 y e h2)
    cases this
    rw [(P2110.chunk_ends (S := (D.A b).stage j) hr he').1, hs]; rfl
  refine ⟨s1.trans k1, s2.trans k2, by rw [s1, s2]; exact q4, by rw [s2]; exact q5, cring, ?_⟩
  rcases (ring_kinds hR).2.2.2.2 with hf | ⟨a, ε, t, u, rfl⟩
  · obtain ⟨f1, f2, -⟩ := face0 hf
    refine iff_of_true ?_ (by rw [s1, s2, f1, f2]; split_ifs <;> rfl)
    obtain ⟨a, ε, rfl⟩ := hf
    unfold MosaicPiece.holdsRoot; rw [P865.request_eq]; trivial
  · have k7 : (pc ((D.A b).stage j) i (.chunk a ε t u)).panel = facePanel ((D.A b).stage j).x.2.1 y e := by
      unfold MosaicPiece.panel
      have g5' : (pc ((D.A b).stage j) i (.chunk a ε t u)).before = some y := g5
      have g6' : (pc ((D.A b).stage j) i (.chunk a ε t u)).events = [e] := g6
      rw [P865.request_eq, g5', g6']; rfl
    obtain ⟨-, k6⟩ := P1645.step_lengths h2.1 h2.2
    have k8 := P1647.root_index hs (k6 s runs hs).2.2 (by omega) (pc ((D.A b).stage j) i (.chunk a ε t u)).outerStart (pc ((D.A b).stage j) i (.chunk a ε t u)).outerStop
    have k9 : (pc ((D.A b).stage j) i (.chunk a ε t u)).holdsRoot ↔ ∃ i' : Fin (facePanel ((D.A b).stage j).x.2.1 y e).length, i'.val = 0 ∧
        (pc ((D.A b).stage j) i (.chunk a ε t u)).outerStart ≤ (facePanel ((D.A b).stage j).x.2.1 y e).baseIndex i' ∧
          (facePanel ((D.A b).stage j).x.2.1 y e).baseIndex i' < (pc ((D.A b).stage j) i (.chunk a ε t u)).outerStop := by
      rw [← k7]
      unfold MosaicPiece.holdsRoot
      rw [P865.request_eq]
    rw [k9]
    refine Iff.trans k8 ?_
    rw [s1, s2]
    have q4 : (pc ((D.A b).stage j) i (.chunk a ε t u)).outerStart < (pc ((D.A b).stage j) i (.chunk a ε t u)).outerStop := q4
    have q5 : (pc ((D.A b).stage j) i (.chunk a ε t u)).outerStop ≤ runs.length := q5
    split_ifs <;> omega

/-- **A designated ring, both sequences.** -/
theorem ring_ev {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hR : isRing r = true) : ∃ σ : F14.Side, ∀ᶠ z in D.F, ∃ y e runs c,
    mosaicCaller (D.Z z).x (D.name i r.address.length z) = some c ∧ 0 < (mosaicTrace (D.Z z).x (D.name i r.address.length z)).length ∧ D.Ev (D.name i r.address.length) i z y e ∧ IsPeelEvent (D.Z z).x.2.1 y e ∧
      mosaicState (D.Z z).x (D.name i r.address.length z) (D.tick (.first i) z) = some y ∧ mosaicState (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) = some e.after ∧
      (mosaicTrace (D.Z z).x (D.name i r.address.length z))[D.tick (.first i) z]? = some e ∧
      e.step = .face σ runs ∧ 3 ≤ runs.length ∧ D.tick (.last i) z = D.tick (.first i) z + 1 ∧ (D.Z z).slice i false < (D.Z z).slice i true ∧ (D.Z z).slice i true ≤ runs.length ∧
      (D.Z z).ring i = runs.length ∧
      sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ + 2 = sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.first i) z) σ + runs.length := by
  have hj := (ring_kinds hR).1
  have H := jmp_of hr hj
  rcases jump_kind (cal_of hr) H hr with ⟨-, σ, K⟩ | ⟨h, -⟩
  swap
  · rw [hR] at h; cases h
  refine ⟨σ, ?_⟩
  have E : ∀ᶠ z in D.F, ∀ y e s runs, D.Ev (D.name i r.address.length) i z y e → e.step = .face s runs → (D.Z z).slice i false < (D.Z z).slice i true ∧ (D.Z z).slice i true ≤ runs.length ∧
      (D.Z z).ring i = runs.length := of_top fun b => by
    obtain ⟨r', h1, h2, h3, h4, h5, h6, h7, h8⟩ := req_at hr b
    filter_upwards [ends_one h1 (h5.trans hR)] with j q y e s runs h9 hs
    unfold Ev at h9
    rw [h2 j] at h9
    obtain ⟨q1, q2, q3, q4, q5, -⟩ := q y e s runs h9 hs
    exact ⟨q3, q4, q5⟩
  filter_upwards [jump_ev (cal_of hr) H, K, E] with z ⟨a1, a2, a3, c, y, e, a4, a5, a6, a7, a8, a9, a10⟩ h1 h2
  obtain ⟨runs, h3, h4⟩ := h1 y e a6
  obtain ⟨q1, q2, q3⟩ := h2 y e _ runs a6 h3
  obtain ⟨-, f1, -⟩ := P1647.face_eats a4 a5 a8 a9 h3 (by omega)
  refine ⟨y, e, runs, c, a4, a5, a6, a7, a8, a10, a9, h3, h4, a1, q1, q2, q3, ?_⟩
  rw [sideLen_eq a8, sideLen_eq a10]; omega

/-- The end c of the slice i is 0, or it grows. -/
theorem slice_low {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hR : isRing r = true) (c : Bool) :
    (∀ᶠ z in D.F, (D.Z z).slice i c = 0) ∨ ∀ K, ∀ᶠ z in D.F, K ≤ (D.Z z).slice i c := by
  have hj := (ring_kinds hR).1
  obtain ⟨σ, R⟩ := ring_ev hr hR
  have S0 : Settles D.F fun z => (D.Z z).slice i c = 0 := settle ((D.up D.clock).mono fun j C => (C.ends i r c hr (ring_kinds hR).2.2.2.1).1)
  refine S0.imp id fun h0 K => D.ev.2 fun b => ?_
  obtain ⟨r', h1, h2, h3, h4, h5, h6, h7, h8⟩ := req_at hr b
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, ∀ᶠ j in atTop, ∀ y e s runs, P965.jumpAt ((D.A b).stage j).x ((D.A b).stage j).P (D.A b).h (D.A b).m r'.address i y e → e.step = .face s runs →
      ((D.A b).stage j).slice i c = ⌊(runs.length : ℝ) * θ⌋₊ := by
    cases c
    · exact ⟨_, (ends_one h1 (h5.trans hR)).mono fun j q y e s runs a a' => (q y e s runs a a').1⟩
    · exact ⟨_, (ends_one h1 (h5.trans hR)).mono fun j q y e s runs a a' => (q y e s runs a a').2.1⟩
  have pos : 0 < θ := by
    by_contra hn
    obtain ⟨j, q1, q2, y, e, runs, _, _, _, q3, _, _, _, _, q4, _⟩ := ((D.ev.1 h0 b).and ((D.up hθ).and (D.ev.1 R b))).exists
    unfold Ev at q3; rw [h2 j] at q3
    refine q1 ((q2 y e _ runs q3 q4).trans (Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hn))))
  filter_upwards [D.up hθ, D.ev.1 R b, D.up (P1647.ring_big (D.E b).seen h1 rfl (h3.trans hj) ⌈(K : ℝ) / θ⌉₊)] with j q2 ⟨y, e, runs, _, _, _, q3, _, _, _, _, q4, _⟩ q5
  unfold Ev at q3; rw [h2 j] at q3
  refine (Nat.le_floor ?_).trans (q2 y e _ runs q3 q4).ge
  have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 (q5 y e _ runs q3 q4))
  rwa [div_le_iff₀ pos] at this

/-- **The end c of a slice is a marked height** just after the jump. -/
theorem slice_hp {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hR : isRing r = true) {σ : F14.Side}
    (R : ∀ᶠ z in D.F, ∃ y e runs, D.Ev (D.name i r.address.length) i z y e ∧ mosaicState (D.Z z).x (D.name i r.address.length z) (D.tick (.first i) z) = some y ∧ e.step = .face σ runs ∧ (D.Z z).slice i true ≤ runs.length ∧
      (D.Z z).slice i false ≤ runs.length ∧
      sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ + 2 = sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.first i) z) σ + runs.length) (c : Bool) :
    D.HP (D.name i r.address.length) σ (D.tick (.last i)) fun z => (sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ : ℤ) + 2 - (D.Z z).slice i c := by
  have H := jmp_of hr (ring_kinds hR).1
  have hn := rd_of hr (ring_kinds hR).2.1
  rcases slice_low hr hR c with h | h
  · have hn' : D.world.Rd (D.name i r.address.length) := hn
    have cu : D.world.Cut (D.name i r.address.length) (D.tick (.last i)) := H.cuts.2
    have := D.ctx.hp_side hn' cu σ
    exact hp_congr (hp_add this 2) (h.mono fun z h => by rw [h]; simp only [Nat.cast_zero, sub_zero]; rfl)
  · refine .inr ⟨.last i, .slice i c, 0, _, rfl, H.ticks.2, ?_, .of_forall fun z => (add_zero _).symm⟩
    have K : ∀ᶠ z in D.F, ∃ r', (D.Z z).req i = some r' ∧ r'.isChunk = true := D.ev.2 fun b => .of_forall fun j => by
      obtain ⟨r', h1, _, _, _, _, _, h2, _⟩ := req_at hr b
      exact ⟨r', h1, h2.trans (ring_kinds hR).2.2.2.1⟩
    filter_upwards [R, h 2, K] with z ⟨y, e, runs, h1, h0, h2, h3, h3', h4⟩ h5 ⟨r', h6, h7⟩
    have := P2069.Reads.slice (b := c) h6 h7 (H z) h1 h2
    have e1 := sideLen_eq h0 σ
    refine ⟨?_, ?_, .inr ?_⟩
    · convert this using 1
      rw [← e1]; push_cast [← h4]; omega
    · cases c <;> omega
    · omega

end CriticalFK.P2115.Duo
