import CriticalFK.P2267Eaten
import CriticalFK.P2129Open
import CriticalFK.P2244

/-! P2267: **an open base is used up by a piece of the chart** (`op_eaten`), at every scene which fits, if the code has a good realization: its label stands on the rim of a disk which is left by a sweep or a ring,
or of a disk with a name, or of one of the two roots; there `eaten` begins. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2267
open I01 S03 P1856 P2051 P873 P872 P1514 P2244 P2129
open P865 (request_eq isRing firstAt)
open P866 (moves)

variable {S : Scene} {x₀ : PalmSample} {P₀ : ℝ} {m₀ : MosaicMarks}

/-- Some piece uses the base of t up, and t itself is outside at its beginning. -/
def Eats (S : Scene) (t : Fl S) (i : ℕ) (r : MosaicRequest) : Prop := (rq S)[i]? = some r ∧ moves r = true ∧ bs S.map t ∈ Cs S i r ∧
  (.inl t) ∉ St S.real.sample r.address (firstAt S.real.sample S.real.scale S.real.marks (rq S) i)

theorem eats_after (hF : S.Fit) (B : Best S.code x₀ P₀ m₀) {t : Fl S} {i : ℕ} {r : MosaicRequest} (hi : (rq S)[i]? = some r) (hr : moves r = true) (ht : ∀ t, r ≠ .terminal r.address t)
    {w} (hw : mosaicState S.real.sample r.address (pc S i r).last = some w) (hb : label S t ∈ w.disk.boundary) : ∃ i r, Eats S t i r := by
  have f := P1118.state_fit hw
  obtain ⟨h1, h2⟩ := (bd_iff f.exact f.injective).1 hb
  have hm : MarksSeparate (rq S) S.real.marks := hF.2.1.1.2.2
  obtain ⟨i', r', a1, a2, a3, a4⟩ := B.firm.good.next_piece hi hr ht
  have e := a4 _ _ _ (adm hF) hm
  rw [lastAt_eq hi] at e
  refine eaten B.firm.good B.full (adm hF) hm a1 a2 ?_ ?_
  · rw [a3, e]; exact ⟨w, hw, h1⟩
  · rw [a3, e]; rintro ⟨w', hw', h3⟩; cases hw.symm.trans hw'; exact h2 h3

theorem eats_name (hF : S.Fit) (B : Best S.code x₀ P₀ m₀) {t : Fl S} {n : S12.Address} (hn : Named (rq S) n) {D : EmbeddedDisk S.map} (hD : Exact D) (hi : Function.Injective D.dart)
    (hd : nameDarts S.real.sample n = range D.dart) (hb : label S t ∈ D.boundary) : ∃ i r, Eats S t i r := by
  obtain ⟨h1, h2⟩ := (bd_iff hD hi).1 hb
  have hm : MarksSeparate (rq S) S.real.marks := hF.2.1.1.2.2
  obtain ⟨i', r', a1, a2, a3, a4⟩ := zero_named B.firm.good B.full hn
  obtain ⟨c, hc⟩ := move_caller (adm hF).toFine a1 a2
  refine eaten B.firm.good B.full (adm hF) hm a1 a2 ?_ ?_
  · rw [a4, st_zero hc, a3, hd]; exact h1
  · rw [a4, st_zero hc, a3, hd]; exact h2

/-- **An open base is used up.** -/
theorem op_eaten (hF : S.Fit) (B : Best S.code x₀ P₀ m₀) {t : Fl S} (h : Op S t) : ∃ i r, Eats S t i r := by
  obtain ⟨a, y, p, ha, t', ha', hp⟩ := h
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  obtain ⟨i, r, H, hs⟩ := num_of_flag ha
  have hv := (adm hF).valid i r H.2
  have ring : isRing r = true → ∃ i r, Eats S t i r := fun hr => by
    obtain ⟨z, e, s, runs, φ, L⟩ := H.sliced hF hr
    have hj : r.isJump = true := (P865.ring_jump hr).1
    have hout : (pc S i r).outputs = [((pc S i r).panel.interface (pc S i r).outerStart (pc S i r).outerStop true).filter (fun a => a.1 ∈ e.after.disk.boundary),
        (pc S i r).panel.interface (pc S i r).outerStart (pc S i r).outerStop false] := by
      unfold MosaicPiece.outputs
      rw [request_eq]
      cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> simp only [L.after]
    rw [L.panel] at hout
    rw [H.ports, ite_eq_left rfl, hout] at hp
    obtain ⟨c, hc⟩ := P1118.caller_of_trace L.trace
    match y with
    | 0 =>
      have h1 : label S t ∈ e.after.disk.boundary := of_decide_eq_true (List.mem_filter.1 hp).2
      obtain ⟨-, -, -, -, -, h2⟩ := step_data hc L.trace
      refine eats_after hF B H.2 (jump_moves hj) (fun t h => by rw [h] at hj; cases hj) (w := e.after) ?_ h1
      have h3 := jump_last (adm hF).toFine H.2 hj
      rw [lastAt_eq H.2, P865.firstAt_eq H.2] at h3
      rw [h3]; exact h2
    | 1 =>
      obtain ⟨j, ⟨-, -, h1⟩, h2⟩ := interface_iff.1 ⟨p, hp⟩
      have h3 := (P1343.label_sits L.valid L.face h2).2.1 h1
      obtain ⟨s', b1, b2⟩ := child_name B.firm.good B.full (adm hF) hF.2.1.1.2.2 H.2 hj
      obtain ⟨d', hd'⟩ := caller_occurs (adm hF).toFine b1
      obtain ⟨e', -, -, he', -, c1, -⟩ := birth_data hd'
      rw [b2, P865.firstAt_eq H.2] at he'
      cases L.trace.symm.trans he'
      have f := P1118.child_fit L.trace
      exact eats_name hF B (named_of_occurs b1) f.exact f.injective c1 h3
    | y + 2 => simp at hp
  rcases sweep_or r with (⟨n, u, v, rfl⟩ | ⟨n, u, rfl⟩) | ⟨n, rfl⟩ | ⟨n, ε, rfl⟩ | ⟨u, v, rfl⟩ | ⟨n, ε, rfl⟩ | ⟨n, ε, u, v, rfl⟩
  · obtain ⟨z, w, W⟩ := H.swept hF
    exact eats_after hF B H.2 rfl (fun t h => by cases h) W.after (label_on W.after W.alive ((W.out _ _ _).1 hp).2.1)
  · rw [H.ports, ite_eq_left rfl] at hp; simp [MosaicPiece.outputs, request_eq] at hp
  · rw [H.ports, ite_eq_left rfl] at hp; simp [MosaicPiece.outputs, request_eq] at hp
  · rw [H.ports, ite_eq_left rfl] at hp; simp [MosaicPiece.outputs, request_eq] at hp
  · obtain ⟨-, ⟨pair, hq⟩, -⟩ := central_facts (adm hF).toFine H.2
    have hpan : (pc S i (.central u v)).panel = centralPanel S.real.sample := by unfold MosaicPiece.panel; rw [request_eq]
    have hout : (pc S i (.central u v)).outputs = [(centralPanel S.real.sample).interface (pc S i (.central u v)).outerStart (pc S i (.central u v)).outerStop true,
        (centralPanel S.real.sample).interface (pc S i (.central u v)).outerStart (pc S i (.central u v)).outerStop false] := by
      unfold MosaicPiece.outputs; rw [request_eq, hpan]
    rw [H.ports, ite_eq_left rfl, hout] at hp
    obtain ⟨x1, x2⟩ := exact_cut hq
    obtain ⟨i1, i2⟩ := P505.embeddedCut_injective _ hq
    obtain ⟨n1, n2⟩ := P865.root_darts hq
    match y with
    | 0 =>
      obtain ⟨j, ⟨-, -, h1⟩, h2⟩ := interface_iff.1 ⟨p, hp⟩
      exact eats_name hF B (.inl rfl) x1 i1 n1 (((P1343.central_tidy hq).2.2 j _ h2).1 h1)
    | 1 =>
      obtain ⟨j, ⟨-, -, h1⟩, h2⟩ := interface_iff.1 ⟨p, hp⟩
      exact eats_name hF B (.inr (.inl rfl)) x2 i2 n2 (((P1343.central_tidy hq).2.2 j _ h2).2 h1)
    | y + 2 => simp at hp
  · exact ring rfl
  · exact ring rfl
end CriticalFK.P2267
