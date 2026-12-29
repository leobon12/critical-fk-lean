import CriticalFK.P2115Ring

/-! P2115: designated jumps as consumers, both sequences at once. The text of `P1989Jump.jump_in`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2115.Duo
open I01 S08 P965 P873 P1514 P1649 P1995
open P2069 (Stage Tick Loc Spot)
open P865 (isRing)

variable {D : Duo} {n : Bool × ℕ → S12.Address}

/-- **Whether a slice contains the root of its ring settles.** -/
theorem holds {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hR : isRing r = true) :
    ∃ g : Prop, ∀ᶠ z in D.F, ∀ r', (D.Z z).req i = some r' → ((pc (D.Z z) i r').holdsRoot ↔ g) := by
  obtain ⟨σ, R⟩ := ring_ev hr hR
  have hc := (ring_kinds hR).2.2.2.1
  have S0 : Settles D.F fun z => if σ = .left then (D.Z z).slice i false = 0 else (D.Z z).slice i true = (D.Z z).ring i := by
    split_ifs with h
    · exact settle ((D.up D.clock).mono fun j C => (C.ends i r false hr hc).1)
    · exact settle ((D.up D.clock).mono fun j C => (C.ends i r true hr hc).2)
  have key : ∀ᶠ z in D.F, ∀ r', (D.Z z).req i = some r' → ((pc (D.Z z) i r').holdsRoot ↔ if σ = .left then (D.Z z).slice i false = 0 else (D.Z z).slice i true = (D.Z z).ring i) := D.ev.2 fun b => by
    obtain ⟨u, h1, h2, _, _, h5, _⟩ := req_at hr b
    filter_upwards [D.up (ends_one h1 (h5.trans hR)), D.ev.1 R b] with j q ⟨y, e, runs, _, _, _, q3, _, _, _, _, q4, _, _, _, _, q5, _⟩ r' hr'
    obtain rfl : u = r' := Option.some.inj (h1.symm.trans hr')
    unfold Ev at q3; rw [h2 j] at q3
    rw [show ((D.Z (b,j)).ring i) = runs.length from q5]
    exact (q y e _ runs q3 q4).2.2.2.2.2
  rcases S0 with h | h
  · exact ⟨True, (key.and h).mono fun z ⟨a, b⟩ r' hr' => (a r' hr').trans (iff_true_intro b)⟩
  · exact ⟨False, (key.and h).mono fun z ⟨a, b⟩ r' hr' => (a r' hr').trans (iff_false_intro b)⟩

/-- The slots which a jump eats, on one side of the state before. -/
theorem only {x : PalmSample} {z : PeelState (ST1.representative x.2.1.1.1)} (L : List ℕ) (s : F14.Side) (h1 : z.frame.active ∉ L) (h2 : ∀ (g v : ℕ), (z.frame.sideList s)[g]? = some v → v ∈ L) :
    ((z.frame.active :: (z.frame.sideList s).reverse).filter fun a => decide (a ∉ L)) = [z.frame.active] := by
  rw [List.filter_cons, ite_eq_left (by simpa using h1), List.filter_eq_nil_iff.2]
  intro a ha
  obtain ⟨g, hg⟩ := List.getElem?_of_mem (List.mem_reverse.1 ha)
  simpa using h2 g a hg

/-- What a piece reads before a jump. -/
theorem read_jump {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hj : r.isJump = true) : ∀ᶠ z in D.F, ∃ r' y e, (D.Z z).req i = some r' ∧ isRing r' = isRing r ∧ r'.isJump = true ∧
    D.Ev (D.name i r.address.length) i z y e ∧ (pc (D.Z z) i r').before = some y ∧ (pc (D.Z z) i r').events = [e] := of_top fun b => by
  obtain ⟨u, h1, h2, h3, _, h5, _⟩ := req_at hr b
  filter_upwards [P1647.jump_facts (D.E b).seen h1 rfl (h3.trans hj)] with j ⟨_, y, e, _, _, _, q1, q2, q3, _⟩
  exact ⟨u, y, e, h1, h5, h3.trans hj, by unfold Ev; rw [h2 j]; exact q1, q2, q3⟩

/-- **Designated jumps as consumers.** -/
theorem jump_in {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hj : r.isJump = true) (k : ℕ) : Good D.world (D.lab i false k) := by
  have C := D.ctx
  have H := jmp_of hr hj
  have hn : D.world.Rd (D.name i r.address.length) := H.reader (cal_of hr)
  have c1 : D.world.Cut (D.name i r.address.length) (D.tick (.first i)) := H.cuts.1
  have c2 : D.world.Cut (D.name i r.address.length) (D.tick (.last i)) := H.cuts.2
  have J := jump_ev (cal_of hr) H
  have B := read_jump hr hj
  rcases jump_kind (cal_of hr) H hr with ⟨hR, σ, K⟩ | ⟨hR, σ, K⟩
  · obtain ⟨g, hg⟩ := holds hr hR
    have e : ∀ᶠ z in D.world.F, ∀ y e, D.Ev (D.name i r.address.length) i z y e → D.lab i false k z =
        if g then (((y.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]?).getD []).map Prod.fst else [] := by
      change ∀ᶠ z in D.F, _
      filter_upwards [B, hg] with ⟨b, j⟩ ⟨u, y, e, h1, h2, h3, h4, h5, h6⟩ h8 y' e' h4'
      obtain rfl : y = y' := Option.some.inj (h4.1.symm.trans h4'.1)
      obtain rfl : e = e' := Option.some.inj (h4.2.symm.trans h4'.2)
      have : (pc (D.Z (b,j)) i u).inputs = if (pc (D.Z (b,j)) i u).holdsRoot then y.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
        have hR' := h2.trans hR
        cases u <;> first | (simp only [isRing, Bool.false_eq_true] at hR'; done) | (unfold MosaicPiece.inputs; rw [P865.request_eq, h5, h6]; rfl)
      rw [lab_eq (b₀ := b) h1]
      change ((((pc (D.Z (b,j)) i u).inputs)[k]?).getD []).map _ = _
      rw [this]
      by_cases h9 : g
      · rw [ite_eq_left ((h8 u h1).2 h9), ite_eq_left h9]
      · rw [ite_eq_right (fun h => h9 ((h8 u h1).1 h)), ite_eq_right h9]; rfl
    by_cases h9 : g
    swap
    · refine Good.nil.congr ?_
      filter_upwards [e, J] with z h ⟨_, _, _, _, y, e, _, _, h4, _⟩
      rw [h y e h4, ite_eq_right h9]
    rcases fresh_two k with ⟨s, hs⟩ | hs
    · refine Good.active C hn c1 ?_
      filter_upwards [e, J, K] with z h ⟨_, _, _, c, y, e, h1, h2, h4, _, h5, h6, _⟩ h7 z' hz'
      obtain rfl : y = z' := Option.some.inj (h5.symm.trans hz')
      obtain ⟨runs, hst, h3⟩ := h7 y e h4
      obtain ⟨k1, -, -, k2⟩ := P1647.face_eats h1 h2 h5 h6 hst (by omega)
      rw [h y e h4, ite_eq_left h9, hs]
      exact only _ s k1 fun g v h => List.mem_append_left _ (k2 _ _ _ h)
    · refine Good.nil.congr ?_
      filter_upwards [e, J] with z h ⟨_, _, _, _, y, e, _, _, h4, _⟩
      rw [h y e h4, ite_eq_left h9, hs]
  · have e : ∀ᶠ z in D.world.F, ∀ y e, D.Ev (D.name i r.address.length) i z y e → D.lab i false k z = (((y.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]?).getD []).map Prod.fst := by
      change ∀ᶠ z in D.F, _
      filter_upwards [B] with ⟨b, j⟩ ⟨u, y, e, h1, h2, h3, h4, h5, h6⟩ y' e' h4'
      obtain rfl : y = y' := Option.some.inj (h4.1.symm.trans h4'.1)
      obtain rfl : e = e' := Option.some.inj (h4.2.symm.trans h4'.2)
      have : (pc (D.Z (b,j)) i u).inputs = (y.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
        have hR' := h2.trans hR
        cases u with
        | bridge a ε => unfold MosaicPiece.inputs; rw [P865.request_eq, h5, h6]; rfl
        | face => cases hR'
        | chunk => cases hR'
        | _ => cases h3
      rw [lab_eq (b₀ := b) h1]
      change ((((pc (D.Z (b,j)) i u).inputs)[k]?).getD []).map _ = _
      rw [this, List.getElem?_map]
      cases (y.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]? with
      | none => rfl
      | some l => simp [Function.comp_def]
    rcases fresh_two k with ⟨s, hs⟩ | hs
    swap
    · refine Good.nil.congr ?_
      filter_upwards [e, J] with z h ⟨_, _, _, _, y, e, _, _, h4, _⟩
      rw [h y e h4, hs]
    by_cases h0 : s = σ
    · subst h0
      have hL : D.HP (D.name i r.address.length) s (D.tick (.first i)) fun z => (sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) s : ℤ) := by
        refine hp_congr (hp_low hn c1 c2 (J.mono fun z h => by rw [h.1]; omega) s).1 ?_
        filter_upwards [J, K] with z ⟨a1, _, _, c, y, e, h1, h2, h4, _, h5, h6, h7⟩ h8
        obtain ⟨q, hst⟩ := h8 y e h4
        obtain ⟨-, k3, -⟩ := P1647.bridge_eats h1 h2 h5 h6 hst
        have e1 := sideLen_eq h5 s; have e2 := sideLen_eq h7 s
        rw [a1] at e2 ⊢
        rw [low_step (by omega)]
      refine Good.two C hn c1 s (y := fun z => (sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) s : ℤ) + 1) (hp_add hL 1) ?_
      filter_upwards [e, J, K] with z h ⟨a1, _, _, c, y, e, h1, h2, h4, _, h5, h6, h7⟩ h8 z' hz'
      obtain rfl : y = z' := Option.some.inj (h5.symm.trans hz')
      obtain ⟨q, hst⟩ := h8 y e h4
      obtain ⟨k1, k3, -, k2⟩ := P1647.bridge_eats h1 h2 h5 h6 hst
      have hl : (e.after.frame.sideList s).length + 1 < (y.frame.sideList s).length := by omega
      refine ⟨_, _, ?_, List.getElem?_eq_getElem hl, ?_⟩
      · rw [sideLen_eq h7 s]; push_cast; rfl
      · rw [h y e h4, hs, List.filter_cons, ite_eq_left (by simpa using k1)]
        congr 1
        have hd := nodup_side (P1647.valid_state h1 h2 h5).2.1 s
        rw [List.filter_congr (q := fun w => w == (y.frame.sideList s)[(e.after.frame.sideList s).length + 1]) fun w hw => ?_, List.filter_beq,
          List.count_eq_one_of_mem (List.nodup_reverse.2 hd) (List.mem_reverse.2 (List.getElem_mem hl))]
        · rfl
        · obtain ⟨g, hg⟩ := List.getElem?_of_mem (List.mem_reverse.1 hw)
          rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, k2 _ _ _ hg]
          obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.1 hg
          rw [← h6, hd.getElem_inj_iff]; simp
    · refine Good.active C hn c1 ?_
      filter_upwards [e, J, K] with z h ⟨_, _, _, c, y, e, h1, h2, h4, _, h5, h6, _⟩ h8 z' hz'
      obtain rfl : y = z' := Option.some.inj (h5.symm.trans hz')
      obtain ⟨q, hst⟩ := h8 y e h4
      obtain ⟨k1, -, -, k2⟩ := P1647.bridge_eats h1 h2 h5 h6 hst
      rw [h y e h4, hs]
      exact only _ s k1 fun g v h => by
        by_contra h5
        exact h0 ((k2 _ _ _ h).1 h5).1

end CriticalFK.P2115.Duo
