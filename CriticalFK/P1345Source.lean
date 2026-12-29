import CriticalFK.P1345Cuts
import CriticalFK.P1345Seen

/-! P1345: covers of the labels which a working piece creates, on the creating caller: the two sides after a sweep, the outer side of a slice after its jump. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1345
open I01 S08 P881 P799 P965 P1645 P1647 P1514
open P865 (isRing)
open P1648 (ringTimes ring_times ring_side ring_state outer_one low0 act0 sg slot_rel slot_place)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks}
  {δ : IntVec c.key.schema.chunks} {y : IntVec c.key.schema.first.length} {n n' : S12.Address} {S : ℕ → List (ℕ × ℕ)} {B : ℤ}

theorem ElS.up {s : F14.Side} {a : El} (h : ElS p c z δ y n s B a) (b : Bool) : ElS p c z δ y n s (bd B b) a := by
  obtain ⟨h1, h2, v, h3, h4⟩ := h
  exact ⟨h1, h2, v, h3.trans (by unfold bd; split_ifs <;> omega), h4⟩

/-- A cover from anchored labels. -/
theorem anchC_of {t : MosaicTime} (A : Anch p z.1 c.key.requests z.2 S n t) {ρ : ℤ} (hρ : Sg ρ) (L : F14.Side → List El)
    (hL : ∀ s, ∀ a ∈ L s, a.2 = ρ * dir s ∧ ElS p c z δ y n s B a)
    (hc : ∀ᶠ j in atTop, ∀ w, mosaicState (p.finite j z.1) n (stp p z.1 c.key.requests z.2 n t j) = some w →
      (∀ s k d, Rel (w.frame.sideList s) (S j) k d → ∃ a ∈ L s, d = a.1 j + a.2 * k) ∧
      (∀ d, Has (S j) w.frame.active d → ∃ s, ∃ a ∈ L s, d = a.1 j + a.2 * ((w.frame.sideList s).length : ℕ)) ∧
      ∀ d, Has (S j) w.frame.target d → ∃ s, ∃ a ∈ L s, d = a.1 j - a.2) : AnchC p c z δ y B S n t := by
  refine ⟨A.cut, A.live, A.old, ρ, hρ, fun _ => L, fun b s a ha => ⟨(hL s a ha).1, (hL s a ha).2.up b⟩, ?_⟩
  filter_upwards [hc] with j hj d w _ hw v e hv
  obtain ⟨h1, h2, h3⟩ := hj w hw
  refine ⟨fun s q hq => h1 s q e ⟨q, v, e, rfl, rfl, hq, hv⟩, fun ha => h2 e ⟨e, rfl, ha ▸ hv⟩, fun ha => h3 e ⟨e, rfl, ha ▸ hv⟩⟩

/-- **After a sweep** a new label has as number its distance from the active slot. -/
theorem sweep_anchC (H : Ctx p c z δ y) {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests c.key.requests)[i0]? = some (.sweep n t u)) (s0 : F14.Side) :
    AnchC p c z δ y 40 (fun j => newLabels (p.finite j z.1) (p.scale j) c.key.requests z.2 n t u s0) n u := by
  have E := H.env
  have cu : IsCut c.key.requests n u := .sweep_last (List.mem_of_getElem? hi)
  refine anchC_of (sweep_anch E hi s0) (ρ := -dir s0) (by cases s0 <;> simp [dir, Sg]) (fun s => if s = s0 then [(fun j => sideLen (p.finite j z.1) n (stp p z.1 c.key.requests z.2 n u j) s, -1)] else []) ?_ ?_
  · intro s a ha
    split_ifs at ha with h0
    · obtain rfl := List.mem_singleton.1 ha
      refine ⟨by rw [h0]; cases s0 <;> simp [dir], ?_⟩
      obtain ⟨v, h1, h2⟩ := (sweep_val H hi s).2
      refine ⟨.inr rfl, seen_len cu s, v, ?_, h2⟩
      have := abs_le.1 h1
      rw [abs_le]; cases s <;> simp only [tw] <;> constructor <;> omega
    · exact (List.not_mem_nil ha).elim
  · filter_upwards [sweep_states E hi] with j ⟨d, x, w, h1, h2, h3, h4, h5⟩ w' hw
    cases h4.symm.trans hw
    obtain ⟨-, k1, k2, k3⟩ := sweep_side h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4)
    refine ⟨fun s k d hr => ?_, fun d hd => ?_, fun d hd => (k3 d hd).elim⟩
    · obtain ⟨rfl, -, -, h⟩ := (k1 s k d).1 hr
      exact ⟨_, by rw [ite_eq_left rfl]; exact List.mem_singleton_self _, h⟩
    · obtain ⟨rfl, -⟩ := (k2 d).1 hd
      refine ⟨s0, _, by rw [ite_eq_left rfl]; exact List.mem_singleton_self _, ?_⟩
      change (0 : ℤ) = (sideLen (p.finite j z.1) n (stp p z.1 c.key.requests z.2 n u j) s0 : ℤ) + -1 * _
      rw [sideLen_eq h4]; ring

/-- **The outer side of a slice**, just after its jump. -/
theorem outer_anchC (H : Ctx p c z δ y) (hδ : UnitPoint c δ) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hr : isRing r = true) :
    AnchC p c z δ y 40 (fun j => chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 (i, true, 0)) r.address (.afterJump i) := by
  have E := H.env
  have hj := (P865.ring_jump hr).1
  have C := cls E.set r.address
  obtain ⟨s, hs⟩ := ring_side E hi hr
  obtain ⟨c1, c2, hcut⟩ := ring_times (m := z.2) hi hr
  have ca : IsCut c.key.requests r.address (.afterJump i) := .after hi rfl hj
  obtain ⟨N, u, w, M, I, J, X, hX⟩ := face_six H hδ hi hr
  have G : ∀ᶠ j in atTop, ∃ d x e runs, mosaicCaller (p.finite j z.1) r.address = some d ∧ 0 < (mosaicTrace (p.finite j z.1) r.address).length ∧
      jumpAt (p.finite j z.1) (p.scale j) c.key.requests z.2 r.address i x e ∧
      mosaicState (p.finite j z.1) r.address (stp p z.1 c.key.requests z.2 r.address (.afterJump i) j) = some e.after ∧
      e.step = .face s runs ∧ N j = runs.length ∧ e.after.Valid ∧ (e.after.frame.sideList s).length + 2 = (x.frame.sideList s).length + N j ∧ 2 ≤ N j ∧
      u j = ⌊(N j : ℝ) * mosaicTime z.2 (ringTimes r).1⌋₊ ∧ w j = ⌊(N j : ℝ) * mosaicTime z.2 (ringTimes r).2⌋₊ ∧ u j ≤ w j ∧ w j ≤ N j ∧
      e.after.disk.boundary[act0 s (N j)]? = some e.after.frame.active ∧
      ∀ k d, Rel e.after.disk.boundary (chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 (i, true, 0)) k d → d = 1 - (low0 s (N j) (u j) (w j) : ℤ) + k := by
    filter_upwards [ring_state E hi hr, E.set.legal.at hi, hs, hX] with j ⟨d, x, e, s', runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ hv h9 h10
    obtain ⟨runs', h11⟩ := h9 x e h3
    cases h7.symm.trans h11
    have hw := valid_state h1 h2 h5
    obtain ⟨-, f1, -⟩ := face_eats h1 h2 h3.1 h3.2 h7 (by omega)
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := outer_one hi hr hv h1 h2 h3 h7 (by omega) hw h4
    obtain ⟨m1, m2, m3, -⟩ := h10 x e _ runs h3 h7
    rw [← m2, ← m3] at k1 k5
    rw [← m3] at k2
    rw [← m1] at k2 k3 k5 f1 m2 m3
    rw [hcut] at m2 m3
    refine ⟨d, x, e, runs, h1, h2, h3, h5, h7, m1, hw, f1, by omega, m2, m3, k1, k2, k3, fun k d hk => ?_⟩
    have := ((k5 k d).1 hk).2.2
    rw [this]; ring
  have Lbef := seen_len (p := p) (ω := z.1) (m := z.2) (.before hi rfl hj) s
  have Laft := fun s' => seen_len (p := p) (ω := z.1) (m := z.2) ca s'
  have kN : KK p z.1 c.key.requests z.2 r.address fun j => (N j : ℤ) := by
    refine C.congr (C.addc (C.sub (Laft s) Lbef) 2) ?_
    filter_upwards [G] with j ⟨d, x, e, runs, _, _, h3, h4, _, _, _, h8, _⟩
    rw [sideLen_eq h4, sideLen_eq h3.1]; omega
  have hNj : ∀ᶠ j in atTop, ∃ x e runs, jumpAt (p.finite j z.1) (p.scale j) c.key.requests z.2 r.address i x e ∧ e.step = .face s runs ∧ N j = runs.length := by
    filter_upwards [G] with j ⟨d, x, e, runs, _, _, h3, _, h5, h6, _⟩; exact ⟨x, e, runs, h3, h5, h6⟩
  have kt : ∀ t, RingCut c.key.requests i r.address t → KK p z.1 c.key.requests z.2 r.address fun j => (⌊(N j : ℝ) * mosaicTime z.2 t⌋₊ : ℤ) := fun t ht =>
    C.congr (C.sub (C.add Lbef kN) (seen_slice E.set ht hNj)) (.of_forall fun j => by simp only [lowAt]; rw [low_self]; ring)
  have k1 : KK p z.1 c.key.requests z.2 r.address fun j => (u j : ℤ) := C.congr (kt _ c1) (by
    filter_upwards [G] with j ⟨d, x, e, runs, _, _, _, _, _, _, _, _, _, h, _⟩; rw [h])
  have k2 : KK p z.1 c.key.requests z.2 r.address fun j => (w j : ℤ) := C.congr (kt _ c2) (by
    filter_upwards [G] with j ⟨d, x, e, runs, _, _, _, _, _, _, _, _, _, _, h, _⟩; rw [h])
  -- the constant of the line on the boundary, as seen from the active slot
  have base : ∃ v : ℤ, |v| ≤ 3 ∧ KK p z.1 c.key.requests z.2 r.address (fun j => 1 - (low0 s (N j) (u j) (w j) : ℤ) + act0 s (N j)) ∧
      VOn p c z δ y (fun j => 1 - (low0 s (N j) (u j) (w j) : ℤ) + act0 s (N j)) v := by
    obtain ⟨v1, a1, a2, a3⟩ := X.lo
    obtain ⟨v2, b1, b2, b3⟩ := X.hi
    have hN := X.size
    unfold low0 act0
    by_cases h0 : s = .left
    · simp only [h0, ite_true]
      refine ⟨1 - v1, by rw [abs_le]; constructor <;> omega, C.congr (C.sub (C.const 1) k1) (.of_forall fun j => by push_cast; ring),
        ((VOn.const 1).sub a3).congr (.of_forall fun j => by push_cast; ring)⟩
    · simp only [h0, ite_false]
      have ev : ∀ᶠ j in atTop, ((w j : ℤ) - 1) = 1 - ((N j - w j : ℕ) : ℤ) + ((N j - 2 : ℕ) : ℤ) := by
        filter_upwards [G] with j ⟨d, x, e, runs, _, _, _, _, _, _, _, _, h9, _, _, _, h, _⟩; omega
      exact ⟨v2 - 1, by rw [abs_le]; constructor <;> omega, C.congr (C.sub k2 (C.const 1)) ev, (b3.sub (.const 1)).congr ev⟩
  obtain ⟨v0, hv0, kb, Vb⟩ := base
  set b : ℕ → ℤ := fun j => 1 - (low0 s (N j) (u j) (w j) : ℤ) + act0 s (N j) with hb
  let ln : F14.Side → ℕ → ℤ := fun s' j => sideLen (p.finite j z.1) r.address (stp p z.1 c.key.requests z.2 r.address (.afterJump i) j) s'
  have hρ : ∀ s', sg s' = 1 ∨ sg s' = -1 := fun s' => by cases s' <;> simp [sg]
  have kL : KK p z.1 c.key.requests z.2 r.address fun j => ln .left j + ln .right j + 2 := C.addc (C.add (Laft .left) (Laft .right)) 2
  obtain ⟨l1, m1, V1⟩ := after_val H hi hj .left
  obtain ⟨l2, m2, V2⟩ := after_val H hi hj .right
  have VL : VOn p c z δ y (fun j => ln .left j + ln .right j + 2) (l1 + l2 + 2) := (V1.add V2).add (.const 2)
  have Vs : ∀ s', ∃ l : ℤ, |l| ≤ 10 ∧ VOn p c z δ y (ln s') l := fun s' => by cases s'; exacts [⟨l1, m1, V1⟩, ⟨l2, m2, V2⟩]
  have len : ∀ {j} {x : PeelState (ST1.representative (p.finite j z.1).2.1.1.1)},
      mosaicState (p.finite j z.1) r.address (stp p z.1 c.key.requests z.2 r.address (.afterJump i) j) = some x → x.Valid →
      ((x.disk.boundary.length : ℕ) : ℤ) = ln .left j + ln .right j + 2 := fun {j x} h1 h2 => by
    simp only [ln]
    rw [sideLen_eq h1, sideLen_eq h1]
    obtain ⟨-, -, i, hr⟩ := h2
    have := congrArg List.length hr
    simp only [SlotFrame.slots, SlotFrame.sideList, List.length_reverse, List.length_cons, List.length_append, List.length_rotate, List.length_nil] at this ⊢
    omega
  refine anchC_of (P1648.outer_anch E hi hr) (.inl rfl) (fun s' => [(fun j => b j - sg s' * ln s' j, sg s'), (fun j => b j - sg s' * ln s' j + (ln .left j + ln .right j + 2), sg s'),
    (fun j => b j - sg s' * ln s' j - (ln .left j + ln .right j + 2), sg s')]) ?_ ?_
  · intro s' a ha
    obtain ⟨l, g1, g2⟩ := Vs s'
    have k0 := C.sub kb (C.sgn (Laft s') (hρ s'))
    have v0' := Vb.sub (g2.sgn (hρ s'))
    have e1 := abs_le.1 hv0
    have e2 := abs_le.1 g1
    have e3 := abs_le.1 m1
    have e4 := abs_le.1 m2
    have e5 : |sg s' * l| ≤ 10 := by rw [abs_mul]; rcases hρ s' with h | h <;> rw [h] <;> simpa using g1
    have e6 := abs_le.1 e5
    have e7 : -2 ≤ tw s' (sg s') ∧ tw s' (sg s') ≤ 2 := by cases s' <;> simp [tw, sg]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    refine ⟨by rcases ha with rfl | rfl | rfl <;> cases s' <;> simp [sg, dir], ?_⟩
    rcases ha with rfl | rfl | rfl
    · exact ⟨hρ s', k0, _, by dsimp only; rw [abs_le]; constructor <;> omega, v0'⟩
    · exact ⟨hρ s', C.add k0 kL, _, by dsimp only; rw [abs_le]; constructor <;> omega, v0'.add VL⟩
    · exact ⟨hρ s', C.sub k0 kL, _, by dsimp only; rw [abs_le]; constructor <;> omega, v0'.sub VL⟩
  · filter_upwards [G] with j ⟨d, x, e, runs, _, _, _, h4, _, _, h7, _, _, _, _, _, _, h12, h14⟩ w' hw
    cases h4.symm.trans hw
    have hl : ∀ s', ln s' j = ((e.after.frame.sideList s').length : ℕ) := fun s' => by simp only [ln]; rw [sideLen_eq h4]
    have hL := len h4 h7
    refine ⟨fun s' k d hk => ?_, fun d hd => ?_, fun d hd => ?_⟩
    · obtain ⟨⟨hk, -⟩, -⟩ := (slot_rel h7 h12 s' k d).1 hk
      rcases hk with h | h | h
      · exact ⟨_, .head _, by rw [h14 _ _ h]; simp only [hb]; rw [hl]; ring⟩
      · exact ⟨_, .tail _ (.head _), by rw [h14 _ _ h, hL]; simp only [hb]; rw [hl s']; ring⟩
      · exact ⟨_, .tail _ (.tail _ (.head _)), by rw [h14 _ _ h, hL]; simp only [hb]; rw [hl s']; ring⟩
    · have h := h14 _ _ ((rel_at h12).2 hd)
      exact ⟨.left, _, .head _, by rw [h]; simp only [hb]; rw [hl]; ring⟩
    · obtain ⟨-, -, q, h16, h17⟩ := slot_place h7 h12
      have h := h14 _ _ ((rel_at h16).2 hd)
      rcases h17 with h17 | h17
      · refine ⟨.left, _, .head _, ?_⟩
        rw [h, h17]; simp only [hb]; rw [hl]; simp only [sg, SlotFrame.sideList]; ring
      · refine ⟨.left, _, .tail _ (.tail _ (.head _)), ?_⟩
        rw [h, h17, hL]; simp only [hb]; rw [hl .left]; simp only [sg, SlotFrame.sideList]; ring

end CriticalFK.P1345
