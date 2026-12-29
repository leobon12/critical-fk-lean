import CriticalFK.P2130Meet
import CriticalFK.P2130Stage
import CriticalFK.P1647Slots

/-! P2130: a triangle stands at one place of a sweep or terminal disk (`place_once`); a rim label of a sweep on a small loop has one of the heights which
`P2130Stage` counts (`left_low`); a ring which is a piece of its own lies on a large loop (`ring_large`). -/
noncomputable section
open Set
open scoped Classical ENNReal
namespace CriticalFK.P2130
open I01 S03 P1856 P872 P2138 P873 P965

variable {x : PalmSample}

section once
variable {k : ℕ} {y : FiniteSample k} {z : PeelState (ST1.representative y.1.1)} {e : PeelEvent (ST1.representative y.1.1)}

theorem panel_nodup (_hz : Exact z.disk) (h : IsPeelEvent y z e) (lo hi : ℕ) : ((facePanel y z e).sides lo hi).Nodup := by
  have key : ∀ r : RingPanel (ST1.representative y.1.1), r = facePanel y z e → ∀ i j v, v ∈ r.flag i → v ∈ r.flag j → i = j := by
    intro r hr
    rcases hs : e.step with ⟨s, j⟩ | ⟨s, runs⟩
    · unfold facePanel at hr; simp only [hs] at hr; subst hr; exact fun i => i.elim0
    · obtain ⟨-, -, -, e₀, q1, q2, q3, -⟩ := P1343.event_face h hs
      have hex : ∃ g, FacePanelIdentification y z s runs e.child e.after.disk g := ⟨e₀, q1, q2, q3⟩
      unfold facePanel at hr; simp only [hs] at hr
      replace hr := hr.trans (dite_eq_left hex)
      subst hr
      intro i j v h1 h2
      have := hex.choose.injective (h.1.1 ((P874.crossed_some h1).trans (P874.crossed_some h2).symm))
      simp only [Sum.inr.injEq, Prod.mk.injEq] at this
      exact this.1
  unfold RingPanel.sides
  exact (List.Nodup.filterMap (fun i j v hi hj => key _ rfl i j v hi hj) ((List.nodup_finRange _).filter _)).map Sum.inl_injective
end once

section piece
variable {P : ℝ} {h : ℕ} {m : MosaicMarks} {p : MosaicPiece x} {j : ℕ} {a : S12.Address} {t u : MosaicTime}

theorem step_nodup {i z e} (H : Step p a i z e) : (P2046.stepSides (some z) e (facePanel x.2.1)).Nodup := by
  obtain ⟨c, hc⟩ := P1118.caller_of_trace H.trace
  obtain ⟨z', hz', -, -, hs, -⟩ := step_data hc H.trace
  cases H.state.symm.trans hz'
  have hchild : e.child.sides.Nodup := (darts_nodup _).map (P1118.child_fit H.trace).injective
  have hact : z.activeSides.Nodup := ((darts_nodup _).map H.valid.1.1).filter _
  have hoff : ∀ d ∈ z.activeSides, d ∉ e.child.sides := fun d h1 h2 =>
    hs.slot d (.inl (mem_sides.1 h2)) (by simpa using (List.mem_filter.1 h1).2)
  have hring : ∀ d, d ∈ (facePanel x.2.1 z e).sides 0 (facePanel x.2.1 z e).outer → (∃ s runs, e.step = .face s runs) → d ∉ z.activeSides ∧ d ∉ e.child.sides := fun d h1 ⟨s, runs, h2⟩ => by
    obtain ⟨v, rfl⟩ := ring_crossed h1
    exact ⟨active_base (P874.active_boundary H.valid.1) H.exact, fun h3 =>
      (exposed_at hc H.trace H.state (ring_side ⟨s, runs, h2, h1⟩ ⟨_, rfl⟩)).2 (mem_sides.1 h3)⟩
  unfold P2046.stepSides
  dsimp only
  cases hst : e.step with
  | bridge s j =>
    rw [List.append_nil]
    exact List.nodup_append.2 ⟨hact, hchild, fun d h1 d' h2 e => hoff d h1 (e ▸ h2)⟩
  | face s runs =>
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨hact, panel_nodup H.exact H.valid _ _, fun d h1 d' h2 e => ?_⟩, hchild, fun d h1 d' h2 e => ?_⟩
    · exact (hring d' h2 ⟨s, runs, hst⟩).1 (e ▸ h1)
    · rcases List.mem_append.1 h1 with h1 | h1
      · exact hoff d h1 (e ▸ h2)
      · exact (hring d h1 ⟨s, runs, hst⟩).2 (e ▸ h2)

/-- **A crossed side stands at one place of a sweep or a terminal disk.** -/
theorem place_once (hp : (finiteMosaicPieces x P h m)[j]? = some p) (hk : Kind p) {n n' : ℕ} {v} (hn : (rawSides p)[n]? = some (.inl v)) (hn' : (rawSides p)[n']? = some (.inl v)) : n = n' := by
  have hg := P1118.piece_get hp
  rcases hk with ⟨a, t, u, hr⟩ | ⟨a, t, hr⟩
  · rw [hr] at hg
    simp only [rawSides, hr] at hn hn'
    obtain ⟨i, z, e, l, H, h1, h2⟩ := (sweep_get hr hg _ _).1 hn
    obtain ⟨i', z', e', l', H', h1', h2'⟩ := (sweep_get hr hg _ _).1 hn'
    obtain ⟨c, hc⟩ := P1118.caller_of_trace H.trace
    have key : ∀ {i : ℕ} {z : PeelState (ST1.representative x.2.1.1.1)} {e : PeelEvent (ST1.representative x.2.1.1.1)} {l : ℕ}, Step p a i z e → (P2046.stepSides (some z) e (facePanel x.2.1))[l]? = some (.inl v) → (.inl v : TutteSide (ST1.representative x.2.1.1.1)) ∈ At x a (p.first + i) := by
      intro i z e l H h1
      rcases (step_get H _ _).1 h1 with ⟨-, h5 | h5, -⟩ | ⟨l', -, h5⟩
      · exact absurd h5 (active_base (P874.active_boundary H.valid.1) H.exact)
      · exact (exposed_at hc H.trace H.state (ring_side h5 ⟨_, rfl⟩)).1
      · exact child_at hc H.trace (mem_sides.1 (List.mem_of_getElem? h5))
    obtain rfl : i = i' := by
      by_contra hne
      exact disjoint_left.1 (at_disj hc (show p.first + i ≠ p.first + i' by omega)) (key H h1) (key H' h1')
    obtain rfl := Option.some.inj (H.event.symm.trans H'.event)
    obtain rfl := Option.some.inj (H.before.symm.trans H'.before)
    rw [h2, h2', ((step_nodup H).getElem?_inj (List.getElem?_eq_some_iff.1 h1).1).1 (h1.trans h1'.symm)]
  · have hm := List.mem_of_getElem? hn
    simp only [rawSides, hr] at hn hn' hm
    cases hD : p.terminalCell with
    | none => simp [hD] at hm
    | some D =>
      simp only [hD, Option.map_some, Option.getD_some] at hn hn'
      have h1 : D.sides.Nodup := (darts_nodup _).map (P1118.terminal_darts hp hr hD).1.injective
      exact (h1.getElem?_inj (List.getElem?_eq_some_iff.1 hn).1).1 (hn.trans hn'.symm)

theorem nat_le {n : ℕ} {s : ℕ∞} {d : ℝ} (hd : 0 ≤ d) (h1 : (n : ℕ∞) ≤ s) (h2 : (s : ℝ≥0∞) ≤ ENNReal.ofReal d) : (n : ℝ) ≤ d := by
  have h3 : ((n : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal d := le_trans (by exact_mod_cast h1) h2
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at h3
  exact (ENNReal.ofReal_le_ofReal_iff hd).1 h3

/-- The labels at the end of a sweep which are counted. -/
def Labels (p : MosaicPiece x) (d : ℝ) : Set ℕ := {v | ∃ w, p.after = some w ∧ (v = w.frame.active ∨ v = w.frame.target ∨
  ∃ s, ∃ y ∈ LowSet (lenAt p s) 0 p.events.length d, (w.frame.sideList s)[y]? = some v)}

/-- **A rim label of a sweep on a small loop.** -/
theorem left_low (hp : (finiteMosaicPieces x P h m)[j]? = some p) (hv : p.Valid P (mosaicRequests h) m) {d : ℝ} (hd : 0 ≤ d) {v} (hL : Left p (triangleOf _ v))
    (hs : (size (ST1.representative x.2.1.1.1) v : ℝ≥0∞) ≤ ENNReal.ofReal d) : sideNumber (.inr (triangleOf _ v) : TutteSide (ST1.representative x.2.1.1.1)) ∈ Labels p d := by
  obtain ⟨⟨a, t, u, hr⟩, z, w, hz, hw, h1, h2⟩ := hL
  have hg := P1118.piece_get hp
  rw [hr] at hg
  have h3 := hv.2.2.2
  rw [hr] at h3
  obtain ⟨-, -, h4, h5⟩ := h3
  have hz' : mosaicState x a (p.first + 0) = some z := by rw [← hz, hg]; rfl
  have hw' : mosaicState x a (p.first + p.events.length) = some w := by
    rw [h5, Nat.add_sub_cancel' h4.le, ← hw, hg]; rfl
  set V := sideNumber (.inr (triangleOf _ v) : TutteSide (ST1.representative x.2.1.1.1)) with hV
  obtain ⟨c, hc⟩ := P1118.caller_of_state hw'
  have hlen : 0 < (mosaicTrace x a).length := by
    obtain ⟨y, H⟩ := step_of hg (List.getElem?_eq_getElem (show 0 < p.events.length by omega))
    have := (List.getElem?_eq_some_iff.1 H.trace).1
    omega
  refine ⟨w, hw, ?_⟩
  rcases (P1647.mem_boundary (P1647.valid_state hc hlen hw')).1 h1 with h6 | h6 | ⟨s, y, h6⟩
  · exact .inl h6
  · exact .inr (.inl h6)
  refine .inr (.inr ⟨s, y, ?_, h6⟩)
  -- the step which makes the label
  obtain ⟨i, hi, b, b', hb, hb', h7, h8⟩ : ∃ i < p.events.length, ∃ b b', mosaicState x a (p.first + i) = some b ∧ mosaicState x a (p.first + i + 1) = some b' ∧
      V ∉ b.disk.boundary ∧ V ∈ b'.disk.boundary := by
    by_contra hn
    push Not at hn
    have key : ∀ i ≤ p.events.length, ∀ b, mosaicState x a (p.first + i) = some b → V ∉ b.disk.boundary := by
      intro i
      induction i with
      | zero => intro _ b hb; cases hz'.symm.trans hb; exact h2
      | succ i ih =>
        intro hi b' hb'
        obtain ⟨b, H⟩ := step_of hg (List.getElem?_eq_getElem (show i < p.events.length by omega))
        exact hn i (by omega) b b' H.state hb' (ih (by omega) b H.state)
    exact key _ le_rfl w hw' h1
  obtain ⟨b₁, H⟩ := step_of hg (List.getElem?_eq_getElem hi)
  cases hb.symm.trans H.state
  obtain ⟨b₂, hb₂, -, -, hsp, h9⟩ := step_data hc H.trace
  cases hb.symm.trans hb₂
  cases hb'.symm.trans h9
  set e := p.events[i]
  have fa := P1118.state_fit hb'
  -- it is the base of a triangle of the ring
  have hring : Ringed x.2.1 b e (triangleOf _ v) := by
    obtain ⟨r, -, hr'⟩ := P1312.mem_boundary.1 h8
    have hr'' : e.after.disk.dart r = .inr (triangleOf _ v) := P656.sideNumber_injective hr'
    have m1 : (.inr (triangleOf _ v) : TutteSide (ST1.representative x.2.1.1.1)) ∈ range e.after.disk.dart := ⟨r, hr''⟩
    rcases base_in H.exact (hsp.after m1) with k1 | k1
    · exact absurd k1 h7
    rcases step_cover H.exact H.valid k1 with k2 | k2 | k2
    · obtain ⟨q, -, hq⟩ := in_base (P1118.child_fit H.trace).exact k2
      exact (disjoint_left.1 hsp.disj ⟨q, hq⟩ m1).elim
    · exact k2
    · exact absurd h8 (in_off fa.exact fa.injective k2)
  obtain ⟨s', runs, hst, v', hv', hm⟩ := hring
  have hsize : (runs.length : ℝ) ≤ d := by
    have k1 := face_size H.exact H.valid hst hm
    have k2 : size (ST1.representative x.2.1.1.1) v' = size _ v := size_seam _ hv'
    refine nat_le hd (le_trans ?_ (k1.trans k2.le)) hs
    exact_mod_cast Nat.le_add_right _ _
  -- lengths
  have L0 : lenAt p s i = (b.frame.sideList s).length := by rw [lenAt_eq hg s hi.le]; exact P1647.sideLen_eq hb s
  have L1 : lenAt p s (i + 1) = (e.after.frame.sideList s).length := by rw [lenAt_eq hg s hi]; exact P1647.sideLen_eq hb' s
  have L2 : lenAt p s p.events.length = (w.frame.sideList s).length := by rw [lenAt_eq hg s le_rfl]; exact P1647.sideLen_eq hw' s
  have o1 := P1647.side_old hc hlen (show p.first + i + 1 ≤ p.first + p.events.length by omega) hb' hw' h6
  have o2 := o1.2 (o1.1.1 h8)
  have o3 := P1647.side_old hc hlen (Nat.le_succ (p.first + i)) hb hb' o2
  have o4 : y < (e.after.frame.sideList s).length := (List.getElem?_eq_some_iff.1 o2).1
  have o5 : (b.frame.sideList s).length ≤ y := by
    by_contra hn
    apply h7
    rw [o3.1]
    obtain ⟨q, q1, q2, q3⟩ := Nat.sInf_mem (s := {l | ∃ q, p.first + i ≤ q ∧ q ≤ (p.first + i).succ ∧ l = sideLen x a q s}) ⟨_, _, le_rfl, Nat.le_succ _, rfl⟩
    have q4 : low x a (p.first + i) (p.first + i).succ s = sideLen x a q s := q3
    rw [q4]
    rcases (show q = p.first + i ∨ q = p.first + i + 1 by omega) with rfl | rfl
    · rw [P1647.sideLen_eq hb s]; omega
    · rw [P1647.sideLen_eq hb' s]; exact o4
  have o6 : (e.after.frame.sideList s).length ≤ (b.frame.sideList s).length + runs.length := by
    have k := H.valid.2.2.2.1
    rw [hst] at k
    simp only [S08.lengthStep] at k
    split_ifs at k
    have k := Option.some.inj k
    have k1 := congrArg S08.SideLengths.left k
    have k2 := congrArg S08.SideLengths.right k
    cases s <;> cases s' <;> simp only [S08.SideLengths.set, S08.SideLengths.get, S08.SlotFrame.lengths, S08.SlotFrame.sideList] at k1 k2 ⊢ <;> omega
  refine ⟨by rw [L2]; exact (List.getElem?_eq_some_iff.1 h6).1, i, Nat.zero_le _, hi, by omega, by omega, ?_⟩
  rw [L0, L1]
  have : ((e.after.frame.sideList s).length : ℝ) ≤ (b.frame.sideList s).length + runs.length := by exact_mod_cast o6
  linarith

/-- A ring which is a piece of its own. -/
theorem ring_large (hp : (finiteMosaicPieces x P h m)[j]? = some p) (hv : p.Valid P (mosaicRequests h) m) {d : ℝ} (hd : 0 ≤ d)
    (hcut : ∀ r ∈ mosaicRequests h, ∀ a κ, P1481.FaceLike r a κ → 0 < κ → d ≤ κ * P) (hb : d < palmBlue x) (hk : ¬ Kind p) {v} (hm : (.inl v : TutteSide _) ∈ rawSides p) :
    ¬ (size (ST1.representative x.2.1.1.1) v : ℝ≥0∞) ≤ ENNReal.ofReal d := by
  intro hs
  have hg := P1118.piece_get hp
  have hq := List.mem_of_getElem? (request_get hp)
  have face : ∀ a κ, P1481.FaceLike p.request a κ → 0 < κ → (∃ lo hi, (.inl v : TutteSide _) ∈ p.panel.sides lo hi) → False := by
    intro a κ hr hκ ⟨lo, hi, hv'⟩
    have h1 := hcut _ hq a κ hr hκ
    have h2 : (mosaicJump x a P κ true (m.2[j]?.getD 0)).isSome := by
      rw [hg] at hv
      refine P1311.jump_piece (r := p.request) (f := true) ?_ hv
      rcases hr with hr | ⟨t, u, hr⟩ <;> rw [hr] <;> rfl
    obtain ⟨⟨i, e⟩, h2⟩ := Option.isSome_iff_exists.1 h2
    obtain ⟨i', h3, h4⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨e', h5, h6⟩ := Option.bind_eq_some_iff.1 h4
    cases h6
    obtain ⟨c, hc⟩ := P1118.caller_of_trace h5
    obtain ⟨z, hz, hev, hx, -, -⟩ := step_data hc h5
    have h7 := (List.mem_filter.1 (List.mem_of_getElem? h3)).2
    rw [h5] at h7
    cases hst : e.step with
    | bridge s l => simp [hst] at h7
    | face s runs =>
      simp only [Option.map_some, hst, decide_eq_true_eq, true_and] at h7
      have hpan : p.panel = facePanel x.2.1 z e := by
        rw [hg]
        rcases hr with hr | ⟨t, u, hr⟩ <;> rw [hr] <;> simp [readMosaicPiece, MosaicRequest.address, h2, MosaicPiece.panel, hz]
      rw [hpan] at hv'
      have h8 := nat_le hd (face_size hx hev hst hv') hs
      have h9 : ((max runs.length runs.sum : ℕ) : ℝ) ≤ ((runs.length + runs.sum : ℕ) : ℝ) := by exact_mod_cast max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      push_cast at h7 h8 h9
      linarith
  cases hr : p.request with
  | fresh a => simp [rawSides, MosaicPiece.sides, hr] at hm
  | sweep a t u => exact hk (.inl ⟨a, t, u, hr⟩)
  | terminal a t => exact hk (.inr ⟨a, t, hr⟩)
  | central t u =>
    replace hm := (P1856.raw_central hr).mem_iff.1 hm
    have : p.panel = centralPanel x := by unfold MosaicPiece.panel; rw [hr]
    rw [this] at hm
    exact absurd (nat_le hd (central_size x hm) hs) (not_le.2 hb)
  | face a κ =>
    have hκ := hv.2.2.2
    rw [hr] at hκ
    simp only [rawSides, MosaicPiece.sides, hr] at hm
    exact face a κ (by rw [hr]; exact .inl rfl) hκ.1 ⟨_, _, hm⟩
  | chunk a κ t u =>
    have hκ := hv.2.2.2
    rw [hr] at hκ
    simp only [rawSides, MosaicPiece.sides, hr] at hm
    exact face a κ (by rw [hr]; exact .inr ⟨t, u, rfl⟩) hκ.1 ⟨_, _, hm⟩
  | bridge a κ =>
    simp only [rawSides, MosaicPiece.sides, hr] at hm
    cases hB : p.before with
    | none => simp [hB] at hm
    | some z =>
      simp only [hB, Option.map_some, Option.getD_some] at hm
      rw [hg, hr] at hB hv
      have h2 := P1311.jump_piece (r := .bridge a κ) (f := false) rfl hv
      obtain ⟨⟨i, e⟩, h2⟩ := Option.isSome_iff_exists.1 h2
      obtain ⟨i', h3, h4⟩ := Option.bind_eq_some_iff.1 h2
      obtain ⟨e', h5, h6⟩ := Option.bind_eq_some_iff.1 h4
      cases h6
      obtain ⟨c, hc⟩ := P1118.caller_of_trace h5
      obtain ⟨z', hz, hev, hx, -, -⟩ := step_data hc h5
      simp only [readMosaicPiece, MosaicRequest.address, h2] at hB
      cases hz.symm.trans hB
      exact active_base (P874.active_boundary hev.1) hx hm
end piece

end CriticalFK.P2130
#print axioms CriticalFK.P2130.place_once
#print axioms CriticalFK.P2130.left_low
#print axioms CriticalFK.P2130.ring_large
