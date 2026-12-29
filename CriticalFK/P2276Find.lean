import CriticalFK.P2276Owner

/-! P2276: the piece which does a step at which two labels become neighbours near Z (`find`). A new label has its triangle in the piece; two old labels meet in an end of the active edge, there the
root triangle of a ring is seen, and a bridge is found by `P2247.Closed.used`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2276
open I01 S03 P1856 P2051 P2052 P2129 P2246 P872 P873 P2045
open P865 (request_eq isRing Under Occurs)

variable {S : Scene}

/-! ### Points -/

/-- In a rim the next base begins where the base ends. -/
theorem cyc_end {D : EmbeddedDisk S.map} (hD : P659.Located D) {t u : Fl S} (h : Cyc D.boundary (label S t) (label S u)) :
    sideOrigin S.map (bs S.map u) = sideOrigin S.map (tutteFlip S.map (bs S.map t)) := by
  obtain ⟨i, h, h'⟩ := h
  have hx := P1118.located_exact hD
  have hi : i < D.filling.1 := by rw [← P656.boundary_length]; exact (List.getElem?_eq_some_iff.1 h).1
  obtain ⟨a, ha⟩ := P487.bd_exists D.filling.2 (by omega) i
  have hb := P487.bd_next D.filling.2 ha
  rw [← P160.boundary_mod] at hb
  rw [P656.boundary_length] at h'
  have e1 := Option.some.inj (h.symm.trans (P656.boundary_get_eq D hi ha))
  have e2 := Option.some.inj (h'.symm.trans (P656.boundary_get_eq D (Nat.mod_lt _ (by omega)) hb))
  have hv := hD.vertex.next a
  rw [hx.1] at hv
  rw [← P656.sideNumber_injective e1, ← P656.sideNumber_injective e2] at hv
  exact hv

theorem opp_label {t t' : Fl S} (h : label S t = label S t') : label S (opp S t) = label S (opp S t') := by
  have h1 : bs S.map t = bs S.map t' := P656.sideNumber_injective h
  have h2 : bs S.map (opp S t) = bs S.map (opp S t') := by rw [opp_bs, opp_bs, h1]
  exact congrArg sideNumber h2

/-- **The corner is an end of the active edge**: a triangle on each side of the active edge touches it. -/
theorem corner_edge {z : PeelState S.map} (hD : P659.Located z.disk) {q : ℕ} (hq : Edge z q) (ha : z.frame.active ∈ z.disk.boundary) {u : Fl S} (h : Cyc z.disk.boundary q (label S u)) :
    ∃ t t', label S t = z.frame.active ∧ label S t' = label S (opp S t) ∧ org S u ∈ S.tile t ∧ org S u ∈ S.tile t' := by
  have hx := P1118.located_exact hD
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : Fl S, label S t₁ = z.frame.active := rim_base hx ha
  have key : org S u = S.real.placement (sideOrigin S.map (tutteFlip S.map (bs S.map t₁))) ∨ org S u = S.real.placement (sideOrigin S.map (bs S.map t₁)) := by
    rcases hq with rfl | ⟨d, h1, h2⟩
    · rw [← ht₁] at h; exact .inl (congrArg S.real.placement (cyc_end hD h))
    · right
      have h3 : z.disk.dart d = bs S.map t₁ := P656.sideNumber_injective (h1.trans ht₁.symm)
      rw [hx.1, h3, ← opp_bs] at h2
      rw [← h2] at h
      have h4 := cyc_end hD (t := opp S t₁) h
      rw [opp_bs, P70.tutteFlip_involutive] at h4
      exact congrArg S.real.placement h4
  obtain ⟨⟨s₁, a1, a2⟩, s₂, a3, a4⟩ := corner_tile (S := S) (triangleOf S.map t₁)
  obtain ⟨⟨s₃, b1, b2⟩, s₄, b3, b4⟩ := corner_tile (S := S) (triangleOf S.map (opp S t₁))
  have e : (Sum.inr (triangleOf S.map (opp S t₁)) : TutteSide S.map) = tutteFlip S.map (bs S.map t₁) := opp_bs t₁
  rw [e] at b2 b4
  rw [P70.tutteFlip_involutive] at b4
  rcases key with h | h
  · exact ⟨s₂, s₃, a3.trans ht₁, b1.trans (opp_label (show label S s₂ = label S t₁ from a3)).symm, h ▸ a4, h ▸ b2⟩
  · exact ⟨s₁, s₄, a1.trans ht₁, b3.trans (opp_label (show label S s₁ = label S t₁ from a1)).symm, h ▸ a2, h ▸ b4⟩

/-! ### The active edge -/
section step
variable {z : PeelState S.map} {e : PeelEvent S.map} {t : Fl S}

theorem bs_mem {D : EmbeddedDisk S.map} (h : label S t ∈ D.boundary) : bs S.map t ∈ range D.dart := by
  obtain ⟨d, -, h1⟩ := P1312.mem_boundary.1 h
  exact ⟨d, P656.sideNumber_injective h1⟩

/-- At a face the other side of the active edge is not on the rim. -/
theorem root_free (hv : IsPeelEvent S.real.sample.2.1 z e) {s runs} (hs : e.step = .face s runs) (hx : Exact z.disk) (ht : label S t = z.frame.active) :
    label S (opp S t) ∉ z.disk.boundary := by
  intro hm
  obtain ⟨hpos, -, -, g, ⟨hf, hn, hc, hr⟩, -⟩ := P1343.event_face hv hs
  obtain ⟨i, hi1, hi2⟩ := P490.ct_surj (w := runWord s runs) (b := true) (c := 0) (by rw [P490.run_true]; exact hpos)
  have hi : faceBase e.child.filling.2 e.after.disk.filling.2 (runWord s runs) i = some (.inl (.inr true)) := by
    rw [P490.ring_base_true hi1, hi2, ite_eq_left rfl]
  obtain ⟨i, -, hi⟩ := P490.next_base ⟨i, hi⟩
  obtain ⟨d, hd, hd'⟩ := P1312.mem_boundary.1 hm
  have h1 : z.disk.dart (g (.inl (.inr false))) = bs S.map t := P656.sideNumber_injective (hr.trans ht.symm)
  have h2 : z.disk.dart (g (.inl (.inr true))) = bs S.map (opp S t) := by
    have := hf (.inl (.inr false))
    rw [show faceFlip e.child.filling.2 e.after.disk.filling.2 (.inl (.inr false)) = (.inl (.inr true) : FaceDart _ _ (runWord s runs).length) from rfl] at this
    rw [this, hx.1, h1, opp_bs]
  obtain rfl : d = g (.inl (.inr true)) := hv.1.1 (P656.sideNumber_injective (hd'.trans (congrArg sideNumber h2.symm)))
  refine P1312.next_uncrossed hd ?_
  rw [← hn, hi, ← hc]; trivial
end step

/-! ### Pieces -/

/-- A triangle of the central ring lies outside of the root disks. -/
theorem central_out {i a b} {t} (ht : Side (P1856.rawSides (pc S i (.central a b))) t) {n c} (hc : mosaicCaller S.real.sample n = some c) :
    .inl t ∉ nameDarts S.real.sample n := by
  intro hm
  obtain ⟨pair, hp⟩ := P865.cut_of hc
  have h1 := P865.in_roots hp hc hm
  obtain ⟨φ, R⟩ := central_ringed S.real.sample
  have hpn : (pc S i (.central a b)).panel = centralPanel S.real.sample := by unfold MosaicPiece.panel; rw [request_eq]
  rw [side_perm (raw_perm (request_eq _ _)), hpn, R.side_iff] at ht
  obtain ⟨j, c', rfl, -⟩ := ht
  obtain ⟨x1, x2⟩ := exact_cut hp
  obtain ⟨i1, i2⟩ := P505.embeddedCut_injective _ hp
  have hd := (P874.central_split S.real.sample hp).1
  have h2 := (P1343.central_tidy hp).2.2 j _ (R.label j c')
  cases ho : (centralPanel S.real.sample).outerBase j
  · obtain ⟨h3, h4⟩ := (bd_iff x2 i2).1 (h2.2 ho)
    rcases h1 with h1 | h1
    · exact disjoint_left.1 hd (base_mem x1 h1) h3
    · exact h4 h1
  · obtain ⟨h3, h4⟩ := (bd_iff x1 i1).1 (h2.1 ho)
    rcases h1 with h1 | h1
    · exact h4 h1
    · exact disjoint_left.1 hd h3 (base_mem x2 h1)

/-- A piece with a triangle, or a bridge, which uses up the dart d. -/
def User (S : Scene) (E : ℕ) (d : TutteSide S.map) : Prop := Solid S E ∧ ∃ i r, Num S E i r ∧ d ∈ Cs S i r

theorem flag_user (hF : S.Fit) {a t} (h : S.flag a = some t) {n c} (hc : mosaicCaller S.real.sample n = some c) (hm : .inl t ∈ nameDarts S.real.sample n) : User S a.1 (.inl t) := by
  obtain ⟨i, r, H, h1⟩ := num_of_flag h
  exact ⟨.inl ⟨a, t, rfl, h⟩, i, r, H, H.side_cons hF (by rintro x y rfl; exact central_out h1 hc hm) h1⟩

theorem slot_user (hF : S.Fit) (hL : AllLive S) {k y n t} (h : Slot S k y n (label S t)) : User S k (bs S.map t) := by
  obtain ⟨i, r, H, hr⟩ := num_of_slot h
  exact ⟨.inl (hL _ _ _ _ h), i, r, H, ((H.slot_iff hF hr t).1 ⟨_, _, h⟩).1⟩

theorem takes_user (hF : S.Fit) {k t} (hk : Bridge S k) (h : Takes S k (label S t)) : User S k (bs S.map t) := by
  obtain ⟨i, r, z, e, H, hj, -, -, h1, h2, h3, h4, h5, h6⟩ := jump_state hF h
  refine ⟨.inr hk, i, r, H, ?_⟩
  have m := bs_mem h4
  have g1 : bs S.map t ∉ range e.child.dart := fun hc => h6 ((P1343.step_keep h3 h4).1 ⟨_, hc, rfl⟩)
  have g2 : bs S.map t ∉ range e.after.disk.dart := fun hc => h5 ((P1343.step_keep h3 h4).2 ⟨_, hc, rfl⟩)
  cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hj
  all_goals exact ⟨e, h2, ⟨z, e, h1, h2, m, g2⟩, g1⟩

/-- A triangle at a point of Z: a piece uses up its base, or the base is open. -/
theorem user_or_op (hF : S.Fit) {Z : Set ℂ} (hZ : S.Covers Z) {P} (hP : P ∈ IGBlueprint.pt '' Z) {t t' : Fl S} (h : label S t' = label S t) (ht : P ∈ S.tile t') :
    (∃ E, User S E (bs S.map t)) ∨ Op S t := by
  obtain ⟨a, ha⟩ := P2045.seen hF hZ ⟨P, ht, hP⟩
  obtain ⟨i, r, H, h1⟩ := num_of_flag ha
  have h2 : Side (P1856.rawSides (pc S i r)) t := by
    rcases label_cases S h with rfl | rfl
    · exact h1
    · exact side_seam h1
  obtain ⟨b, hb, hbt⟩ := (H.place t).2 h2
  rcases H.used_or_open hF h2 with h3 | ⟨y, p, h3⟩
  · exact .inl ⟨a.1, .inl ⟨a, t', rfl, ha⟩, i, r, H, h3⟩
  · exact .inr ⟨b, y, p, hbt, t, hbt, by rw [hb]; exact h3⟩

/-- **The step at which two labels become neighbours near Z is done by a piece of the block.** -/
theorem find {η : ℝ} {Z : Set ℂ} (X : Sound S η Z) {n l e z} (he : (Trc S n)[l]? = some e) (hz : Stt S n l = some z) {a a' : Spot} {t u : Fl S} (ha : S.flag a = some t) (ha' : S.flag a' = some u)
    (hP : org S u ∈ IGBlueprint.pt '' Z) {D : EmbeddedDisk S.map} (hD : D = e.child ∨ D = e.after.disk) (h : Cyc D.boundary (label S t) (label S u)) (hn : ¬ Cyc z.disk.boundary (label S t) (label S u)) :
    ∃ E d, User S E d ∧ d ∈ At S.real.sample n l ∧ d ∉ range e.child.dart ∧ (a.1 = E ∨ a'.1 = E ∨ (label S t ∈ z.disk.boundary ∧ label S u ∈ z.disk.boundary)) := by
  have hF := X.fit
  obtain ⟨c, hc⟩ := P1118.caller_of_trace he
  obtain ⟨z', hz', hv, hx, hsp, hw⟩ := step_data hc he
  cases hz.symm.trans hz'
  have fD : Exact D ∧ Function.Injective D.dart := by
    obtain ⟨i1, i2⟩ := P505.isPeelEvent_injective hv
    rcases hD with rfl | rfl
    · exact ⟨child_exact he, i1⟩
    · exact ⟨after_exact he, i2⟩
  -- a new label
  have new : ∀ {b s}, S.flag b = some s → label S s ∈ D.boundary → label S s ∉ z.disk.boundary → User S b.1 (.inl s) ∧ .inl s ∈ At S.real.sample n l ∧ .inl s ∉ range e.child.dart := fun {b s} hb hm hm' => by
    obtain ⟨g1, g2⟩ := (bd_iff fD.1 fD.2).1 hm
    have g3 : bs S.map s ∈ range z.disk.dart := by rcases hD with rfl | rfl; exacts [hsp.child g1, hsp.after g1]
    have g4 : .inl s ∈ range z.disk.dart := by by_contra g; exact hm' ((bd_iff hx hv.1.1).2 ⟨g3, g⟩)
    have g5 : .inl s ∉ range e.child.dart ∧ .inl s ∉ range e.after.disk.dart := by
      rcases hD with rfl | rfl
      · exact ⟨g2, fun g => disjoint_left.1 hsp.disj g1 (base_mem (after_exact he) g)⟩
      · exact ⟨fun g => disjoint_left.1 hsp.disj (base_mem (child_exact he) g) g1, g2⟩
    have g6 : .inl s ∈ At S.real.sample n l := ⟨z, e, hz, he, g4, g5.2⟩
    exact ⟨flag_user hF hb hc (st_sub hc _ (at_sub _ g6)), g6, g5.1⟩
  by_cases h1 : label S t ∈ z.disk.boundary
  swap
  · obtain ⟨g1, g2, g3⟩ := new ha h.mem h1
    exact ⟨_, _, g1, g2, g3, .inl rfl⟩
  by_cases h2 : label S u ∈ z.disk.boundary
  swap
  · obtain ⟨g1, g2, g3⟩ := new ha' h.mem' h2
    exact ⟨_, _, g1, g2, g3, .inr (.inl rfl)⟩
  -- two old labels
  suffices ∃ E d, User S E d ∧ d ∈ At S.real.sample n l ∧ d ∉ range e.child.dart by
    obtain ⟨E, d, g1, g2, g3⟩ := this; exact ⟨E, d, g1, g2, g3, .inr (.inr ⟨h1, h2⟩)⟩
  obtain ⟨q, hq, hqu⟩ : ∃ q, Edge z q ∧ Cyc z.disk.boundary q (label S u) := by
    rcases hD with rfl | rfl
    · cases hs : e.step with
      | bridge s j => exact turn_child hv hs h hn
      | face s runs => exact absurd h1 (P961.face_child_new hv (P799.oldBoundary_of_subset hv.1.1 fun _ h => h) hs _ h.mem)
    · exact turn_after hv h h1 h2 hn
  have hact := P874.active_boundary hv.1
  obtain ⟨t₁, t₂, e1, e2, p1, p2⟩ := corner_edge (state_located hF hz) hq hact hqu
  have d1 : bs S.map t₁ ∈ range z.disk.dart := bs_mem (e1 ▸ hact)
  have d2 : bs S.map t₁ ∉ range e.child.dart := fun h => hsp.slot _ (.inl h) e1
  have d3 : bs S.map t₁ ∉ range e.after.disk.dart := fun h => hsp.slot _ (.inr h) e1
  have o1 : bs S.map (opp S t₁) ∈ range z.disk.dart := by rw [opp_bs]; exact flip_mem hx d1
  have o2 : bs S.map (opp S t₁) ∉ range e.child.dart := by rw [opp_bs, flip_iff (child_exact he)]; exact d2
  have o3 : bs S.map (opp S t₁) ∉ range e.after.disk.dart := by rw [opp_bs, flip_iff (after_exact he)]; exact d3
  cases hs : e.step with
  | face s runs =>
    -- the root triangle
    have b : bs S.map t₂ = bs S.map (opp S t₁) := P656.sideNumber_injective e2
    rw [← b] at o1 o2 o3
    obtain ⟨b₀, hb₀⟩ := P2045.seen hF X.covers ⟨_, p2, hP⟩
    have g4 : .inl t₂ ∈ range z.disk.dart := by
      by_contra g; exact root_free hv hs hx e1 (e2 ▸ (bd_iff hx hv.1.1).2 ⟨o1, g⟩)
    have g6 : .inl t₂ ∈ At S.real.sample n l := ⟨z, e, hz, he, g4, fun g => o3 (base_mem (after_exact he) g)⟩
    exact ⟨_, _, flag_user hF hb₀ hc (st_sub hc _ (at_sub _ g6)), g6, fun g => o2 (base_mem (child_exact he) g)⟩
  | bridge s j =>
    have A1 : bs S.map t₁ ∈ At S.real.sample n l := ⟨z, e, hz, he, d1, d3⟩
    have A2 : bs S.map (opp S t₁) ∈ At S.real.sample n l := ⟨z, e, hz, he, o1, o3⟩
    rcases user_or_op hF X.covers hP rfl p1 with ⟨E, g⟩ | g1
    · exact ⟨E, _, g, A1, d2⟩
    rcases user_or_op hF X.covers hP e2 p2 with ⟨E, g⟩ | g2
    · exact ⟨E, _, g, A2, o2⟩
    obtain ⟨E, ⟨y, m, y', m', g, -⟩ | ⟨hk, g, -⟩⟩ := X.closed.used t₁ ⟨_, p1, hP⟩ g1 g2
    · exact ⟨E, _, slot_user hF X.live g, A1, d2⟩
    · exact ⟨E, _, takes_user hF hk ⟨.inl hk, g⟩, A1, d2⟩
end CriticalFK.P2276
