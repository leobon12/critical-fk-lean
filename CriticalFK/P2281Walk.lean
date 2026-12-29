import CriticalFK.P2281Rims

/-! P2281: walking round a ring in two scenes. The letters between two neighbours on a rim have one common vertex (`vtx`), so they are seen if it lies in Z; the contacts over the crossed sides are the
same in both scenes (`P2247.crossed_same`), so the walk is the same (`walk`, `back`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2281
open I01 S03 P1856 P2051 P2052 P2128

section vertex
variable {n : ℕ+} {M : ST1.Decorated n} {N : ℕ} {w : Fin N → Bool} {δ : Fin N → Bool → TutteSide M} {β : Bool}

/-- The vertex at which the letter i begins, on the outer (`true`) or inner side of the ring. -/
def vtx (δ : Fin N → Bool → TutteSide M) (o : Bool) (i : Fin N) : ST1.FlagSphere M.1.val := sideOrigin M (if o then tutteFlip M (δ i false) else δ i false)

theorem origin_in (t : ST1.Flag n) : sideOrigin M (.inl t) ∈ range (ST1.flagInclusion M.1.val t) := ⟨_, rfl⟩
theorem end_in (t : ST1.Flag n) : sideOrigin M (tutteFlip M (.inl t)) ∈ range (ST1.flagInclusion M.1.val t) := by rw [P490.flip_origin]; exact ⟨_, rfl⟩

theorem vtx_in {o i t} (h : δ i false = .inl t) : vtx δ o i ∈ range (ST1.flagInclusion M.1.val t) := by
  unfold vtx; rw [h]; cases o
  · exact origin_in t
  · exact end_in t

theorem vtx_next (H : Loop M w δ β) (o : Bool) (j) : vtx δ o (cyclicNext j) = sideOrigin M (if o then δ j true else tutteFlip M (δ j true)) := by
  unfold vtx; rw [← H.flip j]; cases o
  · rfl
  · exact congrArg (sideOrigin M) (P70.tutteFlip_involutive M _)

theorem vtx_in' (H : Loop M w δ β) {o j t} (h : δ j true = .inl t) : vtx δ o (cyclicNext j) ∈ range (ST1.flagInclusion M.1.val t) := by
  rw [vtx_next H, h]; cases o
  · exact end_in t
  · exact origin_in t

theorem vtx_step (H : Loop M w δ β) {o i} (h : w i = !o) : vtx δ o (cyclicNext i) = vtx δ o i := by
  rw [vtx_next H]
  have h1 := H.next i
  unfold vtx
  cases o
  · rw [h] at h1
    change tutteNext M (δ i true) = δ i false at h1
    simp only [Bool.false_eq_true, ite_false]
    rw [← h1, P490.origin_end]
  · rw [h] at h1
    change tutteNext M (δ i false) = δ i true at h1
    simp only [ite_true]
    rw [← h1, P490.origin_end]

theorem hop_vtx (H : Loop M w δ β) {o j i} (h : Hop w o j i) : vtx δ o i = vtx δ o (cyclicNext j) := by
  induction h with
  | one => rfl
  | more h1 _ ih => rw [ih, vtx_step H h1]

theorem base_outer {i} (h : w i = true) : sideOrigin M (base w δ i) = vtx δ true i := by
  unfold base vtx; rw [P490.origin_end, h]; rfl
theorem base_inner (H : Loop M w δ β) {i} (h : w i = false) : sideOrigin M (base w δ i) = vtx δ false (cyclicNext i) := by
  unfold base; rw [vtx_next H, P490.origin_end, h]; rfl

theorem base_end (H : Loop M w δ β) {i} (h : w i = true) : sideOrigin M (tutteFlip M (base w δ i)) = vtx δ true (cyclicNext i) := by
  have h1 : tutteNext M (base w δ i) = δ i (w i) := by unfold base; rw [← H.next i]; exact P70.tutteNext_cube M _
  rw [← P490.origin_end, h1, vtx_next H, h]; rfl

theorem loop_half (H : Loop M w δ β) {i x t} (h : δ i x = .inl t) : δ i (!x) = .inl (seam M t) := by
  obtain ⟨u, h1, h2, -⟩ := H.tri i
  by_cases e : x = w i
  · subst e; rw [h1] at h; rw [← Sum.inl_injective h]; exact h2
  · have : x = !w i := by revert e; cases x <;> cases w i <;> simp
    subst this; rw [h2] at h; rw [← Sum.inl_injective h, Bool.not_not, P70.seam_involutive]; exact h1
end vertex

section scenes
variable {S S' : Scene} {η : ℝ} {Z : Set ℂ} {N₀ : ℕ} {N N' : ℕ} {w : Fin N → Bool} {δ : Fin N → Bool → TutteSide S.map} {w' : Fin N' → Bool} {δ' : Fin N' → Bool → TutteSide S'.map} {β : Bool}

theorem flag_half {a : Spot} {t} (h : S.flag a = some t) : S.flag (a.1,a.2.1,!a.2.2) = some (seam S.map t) := by
  obtain ⟨u, h1, h2⟩ := Option.map_eq_some_iff.1 h
  unfold Scene.flag
  rw [show ((S.piece (a.1,a.2.1,!a.2.2).1).bind fun p => (P1856.rawSides p)[(a.1,a.2.1,!a.2.2).2.1]?).bind crossedFlag = some u from h1, Option.map_some, ← h2]
  cases a.2.2
  · simp
  · simp [P70.seam_involutive S.map u]

/-- The place b shows the letter j in S and the letter j' in S'. -/
def At (S S' : Scene) {N N' : ℕ} (δ : Fin N → Bool → TutteSide S.map) (δ' : Fin N' → Bool → TutteSide S'.map) (b : Spot) (j : Fin N) (j' : Fin N') : Prop :=
  ∃ t t', S.flag b = some t ∧ δ j true = .inl t ∧ S'.flag b = some t' ∧ δ' j' true = .inl t'

theorem same_end (T : Twins S S' η Z N₀) (L : Loop S.map w δ β) (L' : Loop S'.map w' δ' β) {b t t' j j' x x'} (h1 : S.flag b = some t) (h2 : δ j x = .inl t) (h3 : S'.flag b = some t')
    (h4 : δ' j' x' = .inl t') : x' = x ∧ w' j' = w j := by
  obtain ⟨a1, a2⟩ := P2247.read_up L h2
  obtain ⟨b1, b2⟩ := P2247.read_up L' h4
  obtain ⟨u, c1, c2, c3⟩ := T.shape b h1
  obtain rfl := Option.some.inj (c1.symm.trans h3)
  refine ⟨by rw [a1, b1]; exact P2247.up_same T h1 h3 β, ?_⟩
  rw [a2, b2]; unfold P2247.hueOf; rw [c3]

/-- Any half of a letter will do. -/
theorem at_of (T : Twins S S' η Z N₀) (L : Loop S.map w δ β) (L' : Loop S'.map w' δ' β) {b t t' j j' x x'} (h1 : S.flag b = some t) (h2 : δ j x = .inl t) (h3 : S'.flag b = some t')
    (h4 : δ' j' x' = .inl t') : ∃ c : Spot, c.1 = b.1 ∧ c.2.1 = b.2.1 ∧ At S S' δ δ' c j j' := by
  obtain ⟨rfl, -⟩ := same_end T L L' h1 h2 h3 h4
  cases x'
  · exact ⟨(b.1,b.2.1,!b.2.2), rfl, rfl, _, _, flag_half h1, loop_half L h2, flag_half h3, loop_half L' h4⟩
  · exact ⟨b, rfl, rfl, _, _, h1, h2, h3, h4⟩

theorem At.kind (T : Twins S S' η Z N₀) (L : Loop S.map w δ β) (L' : Loop S'.map w' δ' β) {b j j'} (h : At S S' δ δ' b j j') : w' j' = w j := by
  obtain ⟨t, t', h1, h2, h3, h4⟩ := h; exact (same_end T L L' h1 h2 h3 h4).2

theorem At.uniq (T : Twins S S' η Z N₀) (L : Loop S.map w δ β) (L' : Loop S'.map w' δ' β) {b c i j i' j'} (h : At S S' δ δ' b i i') (g : At S S' δ δ' c j j') : i = j ↔ i' = j' := by
  obtain ⟨t, t', h1, h2, h3, h4⟩ := h
  obtain ⟨u, u', g1, g2, g3, g4⟩ := g
  have key := T.same b c
  rw [h1, h3, g1, g3, Option.some.injEq, Option.some.injEq] at key
  constructor
  · rintro rfl
    have := key.1 (Sum.inl_injective (h2.symm.trans g2))
    exact (L'.inj _ _ _ _ (h4.trans ((congrArg Sum.inl this).trans g4.symm))).1
  · rintro rfl
    have := key.2 (Sum.inl_injective (h4.symm.trans g4))
    exact (L.inj _ _ _ _ (h2.trans ((congrArg Sum.inl this).trans g2.symm))).1

variable (P : Pair S S' η Z N₀) (hC : P2247.Closed S Z) (L : Loop S.map w δ β) (L' : Loop S'.map w' δ' β)
include P hC L L'

/-- One letter forwards. -/
theorem fwd {b j j'} (h : At S S' δ δ' b j j') {o} (hZ : S.real.placement (vtx δ o (cyclicNext j)) ∈ IGBlueprint.pt '' Z) : ∃ c, At S S' δ δ' c (cyclicNext j) (cyclicNext j') := by
  obtain ⟨t, t', h1, h2, h3, h4⟩ := h
  have f := L.flip j
  have f' := L'.flip j'
  rw [h2] at f
  rw [h4] at f'
  obtain ⟨c, hc⟩ := P.twins.cover.seen Z P.twins.covers (ST1.across S.map.1.val 1 t) ⟨_, ⟨_, vtx_in (o := o) f.symm, rfl⟩, hZ⟩
  obtain ⟨u', g1, g2⟩ := P2247.crossed_same P hC (a := b) (c := c) ⟨t, h1, hc⟩
  obtain rfl := Option.some.inj (h3.symm.trans g1)
  obtain ⟨c', -, -, h⟩ := at_of P.twins L L' hc f.symm g2 f'.symm
  exact ⟨c', h⟩

/-- One letter backwards. -/
theorem bwd {c j i'} (h : At S S' δ δ' c (cyclicNext j) i') {o} (hZ : S.real.placement (vtx δ o (cyclicNext j)) ∈ IGBlueprint.pt '' Z) : ∃ b j', At S S' δ δ' b j j' ∧ cyclicNext j' = i' := by
  obtain ⟨t, t', h1, h2, h3, h4⟩ := h
  have k1 := loop_half L h2
  have k2 := loop_half L' h4
  obtain ⟨u, hu⟩ := L.cross j true
  have f := L.flip j
  rw [Bool.not_true] at k1 k2
  rw [hu, k1] at f
  have f' := L'.flip' i'
  rw [k2] at f'
  have e : ST1.across S.map.1.val 1 (seam S.map t) = u := by rw [← Sum.inl_injective f]; exact P70.across_involutive S.map.1.val 1 u
  obtain ⟨b, hb⟩ := P.twins.cover.seen Z P.twins.covers u ⟨_, ⟨_, vtx_in' L (o := o) hu, rfl⟩, hZ⟩
  obtain ⟨u', g1, g2⟩ := P2247.crossed_same P hC (a := (c.1,c.2.1,!c.2.2)) (c := b) ⟨_, flag_half h1, by rw [e]; exact hb⟩
  obtain rfl := Option.some.inj ((flag_half h3).symm.trans g1)
  exact ⟨b, cyclicPrev i', ⟨u, _, hb, hu, g2, f'.symm⟩, next_prev i'⟩

/-- **The next letter of one kind is the same.** -/
theorem walk {o j i} (h : Hop w o j i) : ∀ {b j'}, At S S' δ δ' b j j' → S.real.placement (vtx δ o (cyclicNext j)) ∈ IGBlueprint.pt '' Z → ∃ c i', At S S' δ δ' c i i' ∧ Hop w' o j' i' := by
  induction h with
  | one h1 =>
    intro b j' hb hZ
    obtain ⟨c, hc⟩ := fwd P hC L L' hb hZ
    exact ⟨c, _, hc, .one ((hc.kind P.twins L L').trans h1)⟩
  | more h1 _ ih =>
    intro b j' hb hZ
    obtain ⟨c, hc⟩ := fwd P hC L L' hb hZ
    obtain ⟨d, i', h2, h3⟩ := ih hc (by rw [vtx_step L h1]; exact hZ)
    exact ⟨d, i', h2, .more ((hc.kind P.twins L L').trans h1) h3⟩

/-- **The letter before is the same.** -/
theorem back {o j i} (h : Hop w o j i) : ∀ {c i'}, At S S' δ δ' c i i' → S.real.placement (vtx δ o (cyclicNext j)) ∈ IGBlueprint.pt '' Z → ∃ b j', At S S' δ δ' b j j' ∧ Hop w' o j' i' := by
  induction h with
  | one h1 =>
    intro c i' hc hZ
    obtain ⟨b, j', hb, rfl⟩ := bwd P hC L L' hc hZ
    exact ⟨b, j', hb, .one ((hc.kind P.twins L L').trans h1)⟩
  | more h1 _ ih =>
    intro c i' hc hZ
    obtain ⟨d, k', hd, h2⟩ := ih hc (by rw [vtx_step L h1]; exact hZ)
    obtain ⟨b, j', hb, rfl⟩ := bwd P hC L L' hd hZ
    exact ⟨b, j', hb, .more ((hd.kind P.twins L L').trans h1) h2⟩
end scenes
end CriticalFK.P2281
#print axioms CriticalFK.P2281.back
#print axioms CriticalFK.P2281.base_end
