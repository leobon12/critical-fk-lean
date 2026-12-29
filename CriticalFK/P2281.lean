import CriticalFK.P2281View
import CriticalFK.P2246Plan

/-! P2281: **`P2246.Gap6`**, the doors of a ring (`Gap6_of`). Walk round the ring in S from the known letter to its neighbour: all triangles on the way touch the corner P, so they are seen, and the walk is the
same in S' (`walk`, `back`). The root letter is the same in both scenes (`root_fwd`, `root_back`); there `Corners` of the frontier before the ring gives the old neighbour. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2281
open I01 S03 P1856 P2051 P2052 P2246 P2129
open P865 (request_eq isRing)
open P2128 (Loop lb)

section
variable {S S' : Scene} {η : ℝ} {Z : Set ℂ} {N₀ E : ℕ} {N N' : ℕ} {w : Fin N → Bool} {δ : Fin N → Bool → TutteSide S.map} {w' : Fin N' → Bool} {δ' : Fin N' → Bool → TutteSide S'.map} {β : Bool}
  {A : TutteSide S.map} {A' : TutteSide S'.map} {r : Fin N} {r' : Fin N'}

/-- The label at the root of the ring is seen if the active edge has an end in Z. -/
theorem act_seen (V : View S E w δ β A r) (hs : ∀ t, (S.tile t ∩ IGBlueprint.pt '' Z).Nonempty → ∃ a, S.flag a = some t)
    (h : S.real.placement (sideOrigin S.map A) ∈ IGBlueprint.pt '' Z ∨ S.real.placement (sideOrigin S.map (tutteFlip S.map A)) ∈ IGBlueprint.pt '' Z) : ∃ c u, S.flag c = some u ∧ label S u = lb A := by
  obtain ⟨t, ht⟩ := V.rims.loop.cross r true
  have e : A = .inr (triangleOf S.map (opp S t)) := by
    have h1 : tutteFlip S.map A = bs S.map t := V.rims.root.symm.trans (base_flag V.rims.loop ht)
    have h2 : bs S.map (opp S t) = A := by rw [opp_bs, ← h1, P70.tutteFlip_involutive]
    exact h2.symm
  obtain ⟨⟨t₁, h1, h2⟩, t₂, h3, h4⟩ := corner_tile (S := S) (triangleOf S.map (opp S t))
  rw [← e] at h1 h2 h3 h4
  rcases h with h | h
  · obtain ⟨a, ha⟩ := hs t₁ ⟨_, h2, h⟩; exact ⟨a, _, ha, h1⟩
  · obtain ⟨a, ha⟩ := hs t₂ ⟨_, h4, h⟩; exact ⟨a, _, ha, h3⟩

/-- **The root of the ring is found again in S'**, and so is the active slot. -/
theorem root_fwd (P : Pair S S' η Z N₀) (V : View S E w δ β A r) (V' : View S' E w' δ' β A' r') {b j'} (h : At S S' δ δ' b r j') {c u u'} (hc : S.flag c = some u) (hl : label S u = lb A)
    (hc' : S'.flag c = some u') : j' = r' ∧ label S' u' = lb A' := by
  obtain ⟨t, t', h1, h2, h3, h4⟩ := h
  obtain ⟨h0, hk, y, h5⟩ := V.out b true t h1 h2
  obtain ⟨y₀, p, h6⟩ := V.free b true t c u h1 h2 hc hl
  have hk' : Bridge S' b.1 ∨ P2246.Ring S' b.1 := hk.imp (bridge_iff P.data) (ring_iff P.data)
  have h7 := P2247.move P hc hc' h6 (hl ▸ h5) fun v q h => zero_pos P.fits.2 hk' h
  exact V'.into b j' true t' _ h3 h4 h0 ⟨hk', y, 0, h7⟩

/-- **The root of the ring in S' is the root in S**, if the active slot is seen in S'. -/
theorem root_back (P : Pair S S' η Z N₀) (V : View S E w δ β A r) (V' : View S' E w' δ' β A' r') {b j} (h : At S S' δ δ' b j r') {c u u'} (hc : S.flag c = some u) (hc' : S'.flag c = some u')
    (hl : label S' u' = lb A') : j = r := by
  obtain ⟨t, t', h1, h2, h3, h4⟩ := h
  obtain ⟨h0, hk, y, h5⟩ := V'.out b true t' h3 h4
  obtain ⟨y₀, p, h6⟩ := V'.free b true t' c u' h3 h4 hc' hl
  exact (V.into b j true t _ h1 h2 h0 (takes_same P.fits.1 P.fits.2 P.data P.twins hc hc' ⟨y₀, p, u', hc', h6⟩ ⟨hk, y, 0, hl ▸ h5⟩)).1

/-- A flag of the slice E shows a letter in both scenes. -/
theorem start (P : Pair S S' η Z N₀) (V : View S E w δ β A r) (V' : View S' E w' δ' β A' r') {a t t'} (h : S.flag a = some t) (h' : S'.flag a = some t') (hE : a.1 = E) :
    ∃ c i i', At S S' δ δ' c i i' ∧ label S t = lb (base w δ i) := by
  obtain ⟨i, x, h1⟩ := V.own a t h hE
  obtain ⟨i', x', h2⟩ := V'.own a t' h' hE
  obtain ⟨c, -, -, h3⟩ := at_of P.twins V.rims.loop V'.rims.loop h h1 h' h2
  exact ⟨c, i, i', h3, (congrArg lb (base_flag V.rims.loop h1)).symm⟩

theorem at_label (P : Pair S S' η Z N₀) (V : View S E w δ β A r) (V' : View S' E w' δ' β A' r') {c i i'} (g : At S S' δ δ' c i i') {a t t'} (h : S.flag a = some t) (h' : S'.flag a = some t')
    (hl : label S t = lb (base w δ i)) : label S' t' = lb (base w' δ' i') := by
  obtain ⟨u, u', h1, h2, h3, h4⟩ := g
  have e : label S u = lb (base w δ i) := (congrArg lb (base_flag V.rims.loop h2)).symm
  have e' : label S' u' = lb (base w' δ' i') := (congrArg lb (base_flag V'.rims.loop h4)).symm
  rw [← e']; exact (label_iff P.twins h h1 h' h3).1 (hl.trans e.symm)

/-- **The corner at a door of a ring**, in the direction of the rim. -/
theorem ring_core (hη : 0 ≤ η) (P : Pair S S' η Z N₀) (hC : P2247.Closed S Z) (V : View S E w δ β A r) (V' : View S' E w' δ' β A' r') {p : ST1.Sphere} (hZ : Room Z p (20 * η))
    (Cor : Corners S S' η p E) {c : Bool} {a a' : Spot} {t u : Fl S} {t' u' : Fl S'} (W : Two S S' a a' t u t' u') (hp : org S u = p) (hn : Cyc (rear S E c) (label S t) (label S u))
    (hnew : ¬ Cyc (front S E) (label S t) (label S u)) (hh : a.1 = E ∨ a'.1 = E ∨ (label S t ∈ front S E ∧ label S u ∈ front S E)) :
    Cyc (rear S' E c) (label S' t') (label S' u') ∨ Worse S S' η p E := by
  have L := V.rims.loop
  have L' := V'.rims.loop
  have pZ : p ∈ IGBlueprint.pt '' Z := hZ p (by rw [dist_self]; linarith)
  have pZ' : org S' u' ∈ IGBlueprint.pt '' Z := by
    have h := corner_move P.twins W hη (d := true) (by change Room Z (org S u) _; rw [hp]; exact hZ)
    change dist (org S' u') (org S u) ≤ _ at h
    rw [hp] at h
    exact hZ _ (by linarith)
  have hp : S.real.placement (sideOrigin S.map (bs S.map u)) = p := hp
  have hs := P.twins.cover.seen Z P.twins.covers
  have hs' := P.twins.cover'.seen Z P.twins.drawn.covers
  have flipA : tutteFlip S.map (base w δ r) = A := by rw [V.rims.root, P70.tutteFlip_involutive]
  -- both letters of a pair of new labels
  have pair {o j i} {v v' : Fl S} {b b' : Spot} {x x' : Fl S'} (h : Hop w o j i) (hv : S.real.placement (vtx δ o (cyclicNext j)) = p) (g : S.flag b = some v) (g' : S'.flag b = some x) (k : S.flag b' = some v')
      (k' : S'.flag b' = some x') (e : label S v = lb (base w δ j)) (e' : label S v' = lb (base w δ i)) (hE : b.1 = E ∨ b'.1 = E) : ∃ c c' j' i', At S S' δ δ' c j j' ∧ At S S' δ δ' c' i i' ∧ Hop w' o j' i' := by
    rcases hE with hE | hE
    · obtain ⟨c, l, l', h1, h2⟩ := start P V V' g g' hE
      obtain rfl := base_inj L (h2.symm.trans e)
      obtain ⟨c', i', h3, h4⟩ := walk P hC L L' h h1 (hv ▸ pZ)
      exact ⟨c, c', l', i', h1, h3, h4⟩
    · obtain ⟨c, l, l', h1, h2⟩ := start P V V' k k' hE
      obtain rfl := base_inj L (h2.symm.trans e')
      obtain ⟨c', j', h3, h4⟩ := back P hC L L' h h1 (hv ▸ pZ)
      exact ⟨c', c, j', l', h3, h1, h4⟩
  -- the active slot at p, with its old neighbours
  have old (h : S.real.placement (sideOrigin S.map A) = p ∨ S.real.placement (sideOrigin S.map (tutteFlip S.map A)) = p) : ∃ c₀ u₀ u₀', S.flag c₀ = some u₀ ∧ S'.flag c₀ = some u₀' ∧ label S u₀ = lb A := by
    obtain ⟨c₀, u₀, h1, h2⟩ := act_seen (Z := Z) V hs (h.imp (fun h => by rw [h]; exact pZ) fun h => by rw [h]; exact pZ)
    obtain ⟨u₀', h3, -⟩ := P.twins.shape c₀ h1
    exact ⟨c₀, u₀, u₀', h1, h3, h2⟩
  have right {c₀ u₀ u₀'} (h1 : S.flag c₀ = some u₀) (h2 : S'.flag c₀ = some u₀') (h3 : label S u₀ = lb A) (h4 : label S' u₀' = lb A') (h : Cyc (front S E) (lb A) (label S u)) :
      Cyc (front S' E) (lb A') (label S' u') ∨ Worse S S' η p E := by
    have := Cor true c₀ a' u₀ u u₀' u' ⟨h1, W.two, h2, W.two'⟩ hp (by rw [h3]; exact h) (by rw [h4]; exact V'.rims.act)
    rwa [h4] at this
  have left {c₀ u₀ u₀'} (h1 : S.flag c₀ = some u₀) (h2 : S'.flag c₀ = some u₀') (h3 : label S u₀ = lb A) (h4 : label S' u₀' = lb A') (hA : S.real.placement (sideOrigin S.map A) = p)
      (h : Cyc (front S E) (label S t) (lb A)) : Cyc (front S' E) (label S' t') (lb A') ∨ Worse S S' η p E := by
    have e : bs S.map u₀ = A := P656.sideNumber_injective h3
    have := Cor false c₀ a u₀ t u₀' t' ⟨h1, W.one, h2, W.one'⟩ (by change S.real.placement (sideOrigin S.map (bs S.map u₀)) = p; rw [e]; exact hA) (by rw [h3]; exact h) (by rw [h4]; exact V'.rims.act)
    rwa [h4] at this
  cases c with
  | true =>
    left
    obtain ⟨j, i, hj, h, e1, e2⟩ := V.rims.child' hn
    have hv : S.real.placement (vtx δ false (cyclicNext j)) = p := by
      rw [← base_inner L hj, ← hp, show bs S.map u = base w δ j from P656.sideNumber_injective e2]
    obtain ⟨c, c', j', i', h1, h2, h3⟩ := pair h hv W.two W.two' W.one W.one' e2 e1 (hh.elim .inr fun h => h.elim .inl fun h => absurd (e1 ▸ h.1) (V.rims.off i))
    rw [at_label P V V' h2 W.one W.one' e1, at_label P V V' h1 W.two W.two' e2]
    exact V'.rims.child ((h1.kind P.twins L L').trans hj) h3
  | false =>
    rcases V.rims.cases hn with ⟨j, i, hj, h, hi, hjr, e1, e2⟩ | ⟨j, hj, h, hjr, e1, h0⟩ | ⟨i, h, hi, e2, h0⟩ | ⟨hone, h0, h0'⟩ | h0
    · left
      have hv : S.real.placement (vtx δ true (cyclicNext j)) = p := by
        rw [← hop_vtx L h, ← base_outer h.kind, ← hp, show bs S.map u = base w δ i from P656.sideNumber_injective e2]
      obtain ⟨c, c', j', i', h1, h2, h3⟩ := pair h hv W.one W.one' W.two W.two' e1 e2 (hh.elim .inl fun h => h.elim .inr fun h => absurd (e1 ▸ h.1) (V.rims.off j))
      have k1 := at_label P V V' h1 W.one W.one' e1
      have k2 := at_label P V V' h2 W.two W.two' e2
      have hv' : S'.real.placement (vtx δ' true i') ∈ IGBlueprint.pt '' Z := by
        rw [← base_outer h3.kind, ← show bs S'.map u' = base w' δ' i' from P656.sideNumber_injective k2]; exact pZ'
      have seen' (h : S'.real.placement (sideOrigin S'.map A') ∈ IGBlueprint.pt '' Z ∨ S'.real.placement (sideOrigin S'.map (tutteFlip S'.map A')) ∈ IGBlueprint.pt '' Z) :
          ∃ c₀ u₀ u₀', S.flag c₀ = some u₀ ∧ S'.flag c₀ = some u₀' ∧ label S' u₀' = lb A' := by
        obtain ⟨c₀, u₀', g1, g2⟩ := act_seen V' hs' h
        obtain ⟨u₀, g3⟩ := Option.isSome_iff_exists.1 ((P.twins.isSome c₀).trans (by rw [g1]; rfl))
        exact ⟨c₀, u₀, u₀', g3, g1, g2⟩
      rw [k1, k2]
      refine V'.rims.new ((h1.kind P.twins L L').trans hj) h3 (fun hr => ?_) fun hr => ?_
      · subst hr
        obtain ⟨c₀, u₀, u₀', g1, g2, g3⟩ := seen' (.inr (by rw [← V'.rims.root, base_outer h3.kind]; exact hv'))
        exact hi (root_back P V V' h2 g1 g2 g3)
      · subst hr
        obtain ⟨c₀, u₀, u₀', g1, g2, g3⟩ := seen' (.inl (by
          rw [show A' = tutteFlip S'.map (base w' δ' j') by rw [V'.rims.root, P70.tutteFlip_involutive], base_end L' V'.rims.outer, ← hop_vtx L' h3]; exact hv'))
        exact hjr (root_back P V V' h1 g1 g2 g3)
    · have hA : S.real.placement (sideOrigin S.map (tutteFlip S.map A)) = p := by rw [← V.locF A (bs S.map u) h0]; exact hp
      have hv : S.real.placement (vtx δ true (cyclicNext j)) = p := by rw [← hop_vtx L h, ← base_outer V.rims.outer, V.rims.root]; exact hA
      have hE : a.1 = E := by
        rcases hh with h1 | h1 | h1
        · exact h1
        · obtain ⟨-, l, -, -, h2⟩ := start P V V' W.two W.two' h1
          exact absurd (h2 ▸ h0.mem') (V.rims.off l)
        · exact absurd (e1 ▸ h1.1) (V.rims.off j)
      obtain ⟨c, l, j', h1, h2⟩ := start P V V' W.one W.one' hE
      obtain rfl := base_inj L (h2.symm.trans e1)
      obtain ⟨c', k', h3, h4⟩ := walk P hC L L' h h1 (hv ▸ pZ)
      obtain ⟨c₀, u₀, u₀', g1, g2, g3⟩ := old (.inr hA)
      obtain ⟨rfl, g4⟩ := root_fwd P V V' h3 g1 g3 g2
      refine (right g1 g2 g3 g4 h0).imp_left fun g => ?_
      rw [at_label P V V' h1 W.one W.one' e1]
      exact V'.rims.last ((h1.kind P.twins L L').trans hj) h4 (fun h5 => hjr ((h1.uniq P.twins L L' h3).2 h5)) g
    · have hv : S.real.placement (vtx δ true (cyclicNext r)) = p := by
        rw [← hop_vtx L h, ← base_outer h.kind, ← hp, show bs S.map u = base w δ i from P656.sideNumber_injective e2]
      have hA : S.real.placement (sideOrigin S.map A) = p := by rw [← flipA, base_end L V.rims.outer]; exact hv
      have hE : a'.1 = E := by
        rcases hh with h1 | h1 | h1
        · obtain ⟨-, l, -, -, h2⟩ := start P V V' W.one W.one' h1
          exact absurd (h2 ▸ h0.mem) (V.rims.off l)
        · exact h1
        · exact absurd (e2 ▸ h1.2) (V.rims.off i)
      obtain ⟨c, l, i', h1, h2⟩ := start P V V' W.two W.two' hE
      obtain rfl := base_inj L (h2.symm.trans e2)
      obtain ⟨c', k', h3, h4⟩ := back P hC L L' h h1 (hv ▸ pZ)
      obtain ⟨c₀, u₀, u₀', g1, g2, g3⟩ := old (.inl hA)
      obtain ⟨rfl, g4⟩ := root_fwd P V V' h3 g1 g3 g2
      refine (left g1 g2 g3 g4 hA h0).imp_left fun g => ?_
      rw [at_label P V V' h1 W.two W.two' e2]
      exact V'.rims.head h4 (fun h5 => hi ((h1.uniq P.twins L L' h3).2 h5)) g
    · have hA : S.real.placement (sideOrigin S.map (tutteFlip S.map A)) = p := by rw [← V.locF A (bs S.map u) h0']; exact hp
      have hA' : S.real.placement (sideOrigin S.map A) = p := by rw [V.locF (bs S.map t) A h0, ← V.locU (bs S.map t) (bs S.map u) hn]; exact hp
      have hv {k} (h : Hop w true k r) : S.real.placement (vtx δ true (cyclicNext k)) ∈ IGBlueprint.pt '' Z := by
        rw [← hop_vtx L h, ← base_outer V.rims.outer, V.rims.root, hA]; exact pZ
      have ex (k) : Hop w true k r := by
        obtain ⟨l, hl⟩ := hop_exists V.rims.outer k
        obtain rfl := hone l hl.kind
        exact hl
      obtain ⟨b₀, t₀, l1, l2⟩ := V.live
      obtain ⟨t₀', l3, -⟩ := P.twins.shape b₀ l1
      obtain ⟨c, k, k', h1, -⟩ := start P V V' l1 l3 l2
      obtain ⟨c₁, l', h2, -⟩ := walk P hC L L' (ex k) h1 (hv (ex k))
      obtain ⟨c₀, u₀, u₀', g1, g2, g3⟩ := old (.inr hA)
      obtain ⟨rfl, g4⟩ := root_fwd P V V' h2 g1 g3 g2
      obtain ⟨c₂, m', h3, h4⟩ := walk P hC L L' (ex r) h2 (hv (ex r))
      obtain rfl := (h2.uniq P.twins L L' h3).1 rfl
      rcases right g1 g2 g3 g4 h0' with g | g
      swap
      · exact .inr g
      exact (left g1 g2 g3 g4 hA' h0).imp_left fun g' => V'.rims.none h4 g' g
    · exact absurd h0 hnew
end

/-- **`P2246.Gap6`: the doors of a ring.** -/
theorem Gap6_of : CriticalFK.P2246.Gap6 := by
  intro _ S S' η Z N hη P C _ p E c hZ hK _ hCor d a a' t u t' u' W hp hn hnew hh
  have hnc : ¬ Central S E := by
    rintro ⟨x, y, h⟩
    rcases hK with ⟨_, _, h'⟩ | ⟨_, _, _, _, h'⟩ <;> cases h.symm.trans h'
  obtain ⟨i, q, H, hr⟩ := ring_num hK
  obtain ⟨i', q', H', hr'⟩ := ring_num (ring_iff P.data hK)
  obtain ⟨n, w, δ, A, r, V⟩ := view_of P.fits.1 H hr
  obtain ⟨n', w', δ', A', r', V'⟩ := view_of P.fits.2 H' hr'
  rw [← (P2247.kinds P.data H H').2.2.2.2] at V'
  have hnew := hnew hnc
  have hh := hh hK
  suffices h : Next d (rear S' E c) (label S' t') (label S' u') ∨ Worse S S' η p E from h.imp_right .inr
  cases d with
  | true => exact ring_core hη P C V V' hZ (hCor hnc) W hp hn hnew hh
  | false =>
    refine ring_core hη P C V V' hZ (hCor hnc) ⟨W.two, W.one, W.two', W.one'⟩ hp hn hnew ?_
    rcases hh with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h.symm)
end CriticalFK.P2281
#print axioms CriticalFK.P2281.Gap6_of
