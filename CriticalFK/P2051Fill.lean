import CriticalFK.P2051Chain

/-! P2051: two scenes with the same data. `fill`: if the actual scene S has a place a at a slot which is anchored, then S' has at this slot a place which is drawn near a in S.
`fill_or`: so it is the same place, or the slot is one of the few which two lines give to places which are near on one loop, or a small loop is at hand.
`contact`: where the slots are filled in the same way, the contact over the base is the same. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2051
open I01 P1856

/-- Everything finite which two candidates have in common. -/
structure Twins (S S' : Scene) (η : ℝ) (Z : Set ℂ) (N : ℕ) : Prop where
  facts : Facts S N
  facts' : Facts S' N
  cover : Cover S N
  cover' : Cover S' N
  rigid : ∀ k, LocalRigid S S' N k
  cross : Cross S S'
  fine : S.Fine η
  covers : S.Covers Z
  drawn : Drawn S S' η Z

theorem opp_seam (S : Scene) (t : Fl S) : opp S (S03.seam S.map t) = S03.seam S.map (opp S t) := by
  have h : (S03.seam S.map t).1.1 = t.1.1 := by
    unfold S03.seam; split <;> simp [ST1.across, ST1.edgeFlip]
  have h' := opp_edge S t
  unfold opp S03.seam side at *
  simp only [h, h']
  split <;> rfl

theorem Drawn.refl {S : Scene} {η : ℝ} {Z : Set ℂ} (hη : 0 ≤ η) (h : S.Fine η) (hc : S.Covers Z) : Drawn S S η Z :=
  ⟨h, hc, fun _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl, fun a t u h1 h2 _ x hx x' hx' => by
    obtain rfl := Option.some.inj (h1.symm.trans h2)
    linarith [h t x hx x' hx']⟩

theorem path (n m : ℕ) : ∃ (g : ℕ → ℕ) (l : ℕ), g 0 = n ∧ g l = m ∧ (∀ i < l, g (i+1) = g i + 1 ∨ g i = g (i+1) + 1) ∧
    (∀ i ≤ l, g i ≤ max n m) ∧ ∀ i ≤ l, ∀ j ≤ l, |(g i : ℝ) - g j| ≤ |(n : ℝ) - m| := by
  rcases le_total n m with h | h
  · refine ⟨fun i => n + i, m - n, by simp, by simp; omega, fun i _ => Or.inl (by simp only []; omega), fun i hi => by simp; omega, fun i hi j hj => ?_⟩
    have h1 : (i : ℝ) ≤ m - n := by rw [← Nat.cast_sub h]; exact_mod_cast hi
    have h2 : (j : ℝ) ≤ m - n := by rw [← Nat.cast_sub h]; exact_mod_cast hj
    have h3 : (0:ℝ) ≤ i := by positivity
    have h4 : (0:ℝ) ≤ j := by positivity
    rw [abs_sub_comm (n : ℝ) m, abs_of_nonneg (by linarith : (0:ℝ) ≤ m - n), abs_le]
    push_cast; constructor <;> linarith
  · refine ⟨fun i => n - i, n - m, by simp, by simp; omega, fun i hi => Or.inr (by dsimp only; omega), fun i hi => by dsimp only; omega, fun i hi j hj => ?_⟩
    have h1 : (i : ℝ) ≤ n - m := by rw [← Nat.cast_sub h]; exact_mod_cast hi
    have h2 : (j : ℝ) ≤ n - m := by rw [← Nat.cast_sub h]; exact_mod_cast hj
    have h3 : (0:ℝ) ≤ i := by positivity
    have h4 : (0:ℝ) ≤ j := by positivity
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ (n:ℝ) - m), abs_le]
    simp only []
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    constructor <;> linarith

section
variable {S S' : Scene} {η : ℝ} {Z : Set ℂ} {N : ℕ} (T : Twins S S' η Z N)
include T

theorem Twins.same (a c : Spot) : S.flag a = S.flag c ↔ S'.flag a = S'.flag c := by
  by_cases h : a.1 = c.1
  · obtain ⟨k, n, b⟩ := a; obtain ⟨k', n', b'⟩ := c
    obtain rfl : k = k' := h
    exact (T.rigid k).same n b n' b'
  · exact T.cross.same a c h

theorem Twins.shape (a : Spot) {t : Fl S} (h : S.flag a = some t) : ∃ t', S'.flag a = some t' ∧ t'.2 = t.2 ∧ side S' t' = side S t := by
  have h1 := (T.rigid a.1).shape a.2.1 a.2.2
  rw [show (a.1,a.2.1,a.2.2) = a from rfl, h] at h1
  cases h2 : S'.flag a with
  | none => rw [h2] at h1; simp at h1
  | some t' =>
    rw [h2] at h1
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    exact ⟨t', rfl, h1.1.symm, h1.2.symm⟩

theorem Twins.isSome (a : Spot) : (S.flag a).isSome = (S'.flag a).isSome := by
  have h1 := congrArg Option.isSome ((T.rigid a.1).shape a.2.1 a.2.2)
  simpa using h1

/-- **The slot is filled near by.** -/
theorem Twins.fill {κ ρ R : ℝ} (hη : 0 ≤ η) (hκ : 0 ≤ κ) (hM : PortMesh Z κ ρ S) {a : Spot} {t : Fl S} (ha : S.flag a = some t)
    {y₀ p₀ : ℕ} (hO : Open S a y₀ p₀) {o : ST1.Sphere} (hoa : o ∈ S.tile t) (ho : ∀ x, dist x o ≤ R + 20 * η → x ∈ pt '' Z)
    {k y n m : ℕ} (hs : Slot S k y n (label S t)) {c : Spot} (hc : Behind S c k y m) (hm : |(n : ℝ) - m| ≤ ρ * S.real.scale)
    (hR : 2 * N * (κ + 10 * η) + 20 * η ≤ R) :
    ∃ a', Stands S' k y n a' ∧ Within S o a' (2 * N * (κ + 10 * η) + 20 * η) := by
  have hN : (0:ℝ) ≤ N := by positivity
  have hb : (0:ℝ) ≤ N * (κ + 10 * η) := by positivity
  obtain ⟨hck, r, hr, hcs⟩ := hc
  have occ : ∀ i ≤ max n m, ∃ v, Slot S k y i v := fun i hi => by
    rcases le_total n m with h | h
    · rw [max_eq_right h] at hi; exact T.facts.slotDown _ _ _ _ _ hcs hi
    · rw [max_eq_left h] at hi; exact T.facts.slotDown _ _ _ _ _ hs hi
  -- from n to m in S
  obtain ⟨g, l, g0, g1, g2, g3, g4⟩ := path n m
  obtain ⟨b, ⟨u, y₁, p₁, b1, b2, b3⟩, hw⟩ := chain (R := R) hη hκ T.facts T.cover (Drawn.refl hη T.fine T.covers) hM ho (k := k) (y := y) ⟨c, r, hck, hr⟩ g l g2
    (fun i hi => occ _ (g3 i hi)) (fun i hi j hj => (g4 i hi j hj).trans hm) (a₀ := a) ⟨t, y₀, p₀, ha, by rwa [g0], hO⟩ (D₀ := η)
    (fun x hx => T.fine t x (by rwa [spot_eq ha] at hx) o hoa) (by linarith)
  rw [g1] at b2
  -- behind the slot m
  have hbr : label S u = label S (opp S r) := T.facts.slotOne _ _ _ _ _ b2 hcs
  have hwr : ∀ x ∈ S.tile r, dist x o ≤ N * (κ + 10 * η) + 5 * η := fun x hx => by
    obtain ⟨x1, h1⟩ := tile_nonempty S u
    obtain ⟨x2, h2⟩ := tile_nonempty S (opp S r)
    have e1 := hw x1 (by rwa [spot_eq b1])
    have e2 := fine_step T.fine (tile_same S hbr) h1 h2
    have e3 := fine_step T.fine (tile_opp S r) hx h2
    linarith [dist_triangle x x2 o, dist_triangle x2 x1 o, dist_comm x1 x2]
  have hZr : (S.tile r ∩ pt '' Z).Nonempty := by
    obtain ⟨x, hx⟩ := tile_nonempty S r
    exact ⟨x, hx, ho x (by linarith [hwr x hx])⟩
  -- the same in S'
  obtain ⟨-, r', hr', hcs'⟩ : Behind S' c k y m := by
    have := ((T.rigid k).back c.2.1 c.2.2 y m).1 (by rw [← hck]; exact ⟨rfl, r, hr, by rwa [hck]⟩)
    rwa [← hck] at this ⊢
  have hwr' : ∀ x ∈ S'.tile (opp S' r'), dist x o ≤ N * (κ + 10 * η) + 9 * η := fun x hx => by
    obtain ⟨x1, h1⟩ := tile_nonempty S r
    obtain ⟨x2, h2⟩ := tile_nonempty S' r'
    have e1 := T.drawn.close c r r' hr hr' (Or.inl hZr) x1 h1 x2 h2
    have e2 := fine_step T.drawn.fine (tile_opp S' r') h2 hx
    linarith [dist_triangle x x2 o, dist_triangle x2 x1 o, dist_comm x1 x2, dist_comm x2 x, hwr x1 h1]
  have hZ' : (S'.tile (opp S' r') ∩ pt '' Z).Nonempty := by
    obtain ⟨x, hx⟩ := tile_nonempty S' (opp S' r')
    exact ⟨x, hx, ho x (by linarith [hwr' x hx])⟩
  obtain ⟨a₁, y₂, p₂, c1, c2⟩ := T.cover'.openSlot Z T.drawn.covers k y m _ hcs' ⟨c, r', hck, hr'⟩ hZ'
  have hw₁ : Within S o a₁ (N * (κ + 10 * η) + 11 * η) := fun x hx => by
    obtain ⟨u₁, hu₁⟩ := open_flag ((T.drawn.rim _ _ _).1 c2.toRim)
    rw [spot_eq hu₁] at hx
    obtain ⟨x2, h2, h3⟩ := hZ'
    have e1 := T.drawn.close a₁ u₁ _ hu₁ c1 (Or.inr ⟨x2, h2, h3⟩) x hx x2 h2
    linarith [dist_triangle x x2 o, hwr' x2 h2]
  -- back to n in S'
  obtain ⟨g, l, g0, g1, g2, g3, g4⟩ := path m n
  obtain ⟨a', h1, h2⟩ := chain (R := R) hη hκ T.facts' T.cover' T.drawn hM ho (k := k) (y := y) ⟨c, r', hck, hr'⟩ g l g2
    (fun i hi => ((T.rigid k).slots y _).1 (occ _ (by rw [max_comm]; exact g3 i hi)))
    (fun i hi j hj => (g4 i hi j hj).trans (by rwa [abs_sub_comm])) (a₀ := a₁) ⟨_, y₂, p₂, c1, by rwa [g0], c2⟩ hw₁ (by linarith)
  rw [g1] at h1
  exact ⟨a', h1, fun x hx => (h2 x hx).trans (by linarith)⟩

/-- The slots at which the label of a stands are filled in S' with the label of a too. -/
def Good (S S' : Scene) (a : Spot) : Prop := ∃ t t', S.flag a = some t ∧ S'.flag a = some t' ∧ (∃ k y n, Slot S k y n (label S t) ∧ ∃ c u, c.1 = k ∧ S.flag c = some u) ∧
  ∀ k y n, Slot S k y n (label S t) → Slot S' k y n (label S' t')

/-- a lies on a loop with at most δ P flags. -/
def Small (S : Scene) (δ : ℝ) (a : Spot) : Prop := ∃ t, S.flag a = some t ∧ (S.loopSize t : ℝ≥0∞) ≤ ENNReal.ofReal (δ * S.real.scale)

/-- The exceptional slots of S. -/
def BadSlot (S : Scene) (Z : Set ℂ) (δ β : ℝ) (k y : ℕ) : Set ℕ :=
  {n | (∃ l l' : (ℕ × ℕ) × ℤ × ℤ, Line S k y l.1 l.2.1 l.2.2 ∧ Line S k y l'.1 l'.2.1 l'.2.2 ∧ l ≠ l' ∧ n ∈ TwoAt S Z β k y l l') ∨
    ∃ l : (ℕ × ℕ) × ℤ × ℤ, Line S k y l.1 l.2.1 l.2.2 ∧ ∃ a' p', S.Near Z a' ∧ a'.1 = l.1.1 ∧ Rim S a' l.1.2 p' ∧ Small S δ a' ∧ (n : ℤ) = l.2.1 * p' + l.2.2}


theorem Twins.fill_or {κ ρ R δ β κ₁ : ℝ} (hη : 0 ≤ η) (hκ : 0 ≤ κ) (hM : PortMesh Z κ ρ S) (hL : NearOnLoop Z δ β κ₁ S)
    {a : Spot} {t : Fl S} (ha : S.flag a = some t) {y₀ p₀ : ℕ} (hO : Open S a y₀ p₀) {o : ST1.Sphere} (hoa : o ∈ S.tile t)
    (ho : ∀ x, dist x o ≤ R + 20 * η → x ∈ pt '' Z) (hA : Anchored S ρ a)
    (hR : 2 * N * (κ + 10 * η) + 20 * η ≤ R) (hκ₁ : 2 * N * (κ + 10 * η) + 20 * η ≤ κ₁) (hR0 : 0 ≤ R) (hS : ¬ Small S δ a)
    (hB : ∀ k y n, Slot S k y n (label S t) → n ∉ BadSlot S Z δ β k y) : Good S S' a := by
  obtain ⟨t₀, h0, h1, h2⟩ := hA
  obtain rfl := Option.some.inj (ha.symm.trans h0)
  obtain ⟨t', ht', -, -⟩ := T.shape a ha
  refine ⟨t, t', ha, ht', ?_, fun k y n hs => ?_⟩
  · obtain ⟨k, y, n, hs⟩ := h1
    obtain ⟨m, c, ⟨hc, u, hu, -⟩, -⟩ := h2 k y n hs
    exact ⟨k, y, n, hs, c, u, hc, hu⟩
  obtain ⟨m, c, hc, hm⟩ := h2 k y n hs
  obtain ⟨a', ⟨u, y', p', e1, e2, e3⟩, hw⟩ := T.fill hη hκ hM ha hO hoa ho hs hc hm hR
  have hO' := (T.drawn.rim _ _ _).1 e3.toRim
  obtain ⟨u₀, hu, hup⟩ := id hO'
  obtain ⟨t₁, ht₁, htp⟩ := id hO
  obtain rfl := Option.some.inj (ha.symm.trans ht₁)
  obtain ⟨u₁, hu₁, hup'⟩ := e3
  obtain rfl := Option.some.inj (e1.symm.trans hu₁)
  -- the two lines
  obtain ⟨σ, w, l1, l2⟩ := T.cover.onLine k y n _ (a.1,y₀) p₀ hs htp
  obtain ⟨σ', w', l3, l4⟩ := T.cover'.onLine k y n _ (a'.1,y') p' e2 hup'
  have l3 := (T.cross.line _ _ _ _ _).2 l3
  have hoZ : o ∈ pt '' Z := ho o (by rw [dist_self]; linarith)
  have hNa : S.Near Z a := ⟨o, by rwa [spot_eq ha], hoZ⟩
  have hNa' : S.Near Z a' := by
    obtain ⟨x, hx⟩ := tile_nonempty S u₀
    exact ⟨x, by rwa [spot_eq hu], ho x (by have := hw x (by rwa [spot_eq hu]); linarith)⟩
  by_cases hl : (((a.1,y₀),σ,w) : (ℕ × ℕ) × ℤ × ℤ) = ((a'.1,y'),σ',w')
  · -- the same line: the same place
    simp only [Prod.mk.injEq] at hl
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := hl
    have hp : p₀ = p' := by
      rw [q3, q4] at l2
      have h3 : σ' * (p₀ : ℤ) = σ' * p' := by linarith
      rcases T.cover.signs _ _ _ _ _ l3 with hs | hs <;> rw [hs] at h3 <;> simp at h3 <;> exact h3
    have h4 : Rim S' a y₀ p₀ := (T.drawn.rim _ _ _).2 hO.toRim
    obtain ⟨t₂, h5, h6⟩ := h4
    obtain rfl := Option.some.inj (ht'.symm.trans h5)
    rw [q1, q2, hp] at h6
    rw [T.facts'.portOne _ _ _ _ _ h6 (port_rim S' hup')]
    exact e2
  · exfalso
    have hSa' : ¬ Small S δ a' := fun h => hB k y n hs (Or.inr ⟨((a'.1,y'),σ',w'), l3, a', p', hNa', rfl, hO', h, l4⟩)
    refine hB k y n hs (Or.inl ⟨((a.1,y₀),σ,w), ((a'.1,y'),σ',w'), l1, l3, hl, ⟨_, hs⟩, a, a', p₀, p', t, u₀, hNa, rfl, rfl, ha, hu, port_rim S htp, hup, l2, l4, ?_⟩)
    refine hL t u₀ (fun h => hS ⟨t, ha, h⟩) (fun h => hSa' ⟨u₀, hu, h⟩) ⟨o, hoa, hoZ⟩ ?_
    obtain ⟨x, hx⟩ := tile_nonempty S u₀
    exact ⟨o, hoa, x, hx, by rw [dist_comm]; exact (hw x (by rwa [spot_eq hu])).trans hκ₁⟩

/-- **A contact over a base with an open label.** -/
theorem Twins.contact {t : Fl S} {a c : Spot} (ha : S.flag a = some t) (hG : Good S S' a) (hc : S.flag c = some (opp S t))
    (hZ : (S.tile (opp S t) ∩ pt '' Z).Nonempty) (hc' : ∀ c₂ y p, S.flag c₂ = some (opp S t) → Open S c₂ y p → Good S S' c₂) :
    ∀ t', S'.flag a = some t' → S'.flag c = some (opp S' t') := by
  intro t' ht'
  obtain ⟨t₀, t₁, h0, h1, ⟨k, y, n, hs, hk⟩, h2⟩ := hG
  obtain rfl := Option.some.inj (ha.symm.trans h0)
  obtain rfl := Option.some.inj (ht'.symm.trans h1)
  have hs' := h2 k y n hs
  have hbit : t'.2 = t.2 := by
    obtain ⟨t₂, e1, e2, -⟩ := T.shape a ha
    obtain rfl := Option.some.inj (ht'.symm.trans e1); exact e2
  rcases T.facts.beyond t k y n c hs hc with ⟨c', e1, e2⟩ | ⟨y', n', hs2⟩
  · -- the neighbour lies in the piece which uses up the label
    rw [hc] at e2
    have hb : Behind S (k,c'.2.1,c'.2.2) k y n := ⟨rfl, _, by rw [← e1]; exact e2, by rwa [opp_opp]⟩
    obtain ⟨-, r, hr, hrs⟩ := ((T.rigid k).back _ _ _ _).1 hb
    rw [← e1] at hr
    obtain ⟨r₁, f1, f2, -⟩ := T.shape c' e2
    obtain rfl := Option.some.inj (hr.symm.trans f1)
    have h3 : opp S' r = t' := label_bit S' (T.facts'.slotOne _ _ _ _ _ hrs hs') (by
      rw [opp_bit, f2, opp_bit, Bool.not_not, hbit])
    rw [(T.same c c').1 (hc.trans e2.symm), hr, ← h3, opp_opp]
  · -- the neighbour is open too
    obtain ⟨c₂, y₂, p₂, e1, e2⟩ := T.cover.openSlot Z T.covers k y' n' _ hs2 hk hZ
    obtain ⟨u, u', f1, f2, -, f3⟩ := hc' c₂ y₂ p₂ e1 e2
    obtain rfl := Option.some.inj (e1.symm.trans f1)
    have hu' := f3 k y' n' hs2
    obtain ⟨r, g1, g2⟩ := ((T.rigid k).glue y n y' n').1 ⟨t, hs, hs2⟩
    have h3 : label S' (opp S' t') = label S' u' := by
      rw [T.facts'.slotOne _ _ _ _ _ hu' g2]
      rcases label_cases S' (T.facts'.slotOne _ _ _ _ _ g1 hs') with h | h
      · rw [h]
      · rw [h, opp_seam, label_seam]
    have h4 : opp S' t' = u' := label_bit S' h3 (by
      obtain ⟨u₂, k1, k2, -⟩ := T.shape c₂ e1
      obtain rfl := Option.some.inj (f2.symm.trans k1)
      rw [opp_bit, k2, opp_bit, hbit])
    rw [(T.same c c₂).1 (hc.trans e1.symm), f2, h4]
end
end CriticalFK.P2051
