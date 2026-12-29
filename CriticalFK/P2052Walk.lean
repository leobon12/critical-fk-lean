import CriticalFK.P2052Defs

/-! P2052: the descent. `turn`: from a slot which is not filled alike one walks along the slots of the piece to one which is, and finds two neighbours, one of each kind; all slots on the way have places
which are drawn near by. `descend`: with `StepBack` one comes to an older piece, and so on; there are finitely many pieces. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2052
open I01 P1856 P2051

/-- Places on a rim near Z₁ which are not good. -/
def Bad (S S' : Scene) (Z₁ : Set ℂ) (r₁ : ℝ) : Set Spot :=
  {a | (∃ x ∈ S.spot a, ∃ z ∈ pt '' Z₁, dist x z ≤ r₁) ∧ (∃ y p, Rim S a y p) ∧ ¬ P2051.Good S S' a}

theorem crossing {Q : ℕ → Prop} {l : ℕ} (h0 : ¬ Q 0) (hl : Q l) : ∃ i < l, ¬ Q i ∧ Q (i+1) := by
  induction l with
  | zero => exact absurd hl h0
  | succ l ih =>
    by_cases h : Q l
    · obtain ⟨i, h1, h2⟩ := ih h; exact ⟨i, by omega, h2⟩
    · exact ⟨l, by omega, h, hl⟩

/-- L+1 consecutive slots around n. -/
theorem window_at (n L : ℕ) : ∃ lo, lo ≤ n ∧ n ≤ lo + L ∧ (lo + L ≤ n ∨ lo + L ≤ L) := by
  by_cases h : L ≤ n
  · exact ⟨n - L, by omega, by omega, .inl (by omega)⟩
  · exact ⟨0, by omega, by omega, .inr (by omega)⟩

section
variable {S S' : Scene} {η : ℝ} {Z Z₁ : Set ℂ} {N : ℕ}

theorem rim_of_stands (T : Twins S S' η Z N) {R : Scene} (hR : R = S ∨ R = S') {k y n : ℕ} {a : Spot} (h : Stands R k y n a) :
    Fill R k y n a ∧ ∃ y p, Rim S a y p := by
  obtain ⟨t, y', p, h1, h2, h3⟩ := h
  refine ⟨⟨t, h1, h2⟩, y', p, ?_⟩
  rcases hR with rfl | rfl
  · exact h3.toRim
  · exact (T.drawn.rim _ _ _).1 h3.toRim

theorem live_right (T : Twins S S' η Z N) (hl : AllLive S) {k y n v : ℕ} (h : Slot S' k y n v) : Live S k ∧ Live S' k := by
  obtain ⟨w, hw⟩ := ((T.rigid k).slots y n).2 ⟨_, h⟩
  obtain ⟨c, u, h1, h2⟩ := hl _ _ _ _ hw
  obtain ⟨u', h3, -⟩ := T.shape c h2
  exact ⟨⟨c, u, h1, h2⟩, c, u', h1, h3⟩

/-- **A turning point** near a slot which is not filled alike. R is one of the two scenes. -/
theorem turn (T : Twins S S' η Z N) (O : Once S) (O' : Once S') (hl : AllLive S) {R : Scene} (hRS : R = S ∨ R = S') (F : Facts R N) (G : Cover R N) (D : Drawn S R η Z)
    {κ ρ r r₁ : ℝ} {L : ℕ} (hη : 0 ≤ η) (hκ : 0 ≤ κ) (hM : PortMesh Z κ ρ S) (hL : (L : ℝ) ≤ ρ * S.real.scale)
    (hlong : ∀ k y n v, Slot S k y n v → ∀ m ≤ L, ∃ v', Slot S k y m v') (hbad : (Bad S S' Z₁ r₁).encard < L + 1)
    {k y n : ℕ} {a : Spot} {o : ST1.Sphere} (ho : ∀ x, dist x o ≤ r + 20 * η → x ∈ pt '' Z) (ho₁ : ∃ z ∈ pt '' Z₁, dist o z + r ≤ r₁)
    (hr : N * (κ + 10 * η) + η ≤ r) (hS : Stands R k y n a) (hoa : o ∈ S.spot a) (hn : ¬ Same S S' k y n) :
    ∃ (m m' : ℕ) (b : Spot), (m' = m + 1 ∨ m = m' + 1) ∧ Fill S k y m b ∧ Within S o b r ∧ Same S S' k y m ∧ (∃ v, Slot S k y m' v) ∧ ¬ Same S S' k y m' := by
  have hk : ∃ c u, c.1 = k ∧ R.flag c = some u := by
    obtain ⟨_, _, _, _, h, _⟩ := hS
    rcases hRS with rfl | rfl
    · exact hl _ _ _ _ h
    · exact (live_right T hl h).2
  have slots : ∀ i, (∃ v, Slot R k y i v) ↔ ∃ v, Slot S k y i v := fun i => by
    rcases hRS with rfl | rfl
    · exact Iff.rfl
    · exact ((T.rigid k).slots y i).symm
  have hn0 : ∃ v, Slot S k y n v := (slots n).1 (by obtain ⟨t, _, _, _, h, _⟩ := hS; exact ⟨_, h⟩)
  obtain ⟨lo, l1, l2, l3⟩ := window_at n L
  have occ : ∀ i ≤ lo + L, ∃ v, Slot S k y i v := fun i hi => by
    obtain ⟨v, hv⟩ := hn0
    rcases l3 with h | h
    · exact T.facts.slotDown _ _ _ _ _ hv (hi.trans h)
    · exact hlong _ _ _ _ hv i (hi.trans h)
  -- a place at every slot of the window
  have reach : ∀ m, lo ≤ m → m ≤ lo + L → ∃ (g : ℕ → ℕ) (l : ℕ), g 0 = n ∧ g l = m ∧ (∀ i < l, g (i+1) = g i + 1 ∨ g i = g (i+1) + 1) ∧
      (∀ i ≤ l, g i ≤ lo + L) ∧ ∀ i ≤ l, ∃ b, Stands R k y (g i) b ∧ Within S o b r := by
    intro m h1 h2
    obtain ⟨g, l, g0, g1, g2, g3, g4⟩ := path n m
    have hle : ∀ i ≤ l, g i ≤ lo + L := fun i hi => (g3 i hi).trans (max_le l2 h2)
    refine ⟨g, l, g0, g1, g2, hle, fun i hi => ?_⟩
    have hdist : |(n : ℝ) - m| ≤ ρ * S.real.scale := by
      refine le_trans ?_ hL
      have a1 : (n : ℝ) ≤ lo + L := by exact_mod_cast l2
      have a2 : (m : ℝ) ≤ lo + L := by exact_mod_cast h2
      have a3 : (lo : ℝ) ≤ n := by exact_mod_cast l1
      have a4 : (lo : ℝ) ≤ m := by exact_mod_cast h1
      rw [abs_le]; constructor <;> linarith
    obtain ⟨b, b1, b2⟩ := chain (R := r) hη hκ F G D hM ho (k := k) (y := y) hk g i (fun j hj => g2 j (by omega))
      (fun j hj => (slots _).2 (occ _ (hle j (by omega)))) (fun j hj j' hj' => (g4 j (by omega) j' (by omega)).trans hdist)
      (a₀ := a) (by rwa [g0]) (D₀ := η) (fun x hx => by
        obtain ⟨-, y', p, t, ht, -⟩ := rim_of_stands T hRS hS
        rw [spot_eq ht] at hx hoa
        exact T.fine t x hx o hoa) (by linarith)
    exact ⟨b, b1, fun x hx => (b2 x hx).trans (by linarith)⟩
  -- one of them is filled alike
  obtain ⟨m, h1, h2, hm⟩ : ∃ m, lo ≤ m ∧ m ≤ lo + L ∧ Same S S' k y m := by
    by_contra hno
    push Not at hno
    have hb : ∀ m, lo ≤ m → m ≤ lo + L → ∃ b, Fill R k y m b ∧ b ∈ Bad S S' Z₁ r₁ := fun m h1 h2 => by
      obtain ⟨g, l, -, g1, -, -, g4⟩ := reach m h1 h2
      obtain ⟨b, b1, b2⟩ := g4 l le_rfl
      rw [g1] at b1
      obtain ⟨b3, b4⟩ := rim_of_stands T hRS b1
      refine ⟨b, b3, ?_, b4, fun hG => hno m h1 h2 (same_good T O O' hG ?_)⟩
      · obtain ⟨_, _, t, ht, -⟩ := b4
        obtain ⟨x, hx⟩ := tile_nonempty S t
        rw [← spot_eq ht] at hx
        obtain ⟨z, hz, hd⟩ := ho₁
        exact ⟨x, hx, z, hz, by linarith [dist_triangle x o z, b2 x hx]⟩
      · rcases hRS with rfl | rfl
        · exact .inl b3
        · exact .inr b3
    choose! f hf1 hf2 using hb
    have hR1 : Once R := by rcases hRS with rfl | rfl <;> assumption
    have h3 : (Set.Icc lo (lo + L)).encard ≤ (Bad S S' Z₁ r₁).encard := by
      refine encard_le_encard_of_injOn (f := f) (fun m hm => hf2 m hm.1 hm.2) fun m hm m' hm' he => ?_
      obtain ⟨t, e1, e2⟩ := hf1 m hm.1 hm.2
      obtain ⟨t', e1', e2'⟩ := hf1 m' hm'.1 hm'.2
      rw [he] at e1
      obtain rfl := Option.some.inj (e1.symm.trans e1')
      exact (hR1.one _ _ _ _ _ _ _ e2 e2').2.1
    have h4 : (Set.Icc lo (lo + L)).encard = L + 1 := by
      rw [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc]
      have : lo + L + 1 - lo = L + 1 := by omega
      rw [this]; rfl
    exact absurd (h4 ▸ h3) (not_le.2 hbad)
  obtain ⟨g, l, g0, g1, g2, g3, g4⟩ := reach m h1 h2
  obtain ⟨i, hi, c1, c2⟩ := crossing (Q := fun i => Same S S' k y (g i)) (by rwa [g0]) (by rwa [g1])
  obtain ⟨b, b1, b2⟩ := g4 (i+1) (by omega)
  have b3 := (rim_of_stands T hRS b1).1
  refine ⟨g (i+1), g i, b, (g2 i hi).symm.imp id id, ?_, b2, c2, occ _ (g3 i hi.le), c1⟩
  rcases hRS with rfl | rfl
  · exact b3
  · exact fill_left T c2 b3

/-- A slot with a place near Z has an open place there. -/
theorem stands_of (T : Twins S S' η Z N) (hl : AllLive S) {k y n : ℕ} {a : Spot} {x : ST1.Sphere} (hx : x ∈ S.spot a) (hZ : ∀ x', dist x' x ≤ 2 * η → x' ∈ pt '' Z)
    (hη : 0 ≤ η) (hf : Fill S k y n a ∨ Fill S' k y n a) : ∃ R, (R = S ∨ R = S') ∧ Facts R N ∧ Cover R N ∧ Drawn S R η Z ∧ ∃ a₁, Stands R k y n a₁ ∧ S.spot a₁ = S.spot a := by
  have hxZ := hZ x (by rw [dist_self]; linarith)
  rcases hf with ⟨t, ht, hs⟩ | ⟨u, hu, hs⟩
  · rw [spot_eq ht] at hx
    obtain ⟨a₁, y', p, h1, h2⟩ : ∃ a y' p, S.flag a = some t ∧ Open S a y' p := by
      first
      | exact T.cover.openSlot Z T.covers k y n t hs ⟨x, hx, hxZ⟩
      | exact T.cover.openSlot Z T.covers k y n t hs (hl _ _ _ _ hs) ⟨x, hx, hxZ⟩
    exact ⟨S, .inl rfl, T.facts, T.cover, Drawn.refl hη T.fine T.covers, a₁, ⟨t, y', p, h1, hs, h2⟩, by rw [spot_eq h1, spot_eq ht]⟩
  · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ((T.isSome a).trans (by rw [hu]; rfl))
    rw [spot_eq ht] at hx
    obtain ⟨x', hx'⟩ := tile_nonempty S' u
    have hd := T.drawn.close a t u ht hu (.inl ⟨x, hx, hxZ⟩) x hx x' hx'
    have hn : (S'.tile u ∩ pt '' Z).Nonempty := ⟨x', hx', hZ x' (by rwa [dist_comm])⟩
    obtain ⟨a₁, y', p, h1, h2⟩ : ∃ a y' p, S'.flag a = some u ∧ Open S' a y' p := by
      first
      | exact T.cover'.openSlot Z T.drawn.covers k y n u hs hn
      | exact T.cover'.openSlot Z T.drawn.covers k y n u hs (live_right T hl hs).2 hn
    refine ⟨S', .inr rfl, T.facts', T.cover', T.drawn, a₁, ⟨u, y', p, h1, hs, h2⟩, ?_⟩
    rw [spot_eq ((T.same a₁ a).2 (h1.trans hu.symm) |>.trans ht), spot_eq ht]

/-- **One step of the descent.** -/
theorem back (T : Twins S S' η Z N) (O : Once S) (O' : Once S') (hB : StepBack S S' η Z) (hl : AllLive S) {κ ρ r r₀ r₁ : ℝ} {L : ℕ} (hη : 0 ≤ η) (hκ : 0 ≤ κ)
    (hM : PortMesh Z κ ρ S) (hL : (L : ℝ) ≤ ρ * S.real.scale) (hlong : ∀ k y n v, Slot S k y n v → ∀ m ≤ L, ∃ v', Slot S k y m v')
    (hbad : (Bad S S' Z₁ r₁).encard < L + 1) (hZ : ∀ x, ∀ z ∈ pt '' Z₁, dist x z ≤ r₀ → x ∈ pt '' Z) (hr : N * (κ + 10 * η) + 40 * η ≤ r) (hr₁ : r₁ + r ≤ r₀)
    {M : ℝ} (hM0 : 0 ≤ M) {k y n : ℕ} {a : Spot} (hf : Fill S k y n a ∨ Fill S' k y n a)
    (hx : ∃ x ∈ S.spot a, ∃ z ∈ pt '' Z₁, dist x z + (M + 1) * (2 * r) ≤ r₁) (hn : ¬ Same S S' k y n) :
    ∃ (D y' e : ℕ) (a' : Spot), Elder S D k ∧ (Fill S D y' e a' ∨ Fill S' D y' e a') ∧
      (∃ x ∈ S.spot a', ∃ z ∈ pt '' Z₁, dist x z + M * (2 * r) ≤ r₁) ∧ ¬ Same S S' D y' e := by
  obtain ⟨x, hxa, z, hz, hd⟩ := hx
  have hN : (0:ℝ) ≤ N * (κ + 10 * η) := by positivity
  have h40 : 40 * η ≤ r := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hMr : 0 ≤ M * (2 * r) := by positivity
  have hd' : dist x z + 2 * r ≤ r₁ := by linarith
  have ball : ∀ x' s, dist x' x ≤ s → s ≤ 3 * r → x' ∈ pt '' Z := fun x' s h1 h2 => hZ x' z hz (by linarith [dist_triangle x' x z])
  obtain ⟨R, hRS, F, G, D, a₁, hS, hsp⟩ := stands_of T hl hxa (fun x' h => ball x' _ h (by linarith)) hη hf
  obtain ⟨m, m', b, h1, h2, h3, h4, h5, h6⟩ := turn T O O' hl hRS F G D hη hκ hM hL hlong hbad (r := r) (fun x' h => ball x' _ h (by linarith)) ⟨z, hz, by linarith⟩
    (by linarith) hS (by rwa [hsp]) hn
  obtain ⟨t, ht, -⟩ := id h2
  obtain ⟨o, ho⟩ := tile_nonempty S t
  rw [← spot_eq ht] at ho
  obtain ⟨E, y', e, a', c1, c2, c3, c4⟩ := hB k y m m' b o h1 h2 ho (fun x' h => ball x' (40 * η + r) (by linarith [dist_triangle x' o x, h3 o ho]) (by linarith)) h4 h5 h6
  refine ⟨E, y', e, a', c1, c2, ?_, c4⟩
  have hs : ∃ u, S.flag a' = some u := by
    rcases c2 with ⟨u, hu, -⟩ | ⟨u, hu, -⟩
    · exact ⟨u, hu⟩
    · exact Option.isSome_iff_exists.1 ((T.isSome a').trans (by rw [hu]; rfl))
  obtain ⟨u, hu⟩ := hs
  obtain ⟨w, hw⟩ := tile_nonempty S u
  rw [← spot_eq hu] at hw
  exact ⟨w, hw, z, hz, by linarith [dist_triangle w o z, dist_triangle o x z, c3 w hw, h3 o ho]⟩

/-- **The descent.** -/
theorem descend (T : Twins S S' η Z N) (O : Once S) (O' : Once S') (hB : StepBack S S' η Z) (hl : AllLive S) {κ ρ r r₀ r₁ : ℝ} {L : ℕ} (hη : 0 ≤ η) (hκ : 0 ≤ κ)
    (hM : PortMesh Z κ ρ S) (hL : (L : ℝ) ≤ ρ * S.real.scale) (hlong : ∀ k y n v, Slot S k y n v → ∀ m ≤ L, ∃ v', Slot S k y m v')
    (hbad : (Bad S S' Z₁ r₁).encard < L + 1) (hZ : ∀ x, ∀ z ∈ pt '' Z₁, dist x z ≤ r₀ → x ∈ pt '' Z) (hr : N * (κ + 10 * η) + 40 * η ≤ r) (hr₁ : r₁ + r ≤ r₀) :
    ∀ (M k y n : ℕ) (a : Spot), age S k ≤ M → (Fill S k y n a ∨ Fill S' k y n a) →
      (∃ x ∈ S.spot a, ∃ z ∈ pt '' Z₁, dist x z + (M + 1) * (2 * r) ≤ r₁) → Same S S' k y n := by
  intro M
  have key (M : ℕ) {k y n : ℕ} {a : Spot} := back (k := k) (y := y) (n := n) (a := a) T O O' hB hl hη hκ hM hL hlong hbad hZ hr hr₁ (M := M) (Nat.cast_nonneg M)
  induction M with
  | zero =>
    intro k y n a hk hf hx
    by_contra hn
    obtain ⟨D, y', e, a', h1, -⟩ := key 0 hf (by simpa using hx) hn
    exact absurd (age_lt h1) (by omega)
  | succ M ih =>
    intro k y n a hk hf hx
    by_contra hn
    obtain ⟨D, y', e, a', h1, h2, h3, h4⟩ := key (M+1) hf hx hn
    exact h4 (ih D y' e a' (by have := age_lt h1; omega) h2 (by push_cast at h3; exact h3))
end
end CriticalFK.P2052
