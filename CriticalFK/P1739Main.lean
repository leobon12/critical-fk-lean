import CriticalFK.P507Plan
import CriticalFK.P1739Chain

/-! P1739: `P507.RecurrenceGeneral`, the deterministic argument of p. 178. The greedy walk of
`P1739Chain` runs over the good grid times; contact and `TipLink` give one step of the walk. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1739
open I01 ST1 S19 P507

section one
variable {g : SegmentGeometry Sphere ℕ} {L : ℝ}

/-- Joining costs of two tips. -/
def tipD (g : SegmentGeometry Sphere ℕ) (x y : ℝ) : ℝ := g.distance (g.blue x) (g.blue y)

theorem tip_steps (h : JoinReader g L) (hL : 0 ≤ L) (n : ℕ) {x y : ℝ}
    (hx : x ∈ Icc 0 g.lifetime) (hy : y ∈ Icc 0 g.lifetime) (hxy : |x-y| ≤ n) :
    tipD g x y ≤ n * L := by
  have key : ∀ x ∈ Icc 0 g.lifetime, ∀ y ∈ Icc 0 g.lifetime, x ≤ y → y - x ≤ n * 1 →
      tipD g x y ≤ n * L :=
    steps (D := tipD g) (fun _ _ _ => h.1 _ _ _) (fun _ => h.2.2.1 _) ordConnected_Icc
      zero_le_one hL (fun x hx y hy h1 h2 => h.2.2.2.1 x hx y hy
        (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact h2)) n
  rcases le_total x y with c | c
  · exact key x hx y hy c (by rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hxy; linarith)
  · unfold tipD; rw [h.2.1]
    exact key y hy x hx c (by rw [abs_of_nonneg (by linarith)] at hxy; linarith)

theorem le_omega (h : JoinReader g L) (hL : 0 ≤ L) {T : ℕ} (hT : g.lifetime ≤ T) (n : ℕ) {x y : ℝ}
    (hx : x ∈ Icc 0 g.lifetime) (hy : y ∈ Icc 0 g.lifetime) (hxy : |x-y| ≤ timeWidth T n) :
    tipD g x y ≤ joiningModulus g T n := by
  refine le_csSup ⟨T * L, ?_⟩ ⟨x, hx, y, hy, hxy, rfl⟩
  rintro r ⟨a, ha, b, hb, -, rfl⟩
  exact tip_steps h hL T ha hb (abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩)

/-- What a good time gives. -/
theorem good_data {e : Exponents} {c : Buffers} {scale T : ℝ} {k N : ℕ} {t : ℝ}
    (h : GoodTime g e c scale T k N t) : ∃ j l r, GoodWitness g e c scale T k N t j ∧
      ComponentInterval g j t l r ∧ 0 ≤ l ∧ r ≤ g.lifetime ∧
      (gridSpacing T e.b N : ℝ) < t - l ∧ (gridSpacing T e.b N : ℝ) < r - t ∧
      t - l ≤ c.time * timeWidth T (e.a * N) ∧ r - t ≤ c.time * timeWidth T (e.a * N) ∧
      g.trajectory l ∈ (g.candidates j).realTrace ∧ g.trajectory r ∈ (g.candidates j).realTrace := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨-, -, -, -, l, r, h1, -, -, h4, h5, h6, h7, h8, h9, h10, h11⟩ := id hj
  exact ⟨j, l, r, hj, h5, h1, h4, h6, h7, h8, h9, h10, h11⟩

/-- Two interleaving separators join their right tips. -/
theorem touch_cost {e : Exponents} {c : Buffers} {scale T S : ℝ} {k N : ℕ} {t₁ t₂ l₁ r₁ l₂ r₂ : ℝ}
    {j₁ j₂ : ℕ} (hC : Contact g) (hl : TipLink g L) (h : JoinReader g L) (hL : 1 ≤ L)
    (hS : c.cost * scale * Real.exp (-e.s * (k + N)) ≤ S)
    (g₁ : GoodWitness g e c scale T k N t₁ j₁) (g₂ : GoodWitness g e c scale T k N t₂ j₂)
    (c₁ : ComponentInterval g j₁ t₁ l₁ r₁) (c₂ : ComponentInterval g j₂ t₂ l₂ r₂)
    (a₁ : g.trajectory r₁ ∈ (g.candidates j₁).realTrace)
    (a₂ : g.trajectory r₂ ∈ (g.candidates j₂).realTrace)
    (h1 : l₁ < l₂) (h2 : l₂ < r₁) (h3 : r₁ < r₂) : tipD g r₁ r₂ ≤ 2 * S + 3 * L := by
  obtain ⟨u, hu, v, hv, huv⟩ := hC e c scale T k N t₁ t₂ j₁ j₂ l₁ r₁ l₂ r₂ g₁ g₂ c₁ c₂ h1 h2 h3
  have b1 := hl j₁ r₁ g₁.1 a₁ u hu
  have b2 := hl j₂ r₂ g₂.1 a₂ v hv
  rw [h.2.1] at b2
  have b3 := g₁.2.1
  have b4 := g₂.2.1
  unfold tipD
  linarith [h.1 (g.blue r₁) u (g.blue r₂), h.1 u v (g.blue r₂)]

/-- Number of good centres in a window. -/
theorem grid_card {G : ℕ} (hG : 0 < G) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (F : Finset ℕ)
    (hF : ∀ t ∈ F, G ∣ t ∧ u - G < t ∧ (t:ℝ) ≤ v) : (F.card:ℝ) ≤ (v-u)/G + 2 := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  set p := ⌊u/G⌋₊
  set q := ⌊v/G⌋₊
  have p1 : (p:ℝ) ≤ u/G := Nat.floor_le (by positivity)
  have p2 : u/G < p+1 := Nat.lt_floor_add_one _
  have q1 : (q:ℝ) ≤ v/G := Nat.floor_le (div_nonneg (hu.trans huv) hG'.le)
  have hpq : p ≤ q := Nat.floor_le_floor (by gcongr)
  have hc : F.card ≤ q + 1 - p := by
    rw [← Nat.card_Icc]
    refine Finset.card_le_card_of_injOn (fun t => t / G) ?_ ?_
    · intro t ht
      obtain ⟨⟨m, rfl⟩, h1, h2⟩ := hF t ht
      push_cast at h1 h2
      simp only [Finset.coe_Icc, mem_Icc, Nat.mul_div_cancel_left _ hG]
      constructor
      · have : u/G < m + 1 := by rw [div_lt_iff₀ hG']; linarith
        exact Nat.lt_succ_iff.1 (by exact_mod_cast p1.trans_lt this)
      · exact Nat.le_floor (by rw [le_div_iff₀ hG']; linarith)
    · intro a ha b hb hab
      rw [← Nat.div_mul_cancel (hF a ha).1, ← Nat.div_mul_cancel (hF b hb).1]
      exact congrArg (· * G) hab
  have hc' : (F.card:ℝ) ≤ q + 1 - p := by
    have := (Nat.cast_le (α := ℝ)).2 hc
    rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at this
  rw [sub_div]; linarith

/-- Three base intervals cover a window of length at most two base intervals. -/
theorem bad_card {e : Exponents} {c : Buffers} {scale T : ℝ} {k N : ℕ} (hT : 0 < T)
    (h : BadTimeSuccess g e c scale T k N) {x y : ℝ} (hx : 0 ≤ x) (hxy : y - x ≤ 2 * timeWidth T N) :
    (((badTimes g e c scale T k N).filter fun t : ℕ => x < t ∧ (t:ℝ) ≤ y).card : ℝ) ≤
      3 * Real.exp (e.tau * (e.b - 1) * N) := by
  set M := timeWidth T N with hM
  have hM0 : 0 < M := mul_pos hT (Real.exp_pos _)
  set i := ⌊x/M⌋₊
  have i1 : (i:ℝ) * M ≤ x := (le_div_iff₀ hM0).1 (Nat.floor_le (by positivity))
  have i2 : x < (i+1:ℝ) * M := (div_lt_iff₀ hM0).1 (Nat.lt_floor_add_one _)
  let Q : ℕ → Finset ℕ := fun i => (badTimes g e c scale T k N).filter
    fun t : ℕ => i * M ≤ (t:ℝ) ∧ (t:ℝ) < i * M + M
  have hQ : ∀ i, ((Q i).card:ℝ) ≤ Real.exp (e.tau * (e.b - 1) * N) := fun i => h i
  have hsub : ((badTimes g e c scale T k N).filter fun t : ℕ => x < t ∧ (t:ℝ) ≤ y) ⊆
      Q i ∪ Q (i+1) ∪ Q (i+2) := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ht
    simp only [Q, Finset.mem_union, Finset.mem_filter, h1, true_and]
    push_cast
    by_cases c1 : (t:ℝ) < i * M + M
    · exact .inl (.inl ⟨by linarith, c1⟩)
    · by_cases c2 : (t:ℝ) < (i+1) * M + M
      · exact .inl (.inr ⟨by linarith, c2⟩)
      · exact .inr ⟨by linarith, by linarith⟩
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hc' := (Nat.cast_le (α := ℝ)).2 hc
  push_cast at hc'
  linarith [hQ i, hQ (i+1), hQ (i+2)]

/-- The walk inside the tested range. -/
theorem inner {e : Exponents} {c : Buffers} {scale : ℝ} {T k N : ℕ} {u v S ωa ωb : ℝ}
    (hC : Contact g) (hl : TipLink g L) (h : JoinReader g L) (hL : 1 ≤ L) (hT : 0 < T)
    (hbad : BadTimeSuccess g e c scale T k N) (hS0 : 0 ≤ S)
    (hS : c.cost * scale * Real.exp (-e.s * (k + N)) ≤ S)
    (hc : 1 ≤ c.strip) (hGM : (gridSpacing T e.b N : ℝ) ≤ timeWidth T N)
    (ha : ∀ x ∈ Icc 0 g.lifetime, ∀ y ∈ Icc 0 g.lifetime,
      |x-y| ≤ 2 * c.time * timeWidth T (e.a * N) → tipD g x y ≤ ωa) (ha0 : 0 ≤ ωa)
    (hb : ∀ x ∈ Icc 0 g.lifetime, ∀ y ∈ Icc 0 g.lifetime,
      |x-y| ≤ gridSpacing T e.b N → tipD g x y ≤ ωb) (hb0 : 0 ≤ ωb)
    (hu : c.strip * timeWidth T (e.a * N) + gridSpacing T e.b N ≤ u) (huv : u ≤ v)
    (hv : v < g.lifetime - c.strip * timeWidth T (e.a * N)) (hM : v - u ≤ timeWidth T N) :
    tipD g u v ≤ ((v-u)/gridSpacing T e.b N + 3) * (2 * S + 3 * L) +
      6 * Real.exp (e.tau * (e.b - 1) * N) * ωb + 2 * ωa := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hA : 0 < timeWidth T (e.a * N) := mul_pos hT' (Real.exp_pos _)
  have hsA : 0 < c.strip * timeWidth T (e.a * N) := by positivity
  have hG : 0 < gridSpacing T e.b N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  set G := gridSpacing T e.b N with hGdef
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hd : ∀ t : ℕ, ∃ j l r, GoodTime g e c scale T k N t → GoodWitness g e c scale T k N t j ∧
      ComponentInterval g j t l r ∧ 0 ≤ l ∧ r ≤ g.lifetime ∧
      (G : ℝ) < t - l ∧ (G : ℝ) < r - t ∧
      t - l ≤ c.time * timeWidth T (e.a * N) ∧ r - t ≤ c.time * timeWidth T (e.a * N) ∧
      g.trajectory l ∈ (g.candidates j).realTrace ∧
      g.trajectory r ∈ (g.candidates j).realTrace := by
    intro t
    by_cases ht : GoodTime g e c scale T k N t
    · obtain ⟨j, l, r, H⟩ := good_data ht
      exact ⟨j, l, r, fun _ => H⟩
    · exact ⟨0, 0, 0, fun h => absurd h ht⟩
  choose j l r H using hd
  let F := (Finset.range (⌊g.lifetime⌋₊ + 1)).filter fun t : ℕ =>
    (G ∣ t ∧ u - G < t ∧ (t:ℝ) ≤ v) ∧ GoodTime g e c scale T k N t
  let B := (badTimes g e c scale T k N).filter fun t : ℕ => u - G < t ∧ (t:ℝ) ≤ v
  have hF : ∀ t ∈ F, (G ∣ t ∧ u - G < t ∧ (t:ℝ) ≤ v) ∧ GoodTime g e c scale T k N t :=
    fun t ht => (Finset.mem_filter.1 ht).2
  have uP : u ∈ Icc 0 g.lifetime := ⟨by linarith, by linarith⟩
  have vP : v ∈ Icc 0 g.lifetime := ⟨by linarith, by linarith⟩
  have rP : ∀ i ∈ F, r i ∈ Icc 0 g.lifetime := fun i hi => by
    obtain ⟨-, -, -, h2, -, h4, -⟩ := H i (hF i hi).2
    exact ⟨by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)], h2⟩
  have ch : Chain (tipD g) F B l r G (Icc 0 g.lifetime) u v (2 * S + 3 * L) ωa ωb :=
    { tri := fun _ _ _ => h.1 _ _ _
      self := fun _ => h.2.2.1 _
      conv := ordConnected_Icc
      G_pos := hG
      u0 := uP.1
      uP := uP
      vP := vP
      κ0 := by linarith
      a0 := ha0
      b0 := hb0
      short := fun x hx y hy h1 h2 => hb x hx y hy
        (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact h2)
      rP := rP
      left := fun i hi => by linarith [(H i (hF i hi).2).2.2.2.2.1]
      right := fun i hi => by linarith [(H i (hF i hi).2).2.2.2.2.2.1]
      low := fun i hi => (hF i hi).1.2.1
      high := fun i hi => (hF i hi).1.2.2
      grid := by
        intro t h1 h2 h3
        have hr : t ∈ Finset.range (⌊g.lifetime⌋₊ + 1) :=
          Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (h3.trans vP.2)))
        by_cases hg : GoodTime g e c scale T k N t
        · exact .inl (Finset.mem_filter.2 ⟨hr, ⟨h1, h2, h3⟩, hg⟩)
        · exact .inr (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hr,
            ⟨Nat.mod_eq_zero_of_dvd h1, by linarith, by linarith⟩, hg⟩, h2, h3⟩)
      same := by
        intro i hi
        obtain ⟨h1, -, -, -, -, -, -, -, h9, h10⟩ := H i (hF i hi).2
        have := h.2.2.2.2 (j i) _ _ h1.1 h9 h10
        have := h1.2.1
        unfold tipD; linarith
      touch := by
        intro i hi m hm h1 h2 h3
        obtain ⟨a1, a2, -, -, -, -, -, -, -, a10⟩ := H i (hF i hi).2
        obtain ⟨b1, b2, -, -, -, -, -, -, -, b10⟩ := H m (hF m hm).2
        exact touch_cost hC hl h hL hS a1 b1 a2 b2 a10 b10 h1 h2 h3
      start := by
        intro i hi h1 h2
        obtain ⟨-, -, -, -, -, -, a7, a8, -⟩ := H i (hF i hi).2
        exact ha _ uP _ (rP i hi) (abs_le.2 ⟨by linarith, by linarith⟩)
      stop := by
        intro i hi h1
        obtain ⟨-, -, -, -, -, a6, a7, a8, -⟩ := H i (hF i hi).2
        have := (hF i hi).1.2.2
        exact ha _ (rP i hi) _ vP (abs_le.2 ⟨by linarith, by linarith⟩) }
  have key := ch.bound huv
  have cF := grid_card hG uP.1 huv F fun t ht => (hF t ht).1
  have cB : (B.card:ℝ) ≤ 3 * Real.exp (e.tau * (e.b - 1) * N) :=
    bad_card hT' hbad (by linarith) (by linarith)
  have k1 := mul_le_mul_of_nonneg_right cF (by linarith : 0 ≤ 2 * S + 3 * L)
  have k2 := mul_le_mul_of_nonneg_right cB hb0
  linarith

/-- Pushing two tips into the tested range. -/
theorem clamp {α Λ x y : ℝ} (hα0 : 0 ≤ α) (hα : 2 * α ≤ Λ) (hx : x ∈ Icc 0 Λ) (hy : y ∈ Icc 0 Λ)
    (hxy : x ≤ y) : ∃ u v, α ≤ u ∧ u ≤ v ∧ v ≤ Λ - α ∧ |x-u| ≤ α ∧ |v-y| ≤ α ∧ v - u ≤ y - x := by
  obtain ⟨x0, x1⟩ := hx
  obtain ⟨y0, y1⟩ := hy
  have pick : ∀ z, 0 ≤ z → z ≤ Λ → ∃ w, (w = α ∧ z ≤ α) ∨ (w = z ∧ α ≤ z ∧ z ≤ Λ - α) ∨
      (w = Λ - α ∧ Λ - α ≤ z) := by
    intro z _ _
    rcases le_total z α with h | h
    · exact ⟨_, .inl ⟨rfl, h⟩⟩
    · rcases le_total z (Λ - α) with h' | h'
      · exact ⟨_, .inr (.inl ⟨rfl, h, h'⟩)⟩
      · exact ⟨_, .inr (.inr ⟨rfl, h'⟩)⟩
  obtain ⟨u, hu⟩ := pick x x0 x1
  obtain ⟨v, hv⟩ := pick y y0 y1
  refine ⟨u, v, ?_⟩
  simp only [abs_le]
  rcases hu with ⟨rfl, a⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a⟩ <;> rcases hv with ⟨rfl, c⟩ | ⟨rfl, c, d⟩ | ⟨rfl, c⟩ <;>
    refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith

theorem width_a {T a σ : ℝ} {J N : ℕ} (hT : 0 < T) (ha : 1 < a) (hN : J ≤ N) (hσ : σ ≤ J) :
    σ * timeWidth T (a * N) ≤ timeWidth T ((⌊a*N⌋₊ - J : ℕ):ℝ) := by
  have hJN : (J:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hle : J ≤ ⌊a*N⌋₊ := Nat.le_floor (by nlinarith)
  have h1 : σ ≤ Real.exp J := by linarith [Real.add_one_le_exp (J:ℝ)]
  have h2 : (⌊a*N⌋₊:ℝ) ≤ a * N := Nat.floor_le (mul_nonneg (by linarith) hN0)
  calc _ ≤ Real.exp J * timeWidth T (a * N) :=
        mul_le_mul_of_nonneg_right h1 (mul_pos hT (Real.exp_pos _)).le
    _ = T * Real.exp (J - a * N) := by
      unfold timeWidth; rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ _ := by
      unfold timeWidth; rw [Nat.cast_sub hle]; gcongr; linarith

theorem width_b {T b : ℝ} {J N : ℕ} (hT : 0 < T) (hb : 0 ≤ b) :
    timeWidth T (b * N) ≤ timeWidth T ((⌊b*N⌋₊ - J : ℕ):ℝ) := by
  have h2 : (⌊b*N⌋₊:ℝ) ≤ b * N := Nat.floor_le (mul_nonneg hb (Nat.cast_nonneg N))
  have h3 : ((⌊b*N⌋₊ - J : ℕ):ℝ) ≤ ⌊b*N⌋₊ := by exact_mod_cast Nat.sub_le _ _
  unfold timeWidth; gcongr; linarith

/-- The three kinds of cost, for a walk which stays short. -/
theorem total_small {d K E X S L ωa ωb : ℝ} (hK : 1 ≤ K) (hE : 0 ≤ E) (hX : 0 ≤ X) (hS : 0 ≤ S)
    (hL : 0 ≤ L) (ha : 0 ≤ ωa) (hb : 0 ≤ ωb) (h : d ≤ ωa + 2 * X * L) :
    d ≤ 15 * K * ωa + 15 * K * E * ωb + 15 * K * X * (S + L) := by
  have h1 : 1 * ωa ≤ K * ωa := by gcongr
  have h2 : 1 * (X * L) ≤ K * (X * L) := by gcongr
  have h3 : 0 ≤ K * E * ωb := by positivity
  have h4 : 0 ≤ K * X * S := by positivity
  have h5 : 0 ≤ X * L := by positivity
  linarith

theorem total_big {d n K E X S L ωa ωb : ℝ} (hK : 1 ≤ K) (hE : 0 ≤ E) (hX : 0 ≤ X) (hS : 0 ≤ S)
    (hL : 0 ≤ L) (ha : 0 ≤ ωa) (hb : 0 ≤ ωb) (hn : n ≤ 5 * X)
    (h : d ≤ ωa + (n * (2 * (K * S) + 3 * L) + 6 * E * ωb + 2 * ωa) + ωa) :
    d ≤ 15 * K * ωa + 15 * K * E * ωb + 15 * K * X * (S + L) := by
  have h1 : 1 * ωa ≤ K * ωa := by gcongr
  have h2 : 1 * (E * ωb) ≤ K * (E * ωb) := by gcongr
  have h3 : n * (2 * (K * S) + 3 * L) ≤ 5 * X * (2 * (K * S) + 3 * L) := by gcongr
  have h4 : 1 * (X * L) ≤ K * (X * L) := by gcongr
  have h5 : 0 ≤ K * X * S := by positivity
  have h6 : 0 ≤ E * ωb := by positivity
  linarith

end one

/-- **The deterministic argument of p. 178.** -/
theorem RecurrenceGeneral_of : P507.RecurrenceGeneral := by
  intro ξ e c he hc
  obtain ⟨-, -, -, -, -, -, -, ha1, hab, -⟩ := he
  obtain ⟨c1, c2, c3⟩ := hc
  set J := ⌈2 * c.strip + 2 * c.time + 2⌉₊ with hJ
  have hJ' : 2 * c.strip + 2 * c.time + 2 ≤ J := Nat.le_ceil _
  refine ⟨15 * c.cost, by linarith, J, J, fun g T scale L k N hT hlife hs hL hN hC hl h hbad => ?_⟩
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hL0 : 0 ≤ L := by linarith
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hω : ∀ n, 0 ≤ joiningModulus g T n := modulus_nonneg h _
  set ωa := joiningModulus g T (⌊e.a*N⌋₊ - J) with hωa
  set ωb := joiningModulus g T (⌊e.b*N⌋₊ - J) with hωb
  set X := Real.exp ((e.b - 1) * N) with hX
  set E := Real.exp (e.tau * (e.b - 1) * N) with hE
  set S := scale * Real.exp (-e.s * (k + N)) with hS
  have hX1 : 1 ≤ X := Real.one_le_exp (mul_nonneg (by linarith) hN0)
  have hE0 : 0 < E := Real.exp_pos _
  have hS0 : 0 < S := mul_pos hs (Real.exp_pos _)
  have hA : 0 < timeWidth T (e.a * N) := mul_pos hT' (Real.exp_pos _)
  -- widths
  have wa : (2 * c.strip + 2 * c.time + 2) * timeWidth T (e.a * N) ≤
      timeWidth T ((⌊e.a*N⌋₊ - J : ℕ):ℝ) := width_a hT' ha1 hN hJ'
  have wb : timeWidth T (e.b * N) ≤ timeWidth T ((⌊e.b*N⌋₊ - J : ℕ):ℝ) :=
    width_b hT' (by linarith)
  have hMW : timeWidth T N = timeWidth T (e.b * N) * X := by
    unfold timeWidth; rw [hX, mul_assoc, ← Real.exp_add]; congr 2; ring
  have oa : ∀ x ∈ Icc 0 g.lifetime, ∀ y ∈ Icc 0 g.lifetime,
      |x-y| ≤ (2 * c.strip + 2 * c.time + 2) * timeWidth T (e.a * N) → tipD g x y ≤ ωa :=
    fun x hx y hy hxy => le_omega h hL0 hlife _ hx hy (hxy.trans wa)
  -- the claim for two tips
  have main : ∀ x ∈ Icc 0 g.lifetime, ∀ y ∈ Icc 0 g.lifetime, x ≤ y → y - x ≤ timeWidth T N →
      tipD g x y ≤ 15 * c.cost * ωa + 15 * c.cost * E * ωb + 15 * c.cost * X * (S + L) := by
    intro x hx y hy hxy hM
    by_cases hW : timeWidth T (e.b * N) < 1
    · have hn := tip_steps h hL0 ⌈y - x⌉₊ hx hy
        (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact Nat.le_ceil _)
      have h1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ y - x)
      have h2 : timeWidth T N ≤ X := by rw [hMW]; exact mul_le_of_le_one_left (by linarith) hW.le
      have h3 : (⌈y - x⌉₊:ℝ) * L ≤ (2 * X) * L := by gcongr; linarith
      exact total_small c1 hE0.le (by linarith) hS0.le hL0 (hω _) (hω _)
        (by linarith [hω (⌊e.a*N⌋₊ - J)])
    · have hW := not_lt.1 hW
      have hGe : gridSpacing T e.b N = ⌊timeWidth T (e.b * N)⌋₊ :=
        max_eq_right (Nat.le_floor (by exact_mod_cast hW))
      have g1 : (gridSpacing T e.b N:ℝ) ≤ timeWidth T (e.b * N) := by
        rw [hGe]; exact Nat.floor_le (by linarith)
      have g0 : (1:ℝ) ≤ gridSpacing T e.b N := by exact_mod_cast le_max_left _ _
      have g2 : timeWidth T (e.b * N) < 2 * gridSpacing T e.b N := by
        have := Nat.lt_floor_add_one (timeWidth T (e.b * N))
        rw [← hGe] at this; linarith
      have g3 : timeWidth T (e.b * N) ≤ timeWidth T (e.a * N) := by unfold timeWidth; gcongr
      set A := timeWidth T (e.a * N) with hAdef
      set G : ℝ := ((gridSpacing T e.b N : ℕ) : ℝ) with hGdef
      set α := c.strip * A + G with hα
      have hsA : 0 < c.strip * A := by positivity
      have htA : 0 < c.time * A := by positivity
      have hαA : α ≤ c.strip * A + A := by linarith
      by_cases hsmall : g.lifetime < 2 * α
      · have := oa x hx y hy (abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith⟩)
        have h5 : 0 ≤ X * L := by positivity
        exact total_small c1 hE0.le (by linarith) hS0.le hL0 (hω _) (hω _) (by linarith)
      · have hsmall := not_lt.1 hsmall
        have hα0 : 0 ≤ α := by linarith
        obtain ⟨u, v, u1, huv, v2, u3, v3, hvu⟩ := clamp hα0 hsmall hx hy hxy
        have uP : u ∈ Icc 0 g.lifetime := ⟨by linarith, by linarith⟩
        have vP : v ∈ Icc 0 g.lifetime := ⟨by linarith, by linarith⟩
        have key := inner (S := c.cost * S) (ωa := ωa) (ωb := ωb) hC hl h hL hT hbad (by positivity)
          (by rw [hS, mul_assoc]) c3
          (g1.trans (by rw [hMW]; exact le_mul_of_one_le_right (by linarith) hX1))
          (fun p hp q hq hpq => oa p hp q hq (hpq.trans (by linarith))) (hω _)
          (fun p hp q hq hpq => le_omega h hL0 hlife _ hp hq (hpq.trans (g1.trans wb))) (hω _)
          u1 huv (by linarith) (hvu.trans hM)
        have hαo : α ≤ (2 * c.strip + 2 * c.time + 2) * A := by linarith
        have k1 := oa x hx u uP (u3.trans hαo)
        have k2 := oa v vP y hy (v3.trans hαo)
        have k3 : (v-u)/G + 3 ≤ 5 * X := by
          have : (v-u)/G ≤ 2 * X := by
            rw [div_le_iff₀ (by linarith)]
            have := mul_le_mul_of_nonneg_right g2.le (by linarith : 0 ≤ X)
            linarith
          linarith
        have t1 : tipD g x y ≤ tipD g x u + tipD g u y := h.1 _ _ _
        have t2 : tipD g u y ≤ tipD g u v + tipD g v y := h.1 _ _ _
        exact total_big c1 hE0.le (by linarith) hS0.le hL0 (hω _) (hω _) k3 (by linarith)
  unfold Recurrence
  refine Real.sSup_le ?_ (by
    have := hω (⌊e.a*N⌋₊ - J); have := hω (⌊e.b*N⌋₊ - J); positivity)
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  rcases le_total x y with d | d
  · exact main x hx y hy d (by rwa [abs_sub_comm, abs_of_nonneg (by linarith)] at hxy)
  · rw [h.2.1]
    exact main y hy x hx d (by rwa [abs_of_nonneg (by linarith)] at hxy)

end CriticalFK.P1739
#print axioms CriticalFK.P1739.RecurrenceGeneral_of
