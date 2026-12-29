import CriticalFK.P2146Tile
import CriticalFK.P2146Small
import CriticalFK.P2146Grid

/-! P2146, part 5 (one good sample): the marks. `clocks`: marks on the clocks of finitely many callers, such that every passage and every remaining cell of the tiling is small. `rings`: marks on the rings are added; they avoid a given closed set on each ring. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2146
open P1548
open P598 (BornAt nodeAt kid below' core rest)
open P1996 (span)
open P2067 (Alive ringPath)
open P2148 (Fine tt kid_two prefix_kid kid_long)
open P2149 (Next Grown tm tm_at kid_ne Sign)

/-- The two facts of `P2146Small` which use the finite maps. -/
structure Thin (v : I01.SurfaceInput) : Prop where
  cores : ∀ ε : ℝ, 0 < ε → ∃ T : Set S12.Address, T.Finite ∧ ∀ a ∉ T, Tiny ε (core .marks v a)
  rests : ∀ (a : S12.Address) (ε : ℝ), 0 < ε → ∃ σ : ℝ≥0, Alive v a σ ∧ ∀ s, σ ≤ s → Tiny ε (rest .marks v a s)

/-- Different places have different numbers. -/
def code (x : ℕ × S12.Address) (n : ℕ) : ℕ := Nat.pair (Encodable.encode x) n

theorem code_inj {x x' : ℕ × S12.Address} {n n' : ℕ} (h : code x n = code x' n') : x = x' ∧ n = n' := by
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
  exact ⟨Encodable.encode_injective h1, h2⟩

variable {r : Full} {V : S12.Address → K13.Visit} {A : Set S12.Address} {M : Marks} {a b : S12.Address} {i : ℕ}

theorem rest_core (v : I01.SurfaceInput) (a : S12.Address) (s : ℝ≥0) : rest .marks v a s ⊆ core .marks v a :=
  closure_minimal (iUnion₂_subset fun i _ => P1855.core_kid v a i) (P1587.core_closed _ _ _)

theorem span_core (v : I01.SurfaceInput) (a : S12.Address) (s t : ℝ≥0) : span v a s t ⊆ core .marks v a :=
  closure_minimal (iUnion₂_subset fun i _ => P1855.core_kid v a i) (P1587.core_closed _ _ _)

/-- **Clocks.** -/
theorem clocks (h : Fine (tt r) V) (G : Grown r.1.1) (H : Thin r.1.1) {D : ℕ → Set ℝ} (hD : ∀ k, Dense (D k)) (hB : ∀ k (τ : ℝ≥0), (τ : ℝ) ∈ D k → ∀ a i l, ¬ BornAt r.1.1 a i l τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Set S12.Address) (M : Marks), Net r.1.1 A M ∧ (∀ k x φ, (k,x,φ) ∈ M → x.1 = 0 ∧ φ ∈ D k ∧ ∃ n, k = code x n) ∧ ∀ P, All r.1.1 A M P → Tiny ε (bulk r.1.1 P) := by
  obtain ⟨T, hT, hT'⟩ := H.cores ε hε
  choose σ s1 s2 using fun a => H.rests a ε hε
  have ex : ∀ a, ∃ σ' : ℝ≥0, σ a < σ' ∧ Alive r.1.1 a σ' := fun a => by
    obtain ⟨p, p1, p2⟩ := s1 a
    obtain ⟨q, q1, q2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 p2
    exact ⟨q, by exact_mod_cast q1, p, p1, q2⟩
  choose σ' s3 s4 using ex
  choose B hBf δ hδ hsm using fun a => sweeps_small h (s4 a) hε
  choose S φ c1 c2 c3 c4 c5 using fun a => clock_grid hD (code (0,a)) (σ a).2 (NNReal.coe_lt_coe.2 (s3 a)) (hδ a)
  let A₀ : Set S12.Address := {a | a = [] ∨ a = [0] ∨ ¬ Tiny ε (core .marks r.1.1 a)}
  let A : Set S12.Address := {b | b ∈ A₀ ∨ ∃ a ∈ A₀, ∃ i ∈ B a, b = kid a i}
  let M : Marks := {q | ∃ a ∈ A₀, ∃ n ∈ S a, q = (code (0,a) n,(0,a),φ a n)}
  have fA₀ : A₀.Finite := (((finite_singleton ([] : S12.Address)).union (finite_singleton ([0] : S12.Address))).union hT).subset fun a ha => by
    rcases ha with rfl | rfl | ha
    · exact .inl (.inl rfl)
    · exact .inl (.inr rfl)
    · exact .inr (by_contra fun h => ha (hT' a h))
  have up₀ : ∀ {a i}, kid a i ∈ A₀ → a ∈ A₀ := fun {a i} ha => by
    rcases ha with ha | ha | ha
    · exact absurd ha (kid_ne a i).1
    · exact absurd ha (kid_ne a i).2
    · exact .inr (.inr fun k => ha (k.mono (P1855.core_kid _ _ _)))
  have down₀ : ∀ {a i b}, b ∈ A₀ → kid a i <+: b → kid a i ∈ A₀ := fun {a i b} hb hp => by
    rcases hb with rfl | rfl | hb
    · exact absurd (List.prefix_nil.1 hp) (kid_ne a i).1
    · exact absurd (hp.eq_of_length (le_antisymm hp.length_le (List.length_pos_iff.2 (kid_ne a i).1))) (kid_ne a i).2
    · exact .inr (.inr fun k => hb (k.mono (P1761.core_mono (kid_ne a i).1 hp)))
  have hM : ∀ k x ψ, (k,x,ψ) ∈ M → ∃ a ∈ A₀, ∃ n ∈ S a, k = code (0,a) n ∧ x = (0,a) ∧ ψ = φ a n := by
    rintro k x ψ ⟨a, h1, n, h2, h3⟩
    simp only [Prod.mk.injEq] at h3
    exact ⟨a, h1, n, h2, h3.1, h3.2.1, h3.2.2⟩
  have N : Net r.1.1 A M := by
    refine ⟨?_, ?_, .inl (.inl rfl), .inl (.inr (.inl rfl)), ?_, ?_, ?_, ?_, ?_⟩
    · refine (fA₀.union (fA₀.biUnion fun a _ => (hBf a).image (kid a))).subset ?_
      rintro b (hb | ⟨a, ha, i, hi, rfl⟩)
      · exact .inl hb
      · exact .inr (mem_iUnion₂.2 ⟨a, ha, mem_image_of_mem _ hi⟩)
    · refine (fA₀.biUnion fun a _ => (c1 a).image fun n => (code (0,a) n,((0,a) : ℕ × S12.Address),φ a n)).subset ?_
      rintro q ⟨a, ha, n, hn, rfl⟩
      exact mem_iUnion₂.2 ⟨a, ha, mem_image_of_mem _ hn⟩
    · rintro a i (ha | ⟨a', ha, j, hj, h1⟩)
      · exact .inl (up₀ ha)
      · obtain ⟨rfl, rfl⟩ := kid_two h1; exact .inl ha
    · rintro a i b (hb | ⟨a', ha, j, hj, rfl⟩) hp
      · exact .inl (down₀ hb hp)
      · rcases prefix_kid (kid_ne a i).1 hp with h1 | h1
        · obtain ⟨rfl, rfl⟩ := kid_two h1; exact .inr ⟨_, ha, _, hj, rfl⟩
        · exact .inl (down₀ ha h1)
    · intro k a τ hq
      obtain ⟨a', ha, n, hn, rfl, h2, h3⟩ := hM _ _ _ hq
      obtain rfl : a = a' := congrArg Prod.snd h2
      obtain ⟨g1, g2, g3⟩ := c2 a n hn
      rw [← h3] at g1 g2 g3
      exact ⟨NNReal.coe_pos.1 g2, fun i l => hB _ _ g1 _ _ _, P2148.alive_mono (s4 a) (NNReal.coe_lt_coe.1 g3).le⟩
    · intro k b ψ hq
      obtain ⟨a', -, n, -, -, h2, -⟩ := hM _ _ _ hq
      exact absurd (congrArg Prod.fst h2) one_ne_zero
    · intro k x ψ k' x' ψ' hq hq'
      obtain ⟨a, ha, n, hn, rfl, rfl, rfl⟩ := hM _ _ _ hq
      obtain ⟨a', ha', n', hn', rfl, rfl, rfl⟩ := hM _ _ _ hq'
      constructor
      · intro e; obtain ⟨e1, rfl⟩ := code_inj e; obtain rfl : a = a' := congrArg Prod.snd e1; exact ⟨rfl, rfl⟩
      · rintro ⟨e1, e2⟩; obtain rfl : a = a' := congrArg Prod.snd e1; rw [c3 a hn hn' e2]
  refine ⟨A, M, N, ?_, ?_⟩
  · intro k x ψ hq
    obtain ⟨a, ha, n, hn, rfl, rfl, rfl⟩ := hM _ _ _ hq
    exact ⟨rfl, (c2 a n hn).1, n, rfl⟩
  -- the marks of a caller in A₀ are stops
  have mk : ∀ {a}, a ∈ A₀ → ∀ n ∈ S a, ∃ g ∈ stops A M a, (tm r.1.1 a g : ℝ) = φ a n := fun {a} ha n hn => by
    obtain ⟨g1, g2, g3⟩ := c2 a n hn
    have hm : (code (0,a) n,((0,a) : ℕ × S12.Address),((⟨φ a n, g2.le⟩ : ℝ≥0) : ℝ)) ∈ M := ⟨a, ha, n, hn, rfl⟩
    have hs : Stop.mark (code (0,a) n) ⟨φ a n, g2.le⟩ ∈ stops A M a := .inr (.inr ⟨_, _, rfl, hm⟩)
    refine ⟨_, hs, ?_⟩
    rw [((stop_at G N hs).1).1]; rfl
  -- the other callers have one part
  have leaf : ∀ {a}, a ∈ A → a ∉ A₀ → Tiny ε (core .marks r.1.1 a) := fun {a} _ ha => by
    by_contra k; exact ha (.inr (.inr k))
  intro P hP
  cases hP with
  | sweep a e f h1 h2 =>
    have g1 := stop_at G N h2.1
    have g2 := stop_at G N h2.2.1
    rw [P2148.sweep_bulk h.tree g1.1 g2.1]
    by_cases ha : a ∈ A₀
    swap
    · exact (leaf h1 ha).mono (span_core _ _ _ _)
    have h3 := h2.2.2.1
    have late : tm r.1.1 a f ≤ σ' a ∨ σ a ≤ tm r.1.1 a e := by
      rcases le_total (tm r.1.1 a f) (σ' a) with k | k
      · exact .inl k
      refine .inr (NNReal.coe_le_coe.1 (c5 a _ fun n hn => ?_))
      obtain ⟨g, k1, k2⟩ := mk ha n hn
      rw [← k2]
      refine NNReal.coe_le_coe.2 ((h2.2.2.2 g k1).resolve_right fun k3 => ?_)
      have := NNReal.coe_le_coe.2 (k.trans k3)
      rw [k2] at this
      exact absurd (c2 a n hn).2.2 this.not_gt
    rcases late with k | k
    · refine hsm a _ _ h3 k (c4 a _ _ (tm r.1.1 a e).2 (NNReal.coe_lt_coe.2 h3) (NNReal.coe_le_coe.2 k) fun n hn ⟨k1, k2⟩ => ?_) fun i hi l τ hb ⟨k1, k2⟩ => ?_
      · obtain ⟨g, k3, k4⟩ := mk ha n hn
        rw [← k4] at k1 k2
        exact (h2.2.2.2 g k3).elim (NNReal.coe_lt_coe.1 k1).not_ge (NNReal.coe_lt_coe.1 k2).not_ge
      · have k3 : Stop.jump i ∈ stops A M a := .inr (.inl ⟨i, rfl, .inr ⟨a, ha, i, hi, rfl⟩⟩)
        have k4 := h2.2.2.2 _ k3
        rw [tm_at G (e := .jump i) ⟨l, hb⟩] at k4
        exact k4.elim k1.not_ge k2.not_ge
    · refine (s2 a _ k).mono (closure_mono (biUnion_mono ?_ fun _ _ => subset_rfl))
      rintro i ⟨l, τ, k1, k2, -⟩; exact ⟨l, τ, k1, k2⟩
  | rest a e h1 h2 h3 =>
    have g1 := stop_at G N h2
    rw [P2148.rest_bulk h.tree g1.1]
    by_cases ha : a ∈ A₀
    swap
    · exact (leaf h1 ha).mono (rest_core _ _ _)
    refine s2 a _ (NNReal.coe_le_coe.1 (c5 a _ fun n hn => ?_))
    obtain ⟨g, k1, k2⟩ := mk ha n hn
    rw [← k2]; exact NNReal.coe_le_coe.2 (h3 g k1)
  | bridge => exact fun p hp => hp.elim
  | slice => exact fun p hp => hp.elim
  | central => exact fun p hp => hp.elim

/-- **Rings.** -/
theorem rings (h : Fine (tt r) V) (N : Net r.1.1 A M) {D : ℕ → Set ℝ} (hD : ∀ k, Dense (D k)) (hM : ∀ k x φ, (k,x,φ) ∈ M → x.1 = 0 ∧ φ ∈ D k ∧ ∃ n, k = code x n) {F : S12.Address → Set ST1.Sphere} (hF : ∀ b, IsClosed (F b))
    {O : Set ST1.Sphere} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hFO : ∀ b, ∀ p ∈ F b, ∃ o ∈ O, dist p o ≤ ε) :
    ∃ M' : Marks, Net r.1.1 A M' ∧ (∀ a, stops A M' a = stops A M a) ∧ (∀ k x φ, (k,x,φ) ∈ M' → φ ∈ D k) ∧ (∀ k b φ, (k,(1,b),φ) ∈ M' → ringPath r.1.1 r.2 V b φ ∉ F b) ∧
      ∀ b ∈ A, (V b).positive = true → ∀ e f, Next Cut.pos (cuts M' b) e f → (∃ p ∈ Icc e.pos f.pos, ringPath r.1.1 r.2 V b p ∈ O) → ∀ q ∈ Icc e.pos f.pos, ∃ o ∈ O, dist (ringPath r.1.1 r.2 V b q) o ≤ 2 * δ + ε := by
  have ex : ∀ b, ∃ (S : Set ℕ) (φ : ℕ → ℝ), S.Finite ∧ ((V b).positive = true → (∀ n ∈ S, φ n ∈ D (code (1,b) n) ∧ 0 < φ n ∧ φ n < 1 ∧ ringPath r.1.1 r.2 V b (φ n) ∉ F b) ∧ InjOn φ S ∧
      ∀ e f, 0 ≤ e → f ≤ 1 → (∀ n ∈ S, ¬ (e < φ n ∧ φ n < f)) → (∃ p ∈ Icc e f, ringPath r.1.1 r.2 V b p ∈ O) → ∀ q ∈ Icc e f, ∃ o ∈ O, dist (ringPath r.1.1 r.2 V b q) o ≤ 2 * δ + ε) := fun b => by
    by_cases hp : (V b).positive = true
    · obtain ⟨S, φ, h1, h2, h3, h4⟩ := ring_grid (P2148.ring_cont h.good hp) hD (code (1,b)) (hF b) hε hδ (hFO b)
      exact ⟨S, φ, h1, fun _ => ⟨h2, h3, h4⟩⟩
    · exact ⟨∅, fun _ => 0, finite_empty, fun h => absurd h hp⟩
  choose S φ c1 c2 using ex
  let R : Marks := {q | ∃ b ∈ A, (V b).positive = true ∧ ∃ n ∈ S b, q = (code (1,b) n,(1,b),φ b n)}
  have hR : ∀ k x ψ, (k,x,ψ) ∈ R → ∃ b ∈ A, (V b).positive = true ∧ ∃ n ∈ S b, k = code (1,b) n ∧ x = (1,b) ∧ ψ = φ b n := by
    rintro k x ψ ⟨a, h1, h0, n, h2, h3⟩
    simp only [Prod.mk.injEq] at h3
    exact ⟨a, h1, h0, n, h2, h3.1, h3.2.1, h3.2.2⟩
  have ax0 : ∀ k a ψ, (k,(0,a),ψ) ∈ M ∪ R → (k,(0,a),ψ) ∈ M := by
    rintro k a ψ (hq | hq)
    · exact hq
    · obtain ⟨b, -, -, n, -, -, h2, -⟩ := hR _ _ _ hq; exact absurd (congrArg Prod.fst h2) zero_ne_one
  have ax1 : ∀ k a ψ, (k,(1,a),ψ) ∈ M ∪ R → (k,(1,a),ψ) ∈ R := by
    rintro k a ψ (hq | hq)
    · exact absurd (hM _ _ _ hq).1 one_ne_zero
    · exact hq
  have N' : Net r.1.1 A (M ∪ R) := by
   refine ⟨N.finA, N.finM.union ?_, N.nil, N.red, N.up, N.down, fun k a τ hq => N.clock k a τ (ax0 _ _ _ hq), fun k b ψ hq => ?_, ?_⟩
   · refine (N.finA.biUnion fun b _ => (c1 b).image fun n => (code (1,b) n,((1,b) : ℕ × S12.Address),φ b n)).subset ?_
     rintro q ⟨a, ha, -, n, hn, rfl⟩
     exact mem_iUnion₂.2 ⟨a, ha, mem_image_of_mem _ hn⟩
   · obtain ⟨b', -, h0, n, hn, rfl, h2, rfl⟩ := hR _ _ _ (ax1 _ _ _ hq)
     exact ⟨((c2 b' h0).1 n hn).2.1, ((c2 b' h0).1 n hn).2.2.1⟩
   · have mixed : ∀ {k x ψ k' x' ψ'}, (k,x,ψ) ∈ M → (k',x',ψ') ∈ R → k ≠ k' ∧ x ≠ x' := fun {k x ψ k' x' ψ'} hq hq' => by
       obtain ⟨h1, -, n, rfl⟩ := hM _ _ _ hq
       obtain ⟨b, -, -, n', -, rfl, rfl, -⟩ := hR _ _ _ hq'
       have hne : x ≠ (1,b) := fun e => by rw [e] at h1; exact one_ne_zero h1
       exact ⟨fun e => hne (code_inj e).1, hne⟩
     rintro k x ψ k' x' ψ' (hq | hq) (hq' | hq')
     · exact N.num _ _ _ _ _ _ hq hq'
     · exact ⟨fun e => absurd e (mixed hq hq').1, fun e => absurd e.1 (mixed hq hq').2⟩
     · exact ⟨fun e => absurd e.symm (mixed hq' hq).1, fun e => absurd e.1.symm (mixed hq' hq).2⟩
     · obtain ⟨b, -, h0, n, hn, rfl, rfl, rfl⟩ := hR _ _ _ hq
       obtain ⟨b', -, -, n', hn', rfl, rfl, rfl⟩ := hR _ _ _ hq'
       constructor
       · intro e; obtain ⟨e1, rfl⟩ := code_inj e; obtain rfl : b = b' := congrArg Prod.snd e1; exact ⟨rfl, rfl⟩
       · rintro ⟨e1, e2⟩; obtain rfl : b = b' := congrArg Prod.snd e1; rw [(c2 b h0).2.1 hn hn' e2]
  refine ⟨M ∪ R, N', fun a => ?_, ?_, fun k b ψ hq => ?_, fun b hb hp e f hn => ?_⟩
  · ext e
    constructor
    · rintro (h1 | h1 | ⟨k, τ, h1, h2⟩)
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr ⟨k, τ, h1, ax0 _ _ _ h2⟩)
    · rintro (h1 | h1 | ⟨k, τ, h1, h2⟩)
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr ⟨k, τ, h1, .inl h2⟩)
  · rintro k x ψ (hq | hq)
    · exact (hM _ _ _ hq).2.1
    · obtain ⟨b, -, h0, n, hn, rfl, rfl, rfl⟩ := hR _ _ _ hq
      exact ((c2 b h0).1 n hn).1
  · obtain ⟨b', -, h0, n, hn, rfl, h2, rfl⟩ := hR _ _ _ (ax1 _ _ _ hq)
    obtain rfl : b = b' := congrArg Prod.snd h2
    exact ((c2 b h0).1 n hn).2.2.2
  · refine (c2 b hp).2.2 e.pos f.pos (P2148.cut_mem (cut_inner N' hn.1)).1 (P2148.cut_mem (cut_inner N' hn.2.1)).2 fun n hn' ⟨k1, k2⟩ => ?_
    · have hm : Cut.mark (code (1,b) n) (φ b n) ∈ cuts (M ∪ R) b := .inr (.inr ⟨_, _, rfl, .inr ⟨b, hb, hp, n, hn', rfl⟩⟩)
      exact (hn.2.2.2 _ hm).elim (not_le.2 k1) (not_le.2 k2)

end CriticalFK.P2146
