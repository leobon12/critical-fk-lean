import CriticalFK.P1647Fam

/-! P1981. Transports onto a disk which is kept whole and whose target is only known to keep its distance from the marked places, or to go away from
them: then an arc which the target cuts is long, and the orientation is seen from it. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1981
open I01 P965 P1647

variable {A : Type}

/-- `P1647.transport_fixed` if one arc is long: fewer differences have to settle. -/
theorem long_fixed [Finite A] {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {lo hi c : A → ℕ → ℤ} {S T : ℕ → List (ℕ × ℕ)}
    (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hT : ∀ᶠ j in atTop, ∀ v b b', (v, b) ∈ T j → (v, b') ∈ T j → b = b')
    (hr : ∀ᶠ j in atTop, ∀ d b : ℤ, (∃ (v d' b' : ℕ), (v, d') ∈ S j ∧ (v, b') ∈ T j ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b) ↔
      ∃ i, lo i j ≤ d ∧ d < hi i j ∧ b = c i j + σ * d)
    (h1 : ∀ i, Sharp fun j => lo i j - hi i j) (h2 : ∀ i k, Sharp fun j => c i j - c k j)
    (h3 : ∀ i k, Sharp fun j => hi i j - hi k j) (h4 : ∀ i, Sharp (c i)) (hb : ∃ i, Tendsto (fun j => lo i j - hi i j) atTop atBot) :
    Fixed fun j => (transportReversed (S j) (T j), transportSignature (S j) (T j) (transportReversed (S j) (T j))) := by
  -- the values in the orientation with the factor `τ`
  let T' : ℕ → List (ℕ × ℕ) := fun j => if ∀ v b b', (v, b) ∈ T j → (v, b') ∈ T j → b = b' then T j else []
  have hT' : ∀ j v b b', (v, b) ∈ T' j → (v, b') ∈ T' j → b = b' := by
    intro j; simp only [T']; split_ifs with h
    · exact h
    · intro v b b' h; simp at h
  have eT : ∀ᶠ j in atTop, T' j = T j := hT.mono fun j hj => by simp only [T']; rw [ite_eq_left hj]
  let g : ℤ → ℕ → ℕ × ℕ → List ℤ := fun τ j a => ((T' j).filter fun b => b.1 = a.1).map fun b => (b.2 : ℤ) - τ * (a.2 : ℤ)
  have hg : ∀ τ j a, ∀ z ∈ g τ j a, ∀ z' ∈ g τ j a, z = z' := by
    intro τ j a z hz z' hz'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hz'
    obtain ⟨k1, k2⟩ := List.mem_filter.1 hb
    obtain ⟨k3, k4⟩ := List.mem_filter.1 hb'
    have k2 := of_decide_eq_true k2
    have k4 := of_decide_eq_true k4
    rw [hT' j a.1 b.2 b'.2 (k2 ▸ k1) (k4 ▸ k3)]
  have hV : ∀ᶠ j in atTop, ∀ rev, transportValues (S j) (T j) rev = ((S j).flatMap (g (if rev then -1 else 1) j)).dedup :=
    eT.mono fun j hj rev => by simp only [g, hj]; rfl
  have hv : ∀ τ : ℤ, ∀ᶠ j in atTop, ∀ (d : ℕ) z, (∃ a ∈ S j, a.2 = d ∧ z ∈ g τ j a) ↔
      ∃ i, lo i j ≤ d ∧ (d : ℤ) < hi i j ∧ z = c i j + σ * d - τ * d := by
    intro τ
    filter_upwards [hr, eT] with j hj eT d z
    constructor
    · rintro ⟨⟨v, d'⟩, ha, rfl, hz⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
      obtain ⟨k1, k2⟩ := List.mem_filter.1 hb
      have k2 := of_decide_eq_true k2
      rw [eT] at k1
      obtain ⟨i, q1, q2, q3⟩ := (hj d' b.2).1 ⟨v, d', b.2, ha, by rw [← show b.1 = v from k2]; exact k1, rfl, rfl⟩
      exact ⟨i, q1, q2, by rw [q3]⟩
    · rintro ⟨i, q1, q2, rfl⟩
      obtain ⟨v, d', b', k1, k2, k3, k4⟩ := (hj d _).2 ⟨i, q1, q2, rfl⟩
      obtain rfl : d' = d := by exact_mod_cast k3
      refine ⟨_, k1, rfl, List.mem_map.2 ⟨(v, b'), List.mem_filter.2 ⟨eT ▸ k2, by simp⟩, ?_⟩⟩
      simp only [k4]
  have hlo : ∀ᶠ j in atTop, ∀ i, lo i j < hi i j → 0 ≤ lo i j := hr.mono fun j hj i hi' => by
    obtain ⟨v, d', b', -, -, k, -⟩ := (hj (lo i j) _).2 ⟨i, le_rfl, hi', rfl⟩
    omega
  -- the good orientation
  have hp := pat_fixed h1 h2 h3 h4
  obtain ⟨L, hL⟩ := values_fixed (S := S) (g := g σ) hp
    (by filter_upwards [hv σ, hlo] with j q1 q2
        exact ⟨fun d z => (q1 d z).trans (exists_congr fun i => by rw [add_sub_cancel_right]), q2⟩) hS (hg σ)
  -- the other orientation
  have hinf : Tendsto (fun j => ((S j).flatMap (g (-σ) j)).dedup.length) atTop atTop := by
    obtain ⟨i, hi'⟩ := hb
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [hi'.eventually_le_atBot (-(n : ℤ)), hv (-σ), hlo] with j q1 q2 q3
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.zero_le _
    have q4 := q3 i (by omega)
    let f : ℕ → ℤ := fun k => c i j + σ * (lo i j + k) - (-σ) * (lo i j + k)
    have hf : (List.range n).map f ⊆ ((S j).flatMap (g (-σ) j)).dedup := by
      intro z hz
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
      have hk := List.mem_range.1 hk
      obtain ⟨a, ha, -, hz⟩ := (q2 (lo i j + k).toNat (f k)).2 ⟨i, by omega, by omega, by
        rw [Int.toNat_of_nonneg (by omega)]⟩
      exact List.mem_dedup.2 (List.mem_flatMap.2 ⟨a, ha, hz⟩)
    have hn' : ((List.range n).map f).Nodup := by
      refine List.Nodup.map (fun k k' h => ?_) List.nodup_range
      simp only [f] at h
      rcases hσ with rfl | rfl <;> omega
    simpa using (List.subperm_of_subset hn' hf).length_le
  have hsig := signature_fixed hp L
  have e1 : ∀ᶠ j in atTop, transportValues (S j) (T j) (decide (σ = -1)) = L.map (c · j) := by
    filter_upwards [hV, hL] with j q1 q2
    rw [q1, ← q2]
    rcases hσ with rfl | rfl <;> simp
  have e2 : ∀ᶠ j in atTop, transportValues (S j) (T j) (decide (σ = 1)) = ((S j).flatMap (g (-σ) j)).dedup := by
    filter_upwards [hV] with j q1
    rw [q1]
    rcases hσ with rfl | rfl <;> simp
  have hrev : ∀ j, transportReversed (S j) (T j) =
      decide ((transportValues (S j) (T j) true).length < (transportValues (S j) (T j) false).length) := fun j => rfl
  have hsg : ∀ j rev, transportSignature (S j) (T j) rev = (transportValues (S j) (T j) rev).map fun z =>
      (((transportValues (S j) (T j) rev).filter (· < z)).length, Int.sign z) := fun j rev => rfl
  obtain ⟨s, hs⟩ := hsig
  refine ⟨(decide (σ = -1), s), ?_⟩
  filter_upwards [e1, e2, hs, hinf.eventually_gt_atTop L.length] with j q1 q2 q3 q4
  have q5 := congrArg List.length q1
  rw [List.length_map] at q5
  rw [← q2] at q4
  have q6 : transportReversed (S j) (T j) = decide (σ = -1) := by
    rw [hrev]
    rcases hσ with rfl | rfl <;> simp at q4 q5 ⊢ <;> omega
  rw [q6, hsg, q1]
  exact Prod.ext rfl q3

variable {K : (ℕ → ℤ) → Prop} {T : ℕ → ℤ} {τ ρ : ℤ}

/-- An end of an arc: a marked place, or the place after the target. -/
def End (K : (ℕ → ℤ) → Prop) (T y : ℕ → ℤ) : Prop := K y ∨ y = fun j => T j + 1

theorem sharp_congr {y z : ℕ → ℤ} (h : Sharp y) (e : ∀ j, y j = z j) : Sharp z := by rwa [← funext e]

theorem End.sharp (C : Cls K) (hT : ∀ y, K y → Sharp fun j => T j - y j) {a b y : ℕ → ℤ} (ha : End K T a) (hb : End K T b) (hy : K y) :
    Sharp fun j => a j - b j + y j := by
  rcases ha with ha | rfl <;> rcases hb with hb | rfl
  · exact C.sharp (C.add (C.sub ha hb) hy)
  · exact sharp_congr (sharp_neg (hT _ (C.sub (C.add ha hy) (C.const 1)))) fun j => by ring
  · exact sharp_congr (hT _ (C.sub (C.sub hb hy) (C.const 1))) fun j => by ring
  · exact sharp_congr (C.sharp hy) fun j => by ring

/-- The arc `a` of places, as numbers `d = c + τ k`. -/
def On (τ : ℤ) (a : Tri) (j : ℕ) (k d : ℤ) : Prop := a.1 j ≤ k ∧ k < a.2.1 j ∧ d = a.2.2 j + τ * k

/-- An arc with ends of both kinds; it is long if the target is an end. -/
def Good (K : (ℕ → ℤ) → Prop) (T : ℕ → ℤ) (a : Tri) : Prop :=
  K a.2.2 ∧ End K T a.1 ∧ End K T a.2.1 ∧ ((K a.1 ∧ K a.2.1) ∨ Tendsto (fun j => a.1 j - a.2.1 j) atTop atBot)

theorem glue {q : ℕ → ℤ → Prop} : ∀ L : List Tri, (∀ a ∈ L, ∃ l : List Tri, (∀ b ∈ l, Good K T b) ∧
      ∀ᶠ j in atTop, ∀ k d, (On τ a j k d ∧ q j k) ↔ ∃ b ∈ l, On τ b j k d) →
    ∃ l : List Tri, (∀ b ∈ l, Good K T b) ∧ ∀ᶠ j in atTop, ∀ k d, ((∃ a ∈ L, On τ a j k d) ∧ q j k) ↔ ∃ b ∈ l, On τ b j k d
  | [], _ => ⟨[], by simp, .of_forall fun j k d => by simp⟩
  | a :: L, h => by
    obtain ⟨l, h1, h2⟩ := glue L fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨l', h3, h4⟩ := h a List.mem_cons_self
    refine ⟨l' ++ l, fun b hb => (List.mem_append.1 hb).elim (h3 b) (h1 b), ?_⟩
    filter_upwards [h2, h4] with j k2 k4 k d
    simp only [List.mem_cons, List.mem_append, or_and_right, exists_or, exists_eq_left, ← k2, ← k4]

/-- The target is far from each marked place. -/
def Far (K : (ℕ → ℤ) → Prop) (T : ℕ → ℤ) : Prop := ∀ y, K y → Tendsto (fun j => T j - y j) atTop atTop ∨ Tendsto (fun j => T j - y j) atTop atBot

theorem cut_low (F : Far K T) {a : Tri} (ha : K a.1 ∧ K a.2.1 ∧ K a.2.2) : ∃ l : List Tri, (∀ b ∈ l, Good K T b) ∧
    ∀ᶠ j in atTop, ∀ k d, (On τ a j k d ∧ k ≤ T j) ↔ ∃ b ∈ l, On τ b j k d := by
  obtain ⟨h1, h2, h3⟩ := ha
  rcases F _ h1 with k1 | k1
  · rcases F _ h2 with k2 | k2
    · refine ⟨[a], by simpa using ⟨h3, .inl h1, .inl h2, .inl ⟨h1, h2⟩⟩, ?_⟩
      filter_upwards [k2.eventually_ge_atTop 0] with j q k d
      simp only [On, List.mem_singleton, exists_eq_left]
      exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
    · refine ⟨[(a.1, fun j => T j + 1, a.2.2)], ?_, ?_⟩
      · rintro b hb
        obtain rfl := List.mem_singleton.1 hb
        refine ⟨h3, .inl h1, .inr rfl, .inr (tendsto_atBot.2 fun n => ?_)⟩
        filter_upwards [k1.eventually_ge_atTop (-n)] with j q
        omega
      · filter_upwards [k2.eventually_le_atBot (-1)] with j q k d
        simp only [On, List.mem_singleton, exists_eq_left]
        constructor
        · rintro ⟨⟨q1, q2, q3⟩, q4⟩; exact ⟨q1, by omega, q3⟩
        · rintro ⟨q1, q2, q3⟩; exact ⟨⟨q1, by omega, q3⟩, by omega⟩
  · refine ⟨[], by simp, ?_⟩
    filter_upwards [k1.eventually_le_atBot (-1)] with j q k d
    simp only [On, List.not_mem_nil, false_and, exists_false, iff_false]
    rintro ⟨⟨q1, -⟩, q4⟩; omega

theorem cut_high (F : Far K T) {a : Tri} (ha : K a.1 ∧ K a.2.1 ∧ K a.2.2) : ∃ l : List Tri, (∀ b ∈ l, Good K T b) ∧
    ∀ᶠ j in atTop, ∀ k d, (On τ a j k d ∧ T j < k) ↔ ∃ b ∈ l, On τ b j k d := by
  obtain ⟨h1, h2, h3⟩ := ha
  rcases F _ h2 with k2 | k2
  · refine ⟨[], by simp, ?_⟩
    filter_upwards [k2.eventually_ge_atTop 0] with j q k d
    simp only [On, List.not_mem_nil, false_and, exists_false, iff_false]
    rintro ⟨⟨-, q1, -⟩, q4⟩; omega
  · rcases F _ h1 with k1 | k1
    · refine ⟨[(fun j => T j + 1, a.2)], ?_, ?_⟩
      · rintro b hb
        obtain rfl := List.mem_singleton.1 hb
        refine ⟨h3, .inr rfl, .inl h2, .inr (tendsto_atBot.2 fun n => ?_)⟩
        filter_upwards [k2.eventually_le_atBot (n - 1)] with j q
        omega
      · filter_upwards [k1.eventually_ge_atTop 0] with j q k d
        simp only [On, List.mem_singleton, exists_eq_left]
        constructor
        · rintro ⟨⟨q1, q2, q3⟩, q4⟩; exact ⟨by omega, q2, q3⟩
        · rintro ⟨q1, q2, q3⟩; exact ⟨⟨by omega, q2, q3⟩, by omega⟩
    · refine ⟨[a], by simpa using ⟨h3, .inl h1, .inl h2, .inl ⟨h1, h2⟩⟩, ?_⟩
      filter_upwards [k1.eventually_le_atBot (-1)] with j q k d
      simp only [On, List.mem_singleton, exists_eq_left]
      exact ⟨fun h => h.1, fun h => ⟨h, by have := h.1; omega⟩⟩

variable {S S' : ℕ → List (ℕ × ℕ)}

/-- **Good arcs of places settle.** Each arc has its own origin `u` of the numbers of the consumer. -/
theorem good_fixed (C : Cls K) (hT : ∀ y, K y → Sharp fun j => T j - y j) (hτ : τ = 1 ∨ τ = -1) (hρ : ρ = 1 ∨ ρ = -1)
    (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hS' : ∀ᶠ j in atTop, ∀ v b b', (v, b) ∈ S' j → (v, b') ∈ S' j → b = b')
    (L : List (Tri × (ℕ → ℤ))) (hL : ∀ a ∈ L, Good K T a.1 ∧ K a.2)
    (e : ∀ᶠ j in atTop, ∀ d b : ℤ, (∃ (v d' b' : ℕ), (v, d') ∈ S j ∧ (v, b') ∈ S' j ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b) ↔
      ∃ a ∈ L, ∃ k, On τ a.1 j k d ∧ b = a.2 j + ρ * k) :
    Fixed fun j => (transportReversed (S j) (S' j), transportSignature (S j) (S' j) (transportReversed (S j) (S' j))) := by
  have hσ : τ * ρ = 1 ∨ τ * ρ = -1 := by rcases hτ with rfl | rfl <;> rcases hρ with rfl | rfl <;> simp
  -- the arcs of numbers of the source
  let f : Tri × (ℕ → ℤ) → Tri := fun a => if τ = 1 then (fun j => a.1.2.2 j + a.1.1 j, fun j => a.1.2.2 j + a.1.2.1 j, fun j => a.2 j - τ * ρ * a.1.2.2 j)
    else (fun j => a.1.2.2 j - a.1.2.1 j + 1, fun j => a.1.2.2 j - a.1.1 j + 1, fun j => a.2 j - τ * ρ * a.1.2.2 j)
  have hf : ∀ a j d b, (∃ k, On τ a.1 j k d ∧ b = a.2 j + ρ * k) ↔ (f a).1 j ≤ d ∧ d < (f a).2.1 j ∧ b = (f a).2.2 j + τ * ρ * d := by
    intro a j d b
    rcases hτ with rfl | rfl
    · simp only [f, On, ite_true, one_mul]
      constructor
      · rintro ⟨k, ⟨h1, h2, rfl⟩, rfl⟩; exact ⟨by omega, by omega, by ring⟩
      · rintro ⟨h1, h2, rfl⟩; exact ⟨d - a.1.2.2 j, ⟨by omega, by omega, by ring⟩, by ring⟩
    · simp only [f, On, show ((-1 : ℤ) = 1) = False by simp, ite_false]
      constructor
      · rintro ⟨k, ⟨h1, h2, rfl⟩, rfl⟩; exact ⟨by omega, by omega, by ring⟩
      · rintro ⟨h1, h2, rfl⟩; exact ⟨a.1.2.2 j - d, ⟨by omega, by omega, by ring⟩, by ring⟩
  by_cases hb : ∃ a ∈ L, Tendsto (fun j => a.1.1 j - a.1.2.1 j) atTop atBot
  · obtain ⟨a₀, ha₀, hb⟩ := hb
    obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem ha₀
    have g := fun i : Fin L.length => hL _ (List.getElem_mem i.2)
    have sgn := fun {y : ℕ → ℤ} (h : K y) => C.sgn h hσ
    have hK : ∀ i : Fin L.length, K (f L[i]).2.2 := fun i => by
      have : (f L[i]).2.2 = fun j => L[i].2 j - τ * ρ * L[i].1.2.2 j := by simp only [f]; split_ifs <;> rfl
      rw [this]; exact C.sub (g i).2 (sgn (g i).1.1)
    refine long_fixed (A := Fin L.length) hσ (lo := fun i => (f L[i]).1) (hi := fun i => (f L[i]).2.1) (c := fun i => (f L[i]).2.2) hS hS' ?_
      (fun i => ?_) (fun i k => C.sharp (C.sub (hK i) (hK k))) (fun i k => ?_) (fun i => C.sharp (hK i)) ⟨⟨i₀, hi₀⟩, ?_⟩
    · filter_upwards [e] with j hj d b
      rw [hj]
      constructor
      · rintro ⟨a, ha, h3⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        exact ⟨⟨i, hi⟩, (hf _ _ _ _).1 h3⟩
      · rintro ⟨i, h3⟩
        exact ⟨_, List.getElem_mem i.2, (hf _ _ _ _).2 h3⟩
    · refine sharp_congr (End.sharp C hT (g i).1.2.1 (g i).1.2.2.1 (C.const 0)) fun j => ?_
      simp only [f]; split_ifs <;> dsimp only [Fin.getElem_fin] <;> ring
    · rcases hτ with rfl | rfl
      · refine sharp_congr (End.sharp C hT (g i).1.2.2.1 (g k).1.2.2.1 (C.sub (g i).1.1 (g k).1.1)) fun j => ?_
        simp only [f, ite_true, Fin.getElem_fin]; ring
      · refine sharp_congr (End.sharp C hT (g k).1.2.1 (g i).1.2.1 (C.sub (g i).1.1 (g k).1.1)) fun j => ?_
        simp only [f, show ((-1 : ℤ) = 1) = False by simp, ite_false, Fin.getElem_fin]; ring
    · refine hb.congr fun j => ?_
      simp only [f]; split_ifs <;> dsimp only [Fin.getElem_fin] <;> ring
  · refine Arcs3.fixed C hσ hS hS' ⟨L.map f, fun b hb' => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb'
      obtain ⟨⟨h1, -, -, h2⟩, h3⟩ := hL a ha
      obtain ⟨h4, h5⟩ := h2.resolve_right fun h => hb ⟨a, ha, h⟩
      simp only [f]
      split_ifs
      · exact ⟨C.add h1 h4, C.add h1 h5, C.sub h3 (C.sgn h1 hσ)⟩
      · exact ⟨C.addc (C.sub h1 h5) 1, C.addc (C.sub h1 h4) 1, C.sub h3 (C.sgn h1 hσ)⟩
    · filter_upwards [e] with j hj d b
      rw [hj]
      simp only [hf, List.mem_map, exists_exists_and_eq_and]

/-- **A rim cut at the target.** `R` are the places of the source labels on the rim; the consumer has the places before the target (`low`) or
after it, numbered from `u`, and perhaps the first place with the number 0. -/
theorem cut_fixed (C : Cls K) (hT : ∀ y, K y → Sharp fun j => T j - y j) (hτ : τ = 1 ∨ τ = -1) (hρ : ρ = 1 ∨ ρ = -1) {u : ℕ → ℤ} (hu : K u)
    (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hS' : ∀ᶠ j in atTop, ∀ v b b', (v, b) ∈ S' j → (v, b') ∈ S' j → b = b')
    {R : ℕ → ℤ → ℤ → Prop} (hR : Arcs3 K τ R) (below first : Prop)
    (e : ∀ᶠ j in atTop, ∀ d b : ℤ, (∃ (v d' b' : ℕ), (v, d') ∈ S j ∧ (v, b') ∈ S' j ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b) ↔
      (∃ k, R j k d ∧ (if below then k ≤ T j else T j < k) ∧ b = u j + ρ * k) ∨ (first ∧ R j 0 d ∧ b = 0)) :
    Fixed fun j => (transportReversed (S j) (S' j), transportSignature (S j) (S' j) (transportReversed (S j) (S' j))) := by
  have hσ : τ * ρ = 1 ∨ τ * ρ = -1 := by rcases hτ with rfl | rfl <;> rcases hρ with rfl | rfl <;> simp
  by_cases hA : ∃ y, K y ∧ Fixed fun j => T j - y j
  · obtain ⟨y, hy, z, hz⟩ := hA
    have kT : K T := C.congr (C.addc hy z) (hz.mono fun j hj => by have hj : T j - y j = z := hj; omega)
    have h1 : Arcs3 K (τ * ρ) fun j d b => ∃ k, (R j k d ∧ (if below then k ≤ T j else T j < k)) ∧ b = u j + ρ * k := by
      refine Arcs3.comp C hρ hτ ?_ hu
      by_cases hb : below
      · refine (hR.lt C (C.addc kT 1)).congr (.of_forall fun j k d => ?_)
        simp only [hb, ite_true, Int.lt_add_one_iff]
      · refine (hR.ge C (C.addc kT 1)).congr (.of_forall fun j k d => ?_)
        simp only [hb, ite_false, Int.add_one_le_iff]
    have h2 : Arcs3 K (τ * ρ) fun j d b => first ∧ R j 0 d ∧ b = 0 := by
      by_cases hq : first
      · exact (hR.point C hσ hτ (C.const 0) (C.const 0)).congr (.of_forall fun j d b => by simp [hq])
      · exact .none (.of_forall fun j d b h => hq h.1)
    refine Arcs3.fixed C hσ hS hS' ((h1.or h2).congr ?_)
    filter_upwards [e] with j hj d b
    rw [hj]; simp only [and_assoc]
  · have F : Far K T := fun y hy => (hT y hy).resolve_left fun h => hA ⟨y, hy, h⟩
    obtain ⟨L, hL, hR'⟩ := hR
    obtain ⟨l, h1, h2⟩ : ∃ l : List Tri, (∀ b ∈ l, Good K T b) ∧
        ∀ᶠ j in atTop, ∀ k d, ((∃ a ∈ L, On τ a j k d) ∧ (if below then k ≤ T j else T j < k)) ↔ ∃ b ∈ l, On τ b j k d := by
      refine glue L fun a ha => ?_
      by_cases hb : below
      · simp only [hb, ite_true]; exact cut_low F (hL a ha)
      · simp only [hb, ite_false]; exact cut_high F (hL a ha)
    let l' : List Tri := if first then L.map fun a => (fun j => max (a.1 j) 0, fun j => min (a.2.1 j) 1, a.2.2) else []
    have h3 : ∀ b ∈ l', Good K T b := by
      intro b hb
      by_cases hq : first
      · simp only [l', hq, ite_true] at hb
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
        obtain ⟨q1, q2, q3⟩ := hL a ha
        have r1 := C.max q1 (C.const 0); have r2 := C.min q2 (C.const 1)
        exact ⟨q3, .inl r1, .inl r2, .inl ⟨r1, r2⟩⟩
      · simp [l', hq] at hb
    have h4 : ∀ j d, (∃ b ∈ l', ∃ k, On τ b j k d ∧ k = 0) ↔ first ∧ ∃ a ∈ L, On τ a j 0 d := by
      intro j d
      by_cases hq : first
      · simp only [l', hq, ite_true, List.mem_map, exists_exists_and_eq_and, true_and, exists_eq_right, On]
        refine exists_congr fun a => and_congr_right fun _ => ?_
        constructor
        · rintro ⟨q1, q2, q3⟩; exact ⟨(le_max_left _ _).trans q1, q2.trans_le (min_le_left _ _), q3⟩
        · rintro ⟨q1, q2, q3⟩; exact ⟨max_le q1 le_rfl, lt_min q2 one_pos, q3⟩
      · simp [l', hq]
    have h5 : ∀ j b, b ∈ l' → ∀ k d, On τ b j k d → k = 0 := by
      intro j b hb k d hk
      by_cases hq : first
      · simp only [l', hq, ite_true] at hb
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
        have q1 := (le_max_right _ _).trans hk.1
        have q2 := hk.2.1.trans_le (min_le_right _ _)
        omega
      · simp [l', hq] at hb
    refine good_fixed C hT hτ hρ hS hS' (l.map (fun a => (a, u)) ++ l'.map fun a => (a, fun _ => 0)) ?_ ?_
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha <;> obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      · exact ⟨h1 b hb, hu⟩
      · exact ⟨h3 b hb, C.const 0⟩
    · filter_upwards [e, hR', h2] with j q1 q2 q3 d b
      have q2' : ∀ k d, R j k d ↔ ∃ a ∈ L, On τ a j k d := q2
      rw [q1]
      simp only [List.mem_append, or_and_right, exists_or, List.mem_map, exists_exists_and_eq_and]
      refine or_congr ?_ ?_
      · constructor
        · rintro ⟨k, r1, r2, r3⟩
          obtain ⟨a, ha, r4⟩ := (q3 k d).1 ⟨(q2' k d).1 r1, r2⟩
          exact ⟨a, ha, k, r4, r3⟩
        · rintro ⟨a, ha, k, r4, r3⟩
          obtain ⟨r1, r2⟩ := (q3 k d).2 ⟨a, ha, r4⟩
          exact ⟨k, (q2' k d).2 r1, r2, r3⟩
      · constructor
        · rintro ⟨r1, r2, rfl⟩
          obtain ⟨a, ha, k, r3, rfl⟩ := (h4 j d).2 ⟨r1, (q2' 0 d).1 r2⟩
          exact ⟨a, ha, 0, r3, by simp⟩
        · rintro ⟨a, ha, k, r3, rfl⟩
          obtain rfl := h5 j a ha k d r3
          obtain ⟨r1, r2⟩ := (h4 j d).1 ⟨a, ha, 0, r3, rfl⟩
          exact ⟨r1, (q2' 0 d).2 r2, by simp⟩

end CriticalFK.P1981
