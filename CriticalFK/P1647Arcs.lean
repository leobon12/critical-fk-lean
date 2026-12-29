import CriticalFK.P965Defs

/-! P1647: lists of values which are constant on finitely many arcs. The list without repetitions is settled by finitely many
comparisons. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1647
open I01 P965

theorem Fixed.pi {ι : Type*} [Finite ι] {α : ι → Type*} {f : ∀ i, ℕ → α i} (h : ∀ i, Fixed (f i)) :
    Fixed fun j i => f i j := by
  choose t ht using h
  exact ⟨t, (eventually_all.2 ht).mono fun j hj => funext hj⟩

theorem sharp_neg {y : ℕ → ℤ} (h : Sharp y) : Sharp fun j => -y j := by
  rcases h with h | h | h
  · exact .inl (h.map _)
  · exact .inr (.inr (tendsto_neg_atTop_atBot.comp h))
  · exact .inr (.inl (tendsto_neg_atBot_atTop.comp h))

theorem sharp_add_const {y : ℕ → ℤ} (h : Sharp y) (k : ℤ) : Sharp fun j => y j + k := by
  rcases h with h | h | h
  · exact .inl (h.map (· + k))
  · exact .inr (.inl (tendsto_atTop_add_const_right _ _ h))
  · exact .inr (.inr (tendsto_atBot_add_const_right _ _ h))

theorem sharp_sign {y : ℕ → ℤ} (h : Sharp y) : Fixed fun j => Int.sign (y j) := by
  rcases h with h | h | h
  · exact h.map _
  · exact ⟨1, (h.eventually_gt_atTop 0).mono fun j hj => Int.sign_eq_one_of_pos hj⟩
  · exact ⟨-1, (h.eventually_lt_atBot 0).mono fun j hj => Int.sign_eq_neg_one_of_neg hj⟩

theorem sharp_lt {y z : ℕ → ℤ} (h : Sharp fun j => y j - z j) : Fixed fun j => y j < z j :=
  ((sharp_sign h).map fun s => s = -1).of_eventually (.of_forall fun j => by
    simp only [Int.sign_eq_neg_one_iff_neg, sub_neg])

/-- Values along a list with increasing numbers: in the list without repetitions the order is that of the last occurrences. -/
theorem dedup_order (g : ℕ × ℕ → List ℤ) (hg : ∀ a, ∀ z ∈ g a, ∀ z' ∈ g a, z = z') : ∀ S : List (ℕ × ℕ),
    S.Pairwise (fun a b => a.2 < b.2) →
    (S.flatMap g).dedup.Pairwise fun z z' => ∃ b ∈ S, z' ∈ g b ∧ ∀ a ∈ S, z ∈ g a → a.2 < b.2 := by
  intro S
  induction S with
  | nil => intro _; simp
  | cons a S ih =>
    intro hS
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hS
    have ih := ih h2
    have key : ∀ M : List ℤ, (∀ z ∈ M, z ∈ g a) →
        (M ++ S.flatMap g).dedup.Pairwise fun z z' => ∃ b ∈ a :: S, z' ∈ g b ∧ ∀ c ∈ a :: S, z ∈ g c → c.2 < b.2 := by
      intro M
      induction M with
      | nil =>
        intro _
        refine ih.imp fun {z z'} ⟨b, hb, h3, h4⟩ => ⟨b, List.mem_cons_of_mem _ hb, h3, fun c hc hz => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact h1 b hb
        · exact h4 c hc hz
      | cons z M ihM =>
        intro hM
        have ihM := ihM fun z hz => hM z (List.mem_cons_of_mem _ hz)
        rw [List.cons_append]
        by_cases hz : z ∈ M ++ S.flatMap g
        · rwa [List.dedup_cons_of_mem hz]
        · rw [List.dedup_cons_of_notMem hz, List.pairwise_cons]
          refine ⟨fun z' hz' => ?_, ihM⟩
          rw [List.mem_dedup] at hz'
          rcases List.mem_append.1 hz' with h | h
          · exact absurd (hg a z (hM z List.mem_cons_self) z' (hM z' (List.mem_cons_of_mem _ h)) ▸ h)
              fun h => hz (List.mem_append_left _ h)
          · obtain ⟨b, hb, hb'⟩ := List.mem_flatMap.1 h
            refine ⟨b, List.mem_cons_of_mem _ hb, hb', fun c hc hzc => ?_⟩
            rcases List.mem_cons.1 hc with rfl | hc
            · exact h1 b hb
            · exact absurd (List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hc, hzc⟩)) hz
    simpa using key (g a) fun z hz => hz

/-- What is compared: which arcs are not empty, the order of the values and of the upper ends, the signs. -/
abbrev Pat (A : Type) := A → A → Prop × Prop × Prop × ℤ

def pat {A : Type} (lo hi c : A → ℤ) : Pat A := fun a b => (lo a < hi a, c a < c b, hi a < hi b, Int.sign (c a))

/-- `L` lists the values, one index for each, in the order of the last occurrences. -/
def Lists {A : Type} (t : Pat A) (L : List A) : Prop :=
  (∀ a ∈ L, (t a a).1) ∧ (∀ a, (t a a).1 → ∃ b ∈ L, ¬ (t a b).2.1 ∧ ¬ (t b a).2.1) ∧
  L.Pairwise fun a b => (¬ (¬ (t a b).2.1 ∧ ¬ (t b a).2.1)) ∧ ∃ b', (t b' b').1 ∧ (¬ (t b' b).2.1 ∧ ¬ (t b b').2.1) ∧
    ∀ a', (t a' a').1 → (¬ (t a' a).2.1 ∧ ¬ (t a a').2.1) → (t a' b').2.2.1

variable {A : Type} {lo hi c : A → ℤ} {S : List (ℕ × ℕ)} {g : ℕ × ℕ → List ℤ}

theorem same_iff (a b : A) : (¬ (pat lo hi c a b).2.1 ∧ ¬ (pat lo hi c b a).2.1) ↔ c a = c b := by
  simp only [pat]; omega

/-- The values of the list are those of the arcs. -/
def Arcs (S : List (ℕ × ℕ)) (g : ℕ × ℕ → List ℤ) (lo hi c : A → ℤ) : Prop :=
  (∀ (d : ℕ) z, (∃ a ∈ S, a.2 = d ∧ z ∈ g a) ↔ ∃ i, lo i ≤ d ∧ (d : ℤ) < hi i ∧ z = c i) ∧ ∀ i, lo i < hi i → 0 ≤ lo i

theorem Arcs.mem (h : Arcs S g lo hi c) (z : ℤ) : z ∈ (S.flatMap g).dedup ↔ ∃ i, lo i < hi i ∧ z = c i := by
  rw [List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hz⟩
    obtain ⟨i, h1, h2, h3⟩ := (h.1 a.2 z).1 ⟨a, ha, rfl, hz⟩
    exact ⟨i, by omega, h3⟩
  · rintro ⟨i, h1, h3⟩
    have h0 := h.2 i h1
    obtain ⟨a, ha, -, hz⟩ := (h.1 (lo i).toNat z).2 ⟨i, by omega, by omega, h3⟩
    exact ⟨a, ha, hz⟩

/-- The order of the last occurrences, read from the arcs. -/
theorem Arcs.order (h : Arcs S g lo hi c) (hS : S.Pairwise fun a b => a.2 < b.2)
    (hg : ∀ a, ∀ z ∈ g a, ∀ z' ∈ g a, z = z') : (S.flatMap g).dedup.Pairwise fun z z' =>
      ∃ i', lo i' < hi i' ∧ z' = c i' ∧ ∀ i, lo i < hi i → z = c i → hi i < hi i' := by
  refine (dedup_order g hg S hS).imp fun {z z'} ⟨b, hb, h1, h2⟩ => ?_
  obtain ⟨i', h3, h4, h5⟩ := (h.1 b.2 z').1 ⟨b, hb, rfl, h1⟩
  refine ⟨i', by omega, h5, fun i hi1 hi2 => ?_⟩
  have h0 := h.2 i hi1
  obtain ⟨a, ha, h6, h7⟩ := (h.1 (hi i - 1).toNat z).2 ⟨i, by omega, by omega, hi2⟩
  have := h2 a ha h7
  omega

theorem lists_of (h : Arcs S g lo hi c) (hS : S.Pairwise fun a b => a.2 < b.2)
    (hg : ∀ a, ∀ z ∈ g a, ∀ z' ∈ g a, z = z') : ∃ L, Lists (pat lo hi c) L := by
  have hv := h.mem
  have ho := h.order hS hg
  have hn := List.nodup_dedup (S.flatMap g)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℤ → Option A, ∀ z ∈ (S.flatMap g).dedup, ∃ i, φ z = some i ∧ lo i < hi i ∧ z = c i := by
    refine ⟨fun z => if h : ∃ i, lo i < hi i ∧ z = c i then some h.choose else none, fun z hz => ?_⟩
    have h1 := (hv z).1 hz
    exact ⟨h1.choose, by simp only [h1, dite_true], h1.choose_spec⟩
  refine ⟨(S.flatMap g).dedup.filterMap φ, fun a ha => ?_, fun a ha => ?_, ?_⟩
  · obtain ⟨z, hz, h1⟩ := List.mem_filterMap.1 ha
    obtain ⟨i, h2, h3, -⟩ := hφ z hz
    cases h1.symm.trans h2
    exact h3
  · have hz := (hv (c a)).2 ⟨a, ha, rfl⟩
    obtain ⟨i, h2, h3, h4⟩ := hφ _ hz
    exact ⟨i, List.mem_filterMap.2 ⟨_, hz, h2⟩, (same_iff a i).2 h4⟩
  · rw [List.pairwise_filterMap]
    refine (List.Pairwise.and ho hn).imp_of_mem fun {z z'} hz hz' ⟨⟨i', h1, h2, h3⟩, hne⟩ b hb b' hb' => ?_
    obtain ⟨i, h4, -, h5⟩ := hφ z hz
    obtain ⟨k, h6, -, h7⟩ := hφ z' hz'
    cases h4.symm.trans hb
    cases h6.symm.trans hb'
    refine ⟨fun h => hne ?_, i', h1, (same_iff _ _).2 (h2.symm.trans h7), fun a' ha' hs => h3 a' ha' ?_⟩
    · rw [h5, h7]; exact (same_iff _ _).1 h
    · rw [h5]; exact ((same_iff _ _).1 hs).symm

theorem values_eq (h : Arcs S g lo hi c) (hS : S.Pairwise fun a b => a.2 < b.2)
    (hg : ∀ a, ∀ z ∈ g a, ∀ z' ∈ g a, z = z') {L : List A} (hL : Lists (pat lo hi c) L) :
    (S.flatMap g).dedup = L.map c := by
  obtain ⟨h1, h2, h3⟩ := hL
  have hv := h.mem
  have ho := h.order hS hg
  have hm : (L.map c).Pairwise fun z z' => z ≠ z' ∧ ∃ i', lo i' < hi i' ∧ z' = c i' ∧ ∀ i, lo i < hi i → z = c i → hi i < hi i' := by
    rw [List.pairwise_map]
    refine h3.imp fun {a b} ⟨h4, b', h5, h6, h7⟩ => ⟨fun h => h4 ((same_iff _ _).2 h), b', h5, ((same_iff _ _).1 h6).symm,
      fun i hi hc => h7 i hi ((same_iff _ _).2 hc.symm)⟩
  have hp : (S.flatMap g).dedup.Perm (L.map c) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (hm.imp fun h => h.1)).2 fun z => ?_
    rw [hv, List.mem_map]
    constructor
    · rintro ⟨i, h4, rfl⟩
      obtain ⟨b, hb, h5⟩ := h2 i h4
      exact ⟨b, hb, ((same_iff _ _).1 h5).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, h1 a ha, rfl⟩
  refine List.Perm.eq_of_pairwise (fun z z' _ hz' h4 h5 => ?_) ho (hm.imp fun h => h.2) hp
  exfalso
  obtain ⟨i', a1, a2, a3⟩ := h4
  obtain ⟨i, b1, b2, b3⟩ := h5
  have := a3 i b1 b2
  have := b3 i' a1 a2
  omega

/-- **The values settle**: from some size on they are the values of the same arcs in the same order. -/
theorem values_fixed {lo hi c : A → ℕ → ℤ} {S : ℕ → List (ℕ × ℕ)} {g : ℕ → ℕ × ℕ → List ℤ}
    (hp : Fixed fun j => pat (lo · j) (hi · j) (c · j)) (h : ∀ᶠ j in atTop, Arcs (S j) (g j) (lo · j) (hi · j) (c · j))
    (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) (hg : ∀ j a, ∀ z ∈ g j a, ∀ z' ∈ g j a, z = z') :
    ∃ L : List A, ∀ᶠ j in atTop, ((S j).flatMap (g j)).dedup = L.map (c · j) := by
  obtain ⟨t, ht⟩ := hp
  obtain ⟨j₀, h1, h2, h3⟩ := (ht.and (h.and hS)).exists
  obtain ⟨L, hL⟩ := lists_of h2 h3 (hg j₀)
  have h1 : pat (lo · j₀) (hi · j₀) (c · j₀) = t := h1
  rw [h1] at hL
  refine ⟨L, ?_⟩
  filter_upwards [ht, h, hS] with j q1 q2 q3
  exact values_eq q2 q3 (hg j) (q1 ▸ hL)

theorem pat_fixed [Finite A] {lo hi c : A → ℕ → ℤ} (h1 : ∀ a, Sharp fun j => lo a j - hi a j)
    (h2 : ∀ a b, Sharp fun j => c a j - c b j) (h3 : ∀ a b, Sharp fun j => hi a j - hi b j) (h4 : ∀ a, Sharp (c a)) :
    Fixed fun j => pat (lo · j) (hi · j) (c · j) :=
  Fixed.pi fun a => Fixed.pi fun b => (sharp_lt (h1 a)).prod ((sharp_lt (h2 a b)).prod ((sharp_lt (h3 a b)).prod (sharp_sign (h4 a))))

/-- The signature of a settled list. -/
theorem signature_fixed [Finite A] {lo hi c : A → ℕ → ℤ} (hp : Fixed fun j => pat (lo · j) (hi · j) (c · j)) (L : List A) :
    Fixed fun j => (L.map (c · j)).map fun z => (((L.map (c · j)).filter (· < z)).length, Int.sign z) := by
  refine (hp.map fun t => L.map fun a => ((L.filter fun b => decide (t b a).2.1).length, (t a a).2.2.2)).of_eventually
    (.of_forall fun j => ?_)
  simp only [List.map_map, List.filter_map, List.length_map]
  refine List.map_congr_left fun a _ => Prod.ext (congrArg List.length (List.filter_congr fun b _ => decide_eq_decide.2 Iff.rfl)) rfl

/-- **Transports settle**, when the common labels form finitely many arcs with sharp ends and values: on the arc `i` the
number `d` of the source and the number `b` of the consumer satisfy `b = c i + σ d`. -/
theorem transport_fixed [Finite A] {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {lo hi c : A → ℕ → ℤ} {S T : ℕ → List (ℕ × ℕ)}
    (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hT : ∀ᶠ j in atTop, ∀ v b b', (v, b) ∈ T j → (v, b') ∈ T j → b = b')
    (hr : ∀ᶠ j in atTop, ∀ d b : ℤ, (∃ (v d' b' : ℕ), (v, d') ∈ S j ∧ (v, b') ∈ T j ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b) ↔
      ∃ i, lo i j ≤ d ∧ d < hi i j ∧ b = c i j + σ * d)
    (h1 : ∀ i, Sharp fun j => lo i j - hi i j) (h2 : ∀ i k, Sharp fun j => c i j - c k j)
    (h3 : ∀ i k, Sharp fun j => hi i j - hi k j) (h4 : ∀ i, Sharp (c i))
    (h5 : ∀ i k, Sharp fun j => (c i j + 2 * σ * lo i j) - (c k j + 2 * σ * lo k j))
    (h6 : ∀ i, Sharp fun j => c i j + 2 * σ * lo i j) (h7 : ∀ i k, Sharp fun j => lo i j - lo k j) :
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
  have other : (∃ (V : ℕ → List ℤ), (∀ᶠ j in atTop, ((S j).flatMap (g (-σ) j)).dedup = V j) ∧
      (Fixed fun j => (V j).length) ∧ Fixed fun j => (V j).map fun z => (((V j).filter (· < z)).length, Int.sign z)) ∨
      Tendsto (fun j => ((S j).flatMap (g (-σ) j)).dedup.length) atTop atTop := by
    by_cases hb : ∃ i, Tendsto (fun j => lo i j - hi i j) atTop atBot
    · right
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
    · left
      push Not at hb
      have hN : ∀ i, Fixed fun j => (hi i j - lo i j).toNat := fun i => by
        rcases h1 i with h | h | h
        · exact (h.map fun z => (-z).toNat).of_eventually (.of_forall fun j => by simp)
        · exact ⟨0, (h.eventually_ge_atTop 0).mono fun j hj => by show (hi i j - lo i j).toNat = 0; omega⟩
        · exact (hb i h).elim
      choose N hN using hN
      let B := Σ i, Fin (N i)
      have : Finite B := inferInstance
      let lo' : B → ℕ → ℤ := fun q j => lo q.1 j + (q.2 : ℕ)
      let hi'' : B → ℕ → ℤ := fun q j => lo q.1 j + (q.2 : ℕ) + 1
      let c' : B → ℕ → ℤ := fun q j => c q.1 j + 2 * σ * lo q.1 j + 2 * σ * (q.2 : ℕ)
      have hp' : Fixed fun j => pat (lo' · j) (hi'' · j) (c' · j) := by
        refine pat_fixed (fun q => ?_) (fun q r => ?_) (fun q r => ?_) fun q => ?_
        · exact .inl ⟨-1, .of_forall fun j => by simp only [lo', hi'']; ring⟩
        · convert sharp_add_const (h5 q.1 r.1) (2 * σ * (q.2 : ℕ) - 2 * σ * (r.2 : ℕ)) using 2 with j
          simp only [c']; ring
        · convert sharp_add_const (h7 q.1 r.1) ((q.2 : ℕ) - (r.2 : ℕ)) using 2 with j
          simp only [hi'']; ring
        · exact sharp_add_const (h6 q.1) (2 * σ * (q.2 : ℕ))
      obtain ⟨L', hL'⟩ := values_fixed (S := S) (g := g (-σ)) hp' (by
        filter_upwards [hv (-σ), hlo, eventually_all.2 hN] with j q1 q2 q3
        refine ⟨fun d z => (q1 d z).trans ⟨?_, ?_⟩, ?_⟩
        · rintro ⟨i, k1, k2, rfl⟩
          have k3 : (hi i j - lo i j).toNat = N i := q3 i
          refine ⟨⟨i, ⟨(d - lo i j).toNat, by omega⟩⟩, ?_, ?_, ?_⟩
          · simp only [lo']; omega
          · simp only [hi'']; omega
          · have : (((d - lo i j).toNat : ℕ) : ℤ) = d - lo i j := Int.toNat_of_nonneg (by omega)
            simp only [c', this]; ring
        · rintro ⟨⟨i, k, hk⟩, k1, k2, rfl⟩
          have k3 : (hi i j - lo i j).toNat = N i := q3 i
          simp only [lo', hi''] at k1 k2
          refine ⟨i, by omega, by omega, ?_⟩
          have : (d : ℤ) = lo i j + k := by omega
          simp only [c', this]; ring
        · rintro ⟨i, k, hk⟩ -
          have k3 : (hi i j - lo i j).toNat = N i := q3 i
          have := q2 i (by omega)
          simp only [lo']; omega) hS (hg (-σ))
      exact ⟨fun j => L'.map (c' · j), hL', ⟨L'.length, .of_forall fun j => by simp⟩, signature_fixed hp' L'⟩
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
  rcases other with ⟨V, hV1, ⟨n, hn⟩, hV2⟩ | hinf
  · have f1 : ∀ rev, Fixed fun j => (transportValues (S j) (T j) rev).length := by
      intro rev
      rcases hσ with rfl | rfl <;> cases rev
      · exact ⟨L.length, e1.mono fun j hj => by simpa using congrArg List.length hj⟩
      · exact ⟨n, (e2.and (hV1.and hn)).mono fun j hj => (congrArg List.length (hj.1.trans hj.2.1)).trans hj.2.2⟩
      · exact ⟨n, (e2.and (hV1.and hn)).mono fun j hj => (congrArg List.length (hj.1.trans hj.2.1)).trans hj.2.2⟩
      · exact ⟨L.length, e1.mono fun j hj => by simpa using congrArg List.length hj⟩
    have f2 : ∀ rev, Fixed fun j => transportSignature (S j) (T j) rev := by
      intro rev
      have k1 : Fixed fun j => transportSignature (S j) (T j) (decide (σ = -1)) :=
        hsig.of_eventually (e1.mono fun j hj => by rw [hsg, hj])
      have k2 : Fixed fun j => transportSignature (S j) (T j) (decide (σ = 1)) :=
        hV2.of_eventually ((e2.and hV1).mono fun j hj => by rw [hsg, hj.1, hj.2])
      rcases hσ with rfl | rfl <;> cases rev <;> simpa using by first | exact k1 | exact k2
    obtain ⟨r, hr'⟩ : Fixed fun j => transportReversed (S j) (T j) :=
      ((f1 true).prod (f1 false)).map fun q => decide (q.1 < q.2)
    obtain ⟨s, hs⟩ := f2 r
    exact ⟨(r, s), (hr'.and hs).mono fun j ⟨k1, k2⟩ => by
      dsimp only at k1 k2 ⊢
      rw [k1, k2]⟩
  · obtain ⟨s, hs⟩ := hsig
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

end CriticalFK.P1647
