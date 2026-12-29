import CriticalFK.P2115Base
import CriticalFK.P965Moves

/-! P2116: the number of branches of a transport along a filter. `Vals F σ 𝒱 C`: the values b - σ d of the pairs (d, b) of the relation C are given by a finite list of values from 𝒱, each of which occurs or not.
If the coincidences of the values in 𝒱 settle then the number of values settles (`count`), and with the direction of a good sample also the orientation (`Vals.fixed`). -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2116
open I01 P965
open P2115 (Settles)

variable {ι : Type} {F : Filter ι}

/-- One value: when it occurs, the value, when it occurs with a consumer number which is not 0. -/
abbrev Item (ι : Type) := (ι → Prop) × (ι → ℤ) × (ι → Prop)

theorem settles_list {α : Type*} {E : α → ι → Prop} : ∀ L : List α, (∀ a ∈ L, Settles F (E a)) → Settles F fun j => ∃ a ∈ L, E a j
  | [], _ => .inr (.of_forall fun _ => by simp)
  | a :: L, h => ((h a (by simp)).or (settles_list L fun b hb => h b (by simp [hb]))).congr (.of_forall fun j => by simp)

/-- The number of values depends only on the coincidences. -/
theorem card_congr {κ : Type*} {f f' : κ → ℤ} : ∀ S : Finset κ, (∀ a ∈ S, ∀ b ∈ S, f a = f b ↔ f' a = f' b) → (S.image f).card = (S.image f').card := by
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    intro h
    have ih := ih fun b hb c hc => h b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc)
    rw [Finset.image_insert, Finset.image_insert]
    have e : f a ∈ S.image f ↔ f' a ∈ S.image f' := by
      simp only [Finset.mem_image]
      exact exists_congr fun b => and_congr_right fun hb => h b (Finset.mem_insert_of_mem hb) a (Finset.mem_insert_self _ _)
    by_cases h1 : f a ∈ S.image f
    · rw [Finset.insert_eq_of_mem h1, Finset.insert_eq_of_mem (e.1 h1), ih]
    · rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem (mt e.2 h1), ih]

/-- **The number of values settles.** -/
theorem count (Q : List (Item ι)) [F.NeBot] (h1 : ∀ q ∈ Q, Settles F q.1) (h2 : ∀ q ∈ Q, ∀ q' ∈ Q, (∀ᶠ j in F, q.1 j) → (∀ᶠ j in F, q'.1 j) → Settles F fun j => q.2.1 j = q'.2.1 j)
    {l : ι → List ℤ} (hl : ∀ j, (l j).Nodup) (hm : ∀ᶠ j in F, ∀ z, z ∈ l j ↔ ∃ q ∈ Q, q.1 j ∧ z = q.2.1 j) : P2115.Fixed F fun j => (l j).length := by
  let S : Finset (Item ι) := Q.toFinset.filter fun q => ∀ᶠ j in F, q.1 j
  have a1 : ∀ᶠ j in F, ∀ q ∈ Q.toFinset, q.1 j ↔ q ∈ S := (Filter.eventually_all_finset _).2 fun q hq => by
    rcases h1 q (List.mem_toFinset.1 hq) with h | h
    · exact h.mono fun j hj => iff_of_true hj (Finset.mem_filter.2 ⟨hq, h⟩)
    · refine h.mono fun j hj => iff_of_false hj fun h3 => ?_
      obtain ⟨j, h4, h5⟩ := ((Finset.mem_filter.1 h3).2.and h).exists
      exact h5 h4
  have a2 : ∀ q ∈ S, ∀ q' ∈ S, ∃ a : Prop, ∀ᶠ j in F, (q.2.1 j = q'.2.1 j ↔ a) := fun q hq q' hq' => by
    obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hq
    obtain ⟨k3, k4⟩ := Finset.mem_filter.1 hq'
    rcases h2 q (List.mem_toFinset.1 k1) q' (List.mem_toFinset.1 k3) k2 k4 with h | h
    · exact ⟨True, h.mono fun _ h => iff_true_intro h⟩
    · exact ⟨False, h.mono fun _ h => iff_false_intro h⟩
  choose! a ha using a2
  have a3 : ∀ᶠ j in F, ∀ q ∈ S, ∀ q' ∈ S, (q.2.1 j = q'.2.1 j ↔ a q q') :=
    (Filter.eventually_all_finset _).2 fun q hq => (Filter.eventually_all_finset _).2 fun q' hq' => ha q hq q' hq'
  have a4 : ∀ᶠ j in F, (l j).length = (S.image fun q => q.2.1 j).card := by
    filter_upwards [a1, hm] with j b1 b2
    rw [← List.toFinset_card_of_nodup (hl j)]
    congr 1
    ext z
    rw [List.mem_toFinset, b2, Finset.mem_image]
    constructor
    · rintro ⟨q, h3, h4, rfl⟩; exact ⟨q, (b1 q (List.mem_toFinset.2 h3)).1 h4, rfl⟩
    · rintro ⟨q, h3, rfl⟩
      have h4 := (Finset.mem_filter.1 h3).1
      exact ⟨q, List.mem_toFinset.1 h4, (b1 q h4).2 h3, rfl⟩
  obtain ⟨j₀, h3⟩ := a3.exists
  refine ⟨(S.image fun q => q.2.1 j₀).card, ?_⟩
  filter_upwards [a3, a4] with j b1 b2
  rw [b2]
  exact card_congr S fun q hq q' hq' => (b1 q hq q' hq').trans (h3 q hq q' hq').symm

/-- The values of a relation between source numbers d and consumer numbers b. -/
def ValsOf (F : Filter ι) (σ : ℤ) (Q : List (Item ι)) (C : ι → ℤ → ℤ → Prop) : Prop :=
  (∀ q ∈ Q, Settles F q.1 ∧ Settles F q.2.2) ∧
    ∀ᶠ j in F, (∀ z, (∃ d b, C j d b ∧ z = b - σ * d) ↔ ∃ q ∈ Q, q.1 j ∧ z = q.2.1 j) ∧ ((∃ d b, C j d b ∧ b ≠ 0) ↔ ∃ q ∈ Q, q.2.2 j)

def Vals (F : Filter ι) (σ : ℤ) (𝒱 : Set (ι → ℤ)) (C : ι → ℤ → ℤ → Prop) : Prop := ∃ Q, (∀ q ∈ Q, q.2.1 ∈ 𝒱) ∧ ValsOf F σ Q C

variable {σ : ℤ} {𝒱 : Set (ι → ℤ)} {C C' : ι → ℤ → ℤ → Prop}

theorem Vals.congr (h : Vals F σ 𝒱 C) (e : ∀ᶠ j in F, ∀ d b, C' j d b ↔ C j d b) : Vals F σ 𝒱 C' := by
  obtain ⟨Q, h1, h2, h3⟩ := h
  refine ⟨Q, h1, h2, ?_⟩
  filter_upwards [h3, e] with j a b
  simpa only [b] using a

theorem Vals.none (e : ∀ᶠ j in F, ∀ d b, ¬ C j d b) : Vals F σ 𝒱 C :=
  ⟨[], by simp, by simp, e.mono fun j h => ⟨fun z => by simp [h], by simp [h]⟩⟩

theorem Vals.or (h : Vals F σ 𝒱 C) (h' : Vals F σ 𝒱 C') : Vals F σ 𝒱 fun j d b => C j d b ∨ C' j d b := by
  obtain ⟨Q, h1, h2, h3⟩ := h
  obtain ⟨Q', h1', h2', h3'⟩ := h'
  refine ⟨Q ++ Q', fun q hq => (List.mem_append.1 hq).elim (h1 q) (h1' q), fun q hq => (List.mem_append.1 hq).elim (h2 q) (h2' q), ?_⟩
  filter_upwards [h3, h3'] with j a b
  constructor
  · intro z
    simp only [List.mem_append, or_and_right, exists_or]
    rw [a.1, b.1]
  · simp only [List.mem_append, or_and_right, exists_or]
    rw [a.2, b.2]

/-- One value. -/
theorem Vals.one {E N : ι → Prop} {V : ι → ℤ} (h1 : Settles F E) (h2 : Settles F N) (hV : V ∈ 𝒱)
    (h : ∀ᶠ j in F, (∀ d b, C j d b → E j ∧ b - σ * d = V j ∧ (b ≠ 0 → N j)) ∧ (E j → ∃ d b, C j d b) ∧ (N j → ∃ d b, C j d b ∧ b ≠ 0)) : Vals F σ 𝒱 C := by
  refine ⟨[(E, V, N)], by simpa using hV, by simpa using ⟨h1, h2⟩, h.mono fun j ⟨a, b, c⟩ => ⟨fun z => ?_, ?_⟩⟩
  · simp only [List.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨d, b, h3, rfl⟩; exact ⟨(a d b h3).1, (a d b h3).2.1⟩
    · rintro ⟨h3, rfl⟩
      obtain ⟨d, b, h4⟩ := b h3
      exact ⟨d, b, h4, (a d b h4).2.1.symm⟩
  · simp only [List.mem_singleton, exists_eq_left]
    exact ⟨fun ⟨d, b, h3, h4⟩ => (a d b h3).2.2 h4, c⟩

/-- Finitely many. -/
theorem Vals.gather {α : Type*} {R : α → ι → ℤ → ℤ → Prop} : ∀ A : List α, (∀ a ∈ A, Vals F σ 𝒱 (R a)) → Vals F σ 𝒱 fun j d b => ∃ a ∈ A, R a j d b
  | [], _ => .none (.of_forall fun _ _ _ => by simp)
  | a :: A, h => ((h a (by simp)).or (Vals.gather A fun b hb => h b (by simp [hb]))).congr (.of_forall fun j d b => by simp)

/-! ### The transport -/

theorem mem_values {S T : List (ℕ × ℕ)} {rev : Bool} {z : ℤ} : z ∈ transportValues S T rev ↔ ∃ (v d b : ℕ), (v, d) ∈ S ∧ (v, b) ∈ T ∧ z = (b : ℤ) - (if rev then -1 else 1) * d := by
  unfold transportValues
  simp only [List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists]
  constructor
  · rintro ⟨v, d, h1, v', b, ⟨h2, rfl⟩, rfl⟩; exact ⟨_, d, b, h1, h2, rfl⟩
  · rintro ⟨v, d, b, h1, h2, rfl⟩; exact ⟨v, d, h1, v, b, ⟨h2, rfl⟩, rfl⟩

theorem values_nodup {S T : List (ℕ × ℕ)} {rev : Bool} : (transportValues S T rev).Nodup := by unfold transportValues; exact List.nodup_dedup _

/-- If all consumer numbers are 0 then both directions have as many values. -/
theorem flat_values {S T : List (ℕ × ℕ)} (h : ∀ v d b, (v, d) ∈ S → (v, b) ∈ T → b = 0) : (transportValues S T true).length = (transportValues S T false).length := by
  rw [← List.toFinset_card_of_nodup values_nodup, ← List.toFinset_card_of_nodup values_nodup, ← Finset.card_image_of_injective _ neg_injective]
  congr 1
  ext z
  simp only [Finset.mem_image, List.mem_toFinset, mem_values]
  constructor
  · rintro ⟨_, ⟨v, d, b, h1, h2, rfl⟩, rfl⟩
    exact ⟨v, d, b, h1, h2, by simp [h v d b h1 h2]⟩
  · rintro ⟨v, d, b, h1, h2, rfl⟩
    exact ⟨_, ⟨v, d, b, h1, h2, rfl⟩, by simp [h v d b h1 h2]⟩

/-- Orientation and number of branches. -/
def carry2 (S T : List (ℕ × ℕ)) : Bool × ℕ := (transportReversed S T, (transportSignature S T (transportReversed S T)).length)

/-- **Orientation and number of branches settle.** -/
theorem ValsOf.fixed [F.NeBot] (hσ : σ = 1 ∨ σ = -1) {Q : List (Item ι)} (h : ValsOf F σ Q C)
    (h2 : ∀ q ∈ Q, ∀ q' ∈ Q, (∀ᶠ j in F, q.1 j) → (∀ᶠ j in F, q'.1 j) → Settles F fun j => q.2.1 j = q'.2.1 j)
    {S T : ι → List (ℕ × ℕ)} (hC : ∀ᶠ j in F, ∀ d b, C j d b ↔ ∃ (v d' b' : ℕ), (v, d') ∈ S j ∧ (v, b') ∈ T j ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b)
    (hD : ∀ᶠ j in F, transportReversed (S j) (T j) = decide (σ = -1) ∨ ∀ d b, C j d b → b = 0) : P2115.Fixed F fun j => carry2 (S j) (T j) := by
  obtain ⟨h1, h3⟩ := h
  have hs : (if decide (σ = -1) = true then (-1 : ℤ) else 1) = σ := by rcases hσ with rfl | rfl <;> simp
  obtain ⟨k, hk⟩ := count (F := F) Q (fun q hq => (h1 q hq).1) h2 (l := fun j => transportValues (S j) (T j) (decide (σ = -1))) (fun j => values_nodup) (by
    filter_upwards [h3, hC] with j a b z
    rw [← a.1, mem_values, hs]
    constructor
    · rintro ⟨v, d, e, k1, k2, rfl⟩; exact ⟨d, e, (b _ _).2 ⟨v, d, e, k1, k2, rfl, rfl⟩, rfl⟩
    · rintro ⟨d, e, k1, rfl⟩
      obtain ⟨v, d, e, k3, k4, rfl, rfl⟩ := (b _ _).1 k1
      exact ⟨v, d, e, k3, k4, rfl⟩)
  have hN : Settles F fun j => ∃ q ∈ Q, q.2.2 j := settles_list Q fun q hq => (h1 q hq).2
  have hr : ∀ j, transportReversed (S j) (T j) = decide ((transportValues (S j) (T j) true).length < (transportValues (S j) (T j) false).length) := fun j => rfl
  rcases hN with hN | hN
  · refine ⟨(decide (σ = -1), k), ?_⟩
    filter_upwards [hN, h3, hD, hk] with j a b c d
    obtain ⟨d', b', k1, k2⟩ := b.2.2 a
    have e := c.resolve_right fun h => k2 (h _ _ k1)
    unfold carry2
    rw [signature_length, e]; exact Prod.ext rfl d
  · refine ⟨(false, k), ?_⟩
    filter_upwards [hN, h3, hC, hk] with j a b c d
    have z : ∀ v d b, (v, d) ∈ S j → (v, b) ∈ T j → b = 0 := fun v d' b' k1 k2 => by
      by_contra k3
      exact a (b.2.1 ⟨d', b', (c _ _).2 ⟨v, d', b', k1, k2, rfl, rfl⟩, by exact_mod_cast k3⟩)
    have e := flat_values z
    have e1 : transportReversed (S j) (T j) = false := by rw [hr, e]; simp
    unfold carry2
    rw [signature_length, e1]
    refine Prod.ext rfl ?_
    rw [← d]
    cases decide (σ = -1)
    · rfl
    · exact e.symm

theorem Vals.fixed [F.NeBot] (hσ : σ = 1 ∨ σ = -1) (h : Vals F σ 𝒱 C) (h2 : ∀ V ∈ 𝒱, ∀ V' ∈ 𝒱, Settles F fun j => V j = V' j)
    {S T : ι → List (ℕ × ℕ)} (hC : ∀ᶠ j in F, ∀ d b, C j d b ↔ ∃ (v d' b' : ℕ), (v, d') ∈ S j ∧ (v, b') ∈ T j ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b)
    (hD : ∀ᶠ j in F, transportReversed (S j) (T j) = decide (σ = -1) ∨ ∀ d b, C j d b → b = 0) : P2115.Fixed F fun j => carry2 (S j) (T j) :=
  let ⟨_, a, b⟩ := h
  b.fixed hσ (fun q hq q' hq' _ _ => h2 _ (a q hq) _ (a q' hq')) hC hD

end CriticalFK.P2116
