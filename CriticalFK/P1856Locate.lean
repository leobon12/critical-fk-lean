import CriticalFK.P1856Defs

/-! P1856: the rules for the disks, for the rings of the large steps, and for the rest, put together. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1856
open I01

/-- A larger property is found by a longer list. -/
theorem located_append {S : Scene} {η : ℝ} {Z : Set ℂ} {Q Q' : ℕ → ℕ → Prop} {Λ Λ' : List Entry}
    (h : S.Located η Z Q Λ) (h' : S.Located η Z Q' Λ') : S.Located η Z (fun i n => Q i n ∨ Q' i n) (Λ ++ Λ') := by
  refine ⟨fun e he b => ?_, fun i n hq hn => ?_⟩
  · rcases List.mem_append.1 he with he | he
    · exact h.1 e he b
    · exact h'.1 e he b
  · rcases hq with hq | hq
    · obtain ⟨e, he, h1⟩ := h.2 i n hq hn
      exact ⟨e, List.mem_append_left _ he, h1⟩
    · obtain ⟨e, he, h1⟩ := h'.2 i n hq hn
      exact ⟨e, List.mem_append_right _ he, h1⟩

theorem located_nil (S : Scene) (η : ℝ) (Z : Set ℂ) : S.Located η Z (fun _ _ => False) [] :=
  ⟨by simp, fun _ _ h => h.elim⟩

theorem located_weaken {S : Scene} {η : ℝ} {Z : Set ℂ} {Q Q' : ℕ → ℕ → Prop} {Λ : List Entry} (h : S.Located η Z Q Λ)
    (hQ : ∀ i n, Q' i n → Q i n) : S.Located η Z Q' Λ := ⟨h.1, fun i n hq => h.2 i n (hQ i n hq)⟩

theorem locates_or {Q Q' : ℕ → Scene → ℕ → ℕ → Prop} (h : Locates Q) (h' : Locates Q') :
    Locates fun k S i n => Q k.unpair.1 S i n ∨ Q' k.unpair.2 S i n := by
  obtain ⟨see, rule, h1, h2, h3, h4⟩ := h
  obtain ⟨see', rule', k1, k2, k3, k4⟩ := h'
  refine ⟨fun n k => see n k.unpair.1 ∩ see' n k.unpair.2, fun n k v => rule n k.unpair.1 v ++ rule' n k.unpair.2 v,
    fun n k => (h1 n _).inter (k1 n _), fun n k => ?_, fun r hr n k σ u => ?_, fun C Z hZ => ⟨?_, fun n k bound => ?_⟩⟩
  · exact (measurable_of_countable fun p : List Entry × List Entry => p.1 ++ p.2).comp ((h2 n _).prodMk (k2 n _))
  · exact and_congr (h3 r hr n _ σ u) (k3 r hr n _ σ u)
  · filter_upwards [(h4 C Z hZ).1, (k4 C Z hZ).1] with s a b hs n
    obtain ⟨i, hi⟩ := a hs n
    obtain ⟨i', hi'⟩ := b hs n
    exact ⟨Nat.pair i i', by simpa using ⟨hi, hi'⟩⟩
  · refine (((h4 C Z hZ).2 n k.unpair.1 bound).mono (fun s hs => ⟨hs.1, hs.2.1⟩) (fun j => subset_rfl)).union
      (((k4 C Z hZ).2 n k.unpair.2 bound).mono (fun s hs => ⟨hs.1, hs.2.2⟩) (fun j => subset_rfl)) |>.mono subset_rfl fun j s hs => ?_
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
    exact hs (located_append hn.1 hn.2)

theorem locates_none : Locates fun _ _ _ _ => False :=
  ⟨fun _ _ => univ, fun _ _ _ => [], fun _ _ => .univ, fun _ _ => measurable_const, fun _ _ _ _ _ _ => Iff.rfl, fun _ _ _ =>
    ⟨Eventually.of_forall fun _ _ _ => ⟨0, trivial⟩, fun _ _ _ => (P595.secure_empty _).mono subset_rfl fun _ _ hs =>
      (hs (located_nil _ _ _)).elim⟩⟩

/-- The first N of countably many properties. -/
theorem locates_first {Q : ℕ → Scene → ℕ → ℕ → Prop} (h : ∀ e, Locates fun _ => Q e) (N : ℕ) :
    Locates fun _ S i n => ∃ e < N, Q e S i n := by
  induction N with
  | zero => simpa using locates_none
  | succ N ih =>
    have h1 := locates_or ih (h N)
    have h2 : (fun (_ : ℕ) (S : Scene) i n => ∃ e < N + 1, Q e S i n) =
        fun _ S i n => (∃ e < N, Q e S i n) ∨ Q N S i n := by
      funext _ S i n
      refine propext ⟨fun ⟨e, he, hq⟩ => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
        · exact Or.inl ⟨e, he, hq⟩
        · exact Or.inr hq
      · rintro (⟨e, he, hq⟩ | hq)
        · exact ⟨e, by omega, hq⟩
        · exact ⟨N, by omega, hq⟩
    rw [h2]
    exact h1

/-- The hint may choose the property. -/
theorem locates_choice {Q : ℕ → Scene → ℕ → ℕ → Prop} (h : ∀ m, Locates fun _ => Q m) (N : ℕ → ℕ)
    {P : ℕ → Scene → ℕ → ℕ → Prop} (hP : Locates P) : Locates fun k S i n => P k.unpair.1 S i n ∨ Q (N k.unpair.1) S i n := by
  obtain ⟨see, rule, h1, h2, h3, h4⟩ := hP
  choose see' rule' k1 k2 k3 k4 using h
  refine ⟨fun n k => see n k.unpair.1 ∩ see' (N k.unpair.1) n k.unpair.2,
    fun n k v => rule n k.unpair.1 v ++ rule' (N k.unpair.1) n k.unpair.2 v,
    fun n k => (h1 n _).inter (k1 _ n _), fun n k => ?_, fun r hr n k σ u => ?_, fun C Z hZ => ⟨?_, fun n k bound => ?_⟩⟩
  · exact (measurable_of_countable fun p : List Entry × List Entry => p.1 ++ p.2).comp ((h2 n _).prodMk (k2 _ n _))
  · exact and_congr (h3 r hr n _ σ u) (k3 _ r hr n _ σ u)
  · filter_upwards [(h4 C Z hZ).1, ae_all_iff.2 fun m => (k4 m C Z hZ).1] with s a b hs n
    obtain ⟨i, hi⟩ := a hs n
    obtain ⟨i', hi'⟩ := b (N i) hs n
    exact ⟨Nat.pair i i', by simpa using ⟨hi, hi'⟩⟩
  · refine (((h4 C Z hZ).2 n k.unpair.1 bound).mono (fun s hs => ⟨hs.1, hs.2.1⟩) (fun j => subset_rfl)).union
      (((k4 _ C Z hZ).2 n k.unpair.2 bound).mono (fun s hs => ⟨hs.1, hs.2.2⟩) (fun j => subset_rfl)) |>.mono subset_rfl fun j s hs => ?_
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
    exact hs (located_append hn.1 hn.2)

theorem locates_weaken {Q Q' : ℕ → Scene → ℕ → ℕ → Prop} (h : Locates Q) (hQ : ∀ k S i n, Q' k S i n → Q k S i n) : Locates Q' := by
  obtain ⟨see, rule, h1, h2, h3, h4⟩ := h
  refine ⟨see, rule, h1, h2, h3, fun C Z hZ => ⟨(h4 C Z hZ).1, fun n k bound => ((h4 C Z hZ).2 n k bound).mono subset_rfl fun j s hs hl => ?_⟩⟩
  exact hs (located_weaken hl fun i n => hQ k _ i n)

/-- All places of the block can be found. -/
theorem locates_all (h1 : ∀ e, Locates fun _ => InDisk e) (h2 : ∃ N : ℕ → ℕ, Locates fun h S i n =>
    ∀ e < N h, ¬ InDisk e S i n ∧ ¬ OnRing e S i n) (h3 : ∀ e, Locates fun _ => OnRing e) : Locates fun _ _ _ _ => True := by
  obtain ⟨N, h2⟩ := h2
  have a := fun m => locates_weaken (locates_or (locates_first h1 m) (locates_first h3 m))
    (Q' := fun _ S i n => ∃ e < m, InDisk e S i n ∨ OnRing e S i n) (by
      rintro k S i n ⟨e, he, h | h⟩
      · exact Or.inl ⟨e, he, h⟩
      · exact Or.inr ⟨e, he, h⟩)
  refine locates_weaken (locates_choice (Q := fun m S i n => ∃ e < m, InDisk e S i n ∨ OnRing e S i n) a N h2) fun k S i n _ => ?_
  by_cases h : ∃ e < N k.unpair.1, InDisk e S i n ∨ OnRing e S i n
  · exact Or.inr h
  · push Not at h
    exact Or.inl h

end CriticalFK.P1856
