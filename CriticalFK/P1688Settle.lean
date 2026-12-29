import CriticalFK.P1688Lists

/-! P1688: the places which a mark has to avoid are, from some size on, the values of finitely many sequences which converge in the unit of the
scale (`places`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1688
open I01 S08 S03 P799 P965 P1645 P872 P865 P1514 P1647 P1648

/-- The truth of `q` settles. -/
def Dec (q : ℕ → Prop) : Prop := (∀ᶠ j in atTop, q j) ∨ ∀ᶠ j in atTop, ¬ q j

variable {q q' : ℕ → Prop}

theorem Dec.not (h : Dec q) : Dec fun j => ¬ q j := h.elim (fun h => .inr (h.mono fun _ h => not_not.2 h)) .inl

theorem Dec.and (h : Dec q) (h' : Dec q') : Dec fun j => q j ∧ q' j := by
  rcases h with h | h
  · rcases h' with h' | h'
    · exact .inl (h.and h')
    · exact .inr (h'.mono fun _ h => fun k => h k.2)
  · exact .inr (h.mono fun _ h => fun k => h k.1)

theorem Dec.or (h : Dec q) (h' : Dec q') : Dec fun j => q j ∨ q' j := by
  rcases h with h | h
  · exact .inl (h.mono fun _ h => .inl h)
  · rcases h' with h' | h'
    · exact .inl (h'.mono fun _ h => .inr h)
    · exact .inr ((h.and h').mono fun _ h => fun k => k.elim h.1 h.2)

theorem Dec.congr (h : Dec q) (e : ∀ᶠ j in atTop, (q j ↔ q' j)) : Dec q' :=
  h.imp (fun h => (h.and e).mono fun _ h => h.2.1 h.1) fun h => (h.and e).mono fun _ h k => h.1 (h.2.2 k)

theorem Dec.iff (h : Dec q) (h' : Dec q') : Dec fun j => (q j ↔ q' j) :=
  ((h.not.or h').and (h'.not.or h)).congr (.of_forall fun j => by tauto)

theorem Dec.ex {A : Type*} (L : List A) {R : A → ℕ → Prop} (h : ∀ a ∈ L, Dec (R a)) : Dec fun j => ∃ a ∈ L, R a j := by
  induction L with
  | nil => exact .inr (.of_forall fun j => by simp)
  | cons a L ih =>
    refine ((h a List.mem_cons_self).or (ih fun b hb => h b (List.mem_cons_of_mem _ hb))).congr (.of_forall fun j => ?_)
    simp

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {b : S12.Address} {h : ℕ}

/-- The pieces at the size `j`. -/
abbrev pcs (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (j : ℕ) := finiteMosaicPieces (p.finite j ω) (p.scale j) h m

/-- One list changes on the rim just before the place `k`. -/
def Turn (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (b : S12.Address) (i κ j k : ℕ) : Prop :=
  ¬ ((rimOf (p.finite j ω) b)[k-1]?.getD 0 ∈ slotsOf (pcs p ω h m j) i κ ↔ (rimOf (p.finite j ω) b)[k]?.getD 0 ∈ slotsOf (pcs p ω h m j) i κ)

theorem rim_same (x : PalmSample) (b : S12.Address) : rimOf x b = rimB x b := rfl

/-- The turns of one list are finitely many readings, and whether a reading is a turn settles. -/
theorem turns (E : Env p ω h m) (F : Fed h b) (i κ : ℕ) (hs : Sees h b i κ) :
    ∃ Y : List (ℕ → ℤ), (∀ y ∈ Y, KK p ω h m b y) ∧
      (∀ᶠ j in atTop, ∀ k : ℕ, 0 < k → k < (rimOf (p.finite j ω) b).length → Turn p ω h m b i κ j k → ∃ y ∈ Y, y j = k) ∧
      ∀ y, KK p ω h m b y → (∀ᶠ j in atTop, 0 < y j ∧ y j < (rimOf (p.finite j ω) b).length) → Dec fun j => Turn p ω h m b i κ j (y j).toNat := by
  obtain ⟨S, R, hS⟩ := arcs E F hs
  have C := cls E.set b
  obtain ⟨τ, hτ, L, hL, hA⟩ := R.rim
  have key : ∀ᶠ j in atTop, ∀ k : ℕ, k < (rimOf (p.finite j ω) b).length →
      ((rimOf (p.finite j ω) b)[k]?.getD 0 ∈ slotsOf (pcs p ω h m j) i κ ↔ ∃ a ∈ L, a.1 j ≤ k ∧ (k : ℤ) < a.2.1 j) := by
    filter_upwards [hS, hA, trace_pos E (named_of_occurs F.occurs)] with j h1 h2 ⟨c, h3, h4⟩ k hk
    rw [← h1]
    rw [rim_same, rimB_eq h3] at hk ⊢
    rw [List.getElem?_eq_getElem hk, Option.getD_some]
    constructor
    · intro hm
      obtain ⟨⟨v, d⟩, h5, h6⟩ := List.mem_map.1 hm
      obtain ⟨a, ha, a1, a2, -⟩ := (h2 k d).1 ⟨c, h3, k, v, d, rfl, rfl, by rw [List.getElem?_eq_getElem hk]; exact congrArg some h6.symm, h5⟩
      exact ⟨a, ha, a1, a2⟩
    · rintro ⟨a, ha, a1, a2⟩
      obtain ⟨c', h5, q, v, e, h6, -, h7, h8⟩ := (h2 k (a.2.2 j + τ * k)).2 ⟨a, ha, a1, a2, rfl⟩
      cases h3.symm.trans h5
      obtain rfl : q = k := by exact_mod_cast h6
      rw [List.getElem?_eq_getElem hk] at h7
      cases h7
      exact List.mem_map.2 ⟨_, h8, rfl⟩
  have turn : ∀ᶠ j in atTop, ∀ k : ℕ, 0 < k → k < (rimOf (p.finite j ω) b).length → (Turn p ω h m b i κ j k ↔
      ¬ ((∃ a ∈ L, a.1 j ≤ (k : ℤ) - 1 ∧ (k : ℤ) - 1 < a.2.1 j) ↔ ∃ a ∈ L, a.1 j ≤ k ∧ (k : ℤ) < a.2.1 j)) := by
    filter_upwards [key] with j h1 k h2 h3
    unfold Turn
    rw [h1 k h3, h1 (k - 1) (by omega), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  refine ⟨L.map (fun a => a.1) ++ L.map (fun a => a.2.1), ?_, ?_, fun y hy hr => ?_⟩
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy; exact (hL a ha).1
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy; exact (hL a ha).2.1
  · filter_upwards [turn] with j h1 k h2 h3 h4
    rw [h1 k h2 h3] at h4
    by_contra hn
    push Not at hn
    refine h4 (exists_congr fun a => and_congr_right fun ha => ?_)
    have h5 := hn a.1 (List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩))
    have h6 := hn a.2.1 (List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩))
    omega
  · have le : ∀ {y y'}, KK p ω h m b y → KK p ω h m b y' → Dec fun j => y j ≤ y' j := fun h1 h2 =>
      (C.le h1 h2).imp id fun h => h.mono fun j hj => not_le.2 hj
    have one : ∀ {y}, KK p ω h m b y → Dec fun j => ∃ a ∈ L, a.1 j ≤ y j ∧ y j < a.2.1 j := fun hy =>
      Dec.ex L fun a ha => (le (hL a ha).1 hy).and ((le (hL a ha).2.1 hy).not.congr (.of_forall fun j => not_le))
    refine ((one (C.sub hy (C.const 1))).iff (one hy)).not.congr ?_
    filter_upwards [turn, hr] with j h1 h2
    have e : ((y j).toNat : ℤ) = y j := Int.toNat_of_nonneg h2.1.le
    rw [h1 _ (by omega) (by omega), e]

/-- **The breaks are finitely many readings.** -/
theorem breaks_list (E : Env p ω h m) (F : Fed h b) : ∃ Y : List (ℕ → ℤ),
    (∀ y ∈ Y, KK p ω h m b y ∧ ∀ᶠ j in atTop, ∃ k ∈ breaks (pcs p ω h m j) h b, (k : ℤ) = y j) ∧
      ∀ᶠ j in atTop, ∀ k ∈ breaks (pcs p ω h m j) h b, ∃ y ∈ Y, y j = k := by
  have C := cls E.set b
  have hh : Here p ω b := (trace_pos E (named_of_occurs F.occurs)).mono fun j ⟨c, h1, _⟩ => ⟨c, h1⟩
  have hR : KK p ω h m b fun j => ((rimOf (p.finite j ω) b).length : ℤ) := by
    refine C.congr (seen_rim E.set hh) (hh.mono fun j ⟨c, h1⟩ => ?_)
    rw [rimLen_eq h1, ← P656.boundary_length, rim_same, rimB_eq h1]
  have T : ∀ i κ, ∃ Y : List (ℕ → ℤ), Sees h b i κ → (∀ y ∈ Y, KK p ω h m b y) ∧
      (∀ᶠ j in atTop, ∀ k : ℕ, 0 < k → k < (rimOf (p.finite j ω) b).length → Turn p ω h m b i κ j k → ∃ y ∈ Y, y j = k) ∧
      ∀ y, KK p ω h m b y → (∀ᶠ j in atTop, 0 < y j ∧ y j < (rimOf (p.finite j ω) b).length) → Dec fun j => Turn p ω h m b i κ j (y j).toNat := by
    intro i κ
    by_cases hs : Sees h b i κ
    · obtain ⟨Y, H⟩ := turns E F i κ hs; exact ⟨Y, fun _ => H⟩
    · exact ⟨[], fun h => (hs h).elim⟩
  choose Y hY using T
  -- all candidates
  let Z : List (ℕ → ℤ) := (fun _ => 0) :: (fun j => ((rimOf (p.finite j ω) b).length : ℤ)) ::
    ((List.range (mosaicRequests h).length).flatMap fun i => (List.range 7).flatMap fun κ => if Sees h b i κ then Y i κ else [])
  have hZ : ∀ y ∈ Z, KK p ω h m b y := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact C.const 0
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hR
    obtain ⟨i, -, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨κ, -, hy⟩ := List.mem_flatMap.1 hy
    split_ifs at hy with hs
    · exact (hY i κ hs).1 y hy
    · simp at hy
  have brk : ∀ (j k : ℕ), k ∈ breaks (pcs p ω h m j) h b ↔ k ≤ (rimOf (p.finite j ω) b).length ∧ (k = 0 ∨ k = (rimOf (p.finite j ω) b).length ∨
      ∃ i ∈ List.range (mosaicRequests h).length, ∃ κ ∈ List.range 7, Sees h b i κ ∧ Turn p ω h m b i κ j k) := by
    intro j k
    unfold breaks Turn
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_range, Nat.lt_succ_iff]
  have cover : ∀ᶠ j in atTop, ∀ k ∈ breaks (pcs p ω h m j) h b, ∃ y ∈ Z, y j = k := by
    have : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (mosaicRequests h).length, ∀ κ ∈ Finset.range 7, Sees h b i κ → ∀ k : ℕ, 0 < k →
        k < (rimOf (p.finite j ω) b).length → Turn p ω h m b i κ j k → ∃ y ∈ Y i κ, y j = k := by
      refine (Finset.eventually_all _).2 fun i _ => (Finset.eventually_all _).2 fun κ _ => ?_
      by_cases hs : Sees h b i κ
      · exact (hY i κ hs).2.1.mono fun j hj _ => hj
      · exact .of_forall fun j h => (hs h).elim
    filter_upwards [this] with j h1 k hk
    obtain ⟨h2, h3⟩ := (brk j k).1 hk
    by_cases h4 : k = 0
    · exact ⟨_, List.mem_cons_self, by rw [h4]; rfl⟩
    by_cases h5 : k = (rimOf (p.finite j ω) b).length
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [h5]⟩
    obtain ⟨i, hi, κ, hκ, hs, ht⟩ := (h3.resolve_left h4).resolve_left h5
    obtain ⟨y, hy, hyk⟩ := h1 i (Finset.mem_range.2 (List.mem_range.1 hi)) κ (Finset.mem_range.2 (List.mem_range.1 hκ)) hs k (by omega) (by omega) ht
    refine ⟨y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, hi, List.mem_flatMap.2 ⟨κ, hκ, ?_⟩⟩)), hyk⟩
    rw [ite_eq_left hs]; exact hy
  -- being a break settles
  have dec : ∀ y, KK p ω h m b y → Dec fun j => ∃ k ∈ breaks (pcs p ω h m j) h b, (k : ℤ) = y j := by
    intro y hy
    have eq : ∀ {y'}, KK p ω h m b y' → (∀ᶠ j in atTop, y j < y' j) ∨ (∀ᶠ j in atTop, y j = y' j) ∨ ∀ᶠ j in atTop, y' j < y j := by
      intro y' hy'
      rcases C.le hy hy' with h1 | h1
      · rcases C.le hy' hy with h2 | h2
        · exact .inr (.inl ((h1.and h2).mono fun j h => le_antisymm h.1 h.2))
        · exact .inl h2
      · exact .inr (.inr h1)
    rcases eq (C.const 0) with h1 | h1 | h1
    · exact .inr (h1.mono fun j h ⟨k, _, h2⟩ => by omega)
    · exact .inl (h1.mono fun j h => ⟨0, (brk j 0).2 ⟨Nat.zero_le _, .inl rfl⟩, by rw [h]; rfl⟩)
    rcases eq hR with h2 | h2 | h2
    rotate_left
    · exact .inl (h2.mono fun j h => ⟨_, (brk j _).2 ⟨le_rfl, .inr (.inl rfl)⟩, h.symm⟩)
    · refine .inr (h2.mono fun j h ⟨k, h3, h4⟩ => ?_)
      have := ((brk j k).1 h3).1
      omega
    have h3 := h1.and h2
    have d : Dec fun j => ∃ i ∈ List.range (mosaicRequests h).length, ∃ κ ∈ List.range 7, Sees h b i κ ∧ Turn p ω h m b i κ j (y j).toNat :=
      .ex _ fun i _ => .ex _ fun κ _ => by
        by_cases hs : Sees h b i κ
        · exact ((hY i κ hs).2.2 y hy h3).congr (.of_forall fun j => by simp [hs])
        · exact .inr (.of_forall fun j h => hs h.1)
    refine d.congr (h3.mono fun j ⟨h4, h5⟩ => ?_)
    have e : ((y j).toNat : ℤ) = y j := Int.toNat_of_nonneg h4.le
    constructor
    · exact fun h => ⟨_, (brk j _).2 ⟨by omega, .inr (.inr h)⟩, e⟩
    · rintro ⟨k, h6, h7⟩
      have : k = (y j).toNat := by omega
      subst this
      exact (((brk j _).1 h6).2.resolve_left (by omega)).resolve_left (by omega)
  refine ⟨Z.filter fun y => ∀ᶠ j in atTop, ∃ k ∈ breaks (pcs p ω h m j) h b, (k : ℤ) = y j, fun y hy => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
    exact ⟨hZ y h1, of_decide_eq_true h2⟩
  · have bad : ∀ᶠ j in atTop, ∀ y ∈ Z.toFinset, ¬ (∀ᶠ j in atTop, ∃ k ∈ breaks (pcs p ω h m j) h b, (k : ℤ) = y j) →
        ¬ ∃ k ∈ breaks (pcs p ω h m j) h b, (k : ℤ) = y j := by
      refine (Finset.eventually_all _).2 fun y hy => ?_
      rcases dec y (hZ y (List.mem_toFinset.1 hy)) with h1 | h1
      · exact .of_forall fun j h => (h h1).elim
      · exact h1.mono fun j h _ => h
    filter_upwards [cover, bad] with j h1 h2 k hk
    obtain ⟨y, hy, hyk⟩ := h1 k hk
    refine ⟨y, List.mem_filter.2 ⟨hy, decide_eq_true ?_⟩, hyk⟩
    by_contra hn
    exact h2 y (List.mem_toFinset.2 hy) hn ⟨k, hk, hyk.symm⟩

end CriticalFK.P1688
