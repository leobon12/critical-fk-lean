import CriticalFK.P865Birth

/-! P865: in a schedule in normal form every disk has ONE source, on all realizations of the code. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P865
open I01 S03 P873 P872

/-- A member of a finite set is known from the number of the smaller ones. -/
theorem place_unique {T : Finset ℕ} {φ : ℕ → ℕ} (hφ : InjOn φ T) {j j' : ℕ} (hj : j ∈ T) (hj' : j' ∈ T)
    (h : (T.filter fun i => φ i < φ j).card = (T.filter fun i => φ i < φ j').card) : j = j' := by
  have key : ∀ a ∈ T, ∀ b, φ a < φ b → (T.filter fun i => φ i < φ a).card < (T.filter fun i => φ i < φ b).card := by
    intro a ha b hab
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.mpr ⟨a, ?_, ?_⟩)
    · have := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨this.1, this.2.trans hab⟩
    · exact Finset.mem_filter.mpr ⟨ha, hab⟩
    · simp
  rcases lt_trichotomy (φ j) (φ j') with h1 | h1 | h1
  · have := key j hj j' h1; omega
  · exact hφ hj hj' h1
  · have := key j' hj' j h1; omega

theorem child_cases (a : S12.Address) : a = [] ∨ a = [0] ∨ ∃ n s, a = child n s := by
  rcases List.eq_nil_or_concat a with h | ⟨l, s, rfl⟩
  · exact .inl h
  · rcases l with _ | ⟨b, l⟩
    · rcases s with _ | s
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨[], s, by simp [child]⟩)
    · exact .inr (.inr ⟨b :: l, s, by simp [child]⟩)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {q : MosaicRequests}

/-- The jump at a step: a bridge request for a bridge, a ring slice for a face. -/
theorem jump_kind (A : Adm x P q m) {n j r} (hj : q[j]? = some r) (hr : r.isJump = true) (hn : r.address = n)
    {e : PeelEvent (ST1.representative x.2.1.1.1)} (he : (mosaicTrace x n)[firstAt x P m q j]? = some e) :
    (∃ s k, e.step = .bridge s k) ∧ isBridge r = true ∧ isRing r = false ∨
    (∃ s runs, e.step = .face s runs) ∧ isBridge r = false ∧ isRing r = true := by
  subst hn
  rw [firstAt_eq hj] at he
  cases hb : isRing r with
  | true =>
    obtain ⟨c, e', z, side, runs, -, he', -, -, -, hs, -⟩ := ring_read hb (A.valid j r hj)
    obtain rfl := Option.some.inj (he.symm.trans he')
    exact .inr ⟨⟨_, _, hs⟩, by cases r <;> simp_all [isRing, isBridge], rfl⟩
  | false =>
    cases r with
    | bridge a ε =>
      obtain ⟨e', s, k, -, hs, -, he'⟩ := bridge_kind (A.valid j _ hj)
      obtain rfl := Option.some.inj (he.symm.trans he')
      exact .inl ⟨⟨_, _, hs⟩, rfl, rfl⟩
    | _ => simp_all [isRing, MosaicRequest.isJump]

/-- The designated bridges of a chain. -/
def bridgesOf (q : MosaicRequests) (J : List ℕ) : Finset ℕ :=
  (J.filter fun i => (q[i]?.map isBridge).getD false).toFinset

theorem first_inj {S J a t} (A : Fine x P q m) (h : Chained q a t S J) :
    InjOn (firstAt x P m q) {j | j ∈ J} ∧ InjOn (J.idxOf ·) {j | j ∈ J} ∧ J.Nodup ∧
      ∀ i ∈ J, ∀ j ∈ J, firstAt x P m q j < firstAt x P m q i ↔ J.idxOf i < J.idxOf j := by
  have hp := (chain_ledger A h).2.2.2.1
  rw [List.pairwise_map] at hp
  have hnd : J.Nodup := hp.imp fun h1 h2 => by subst h2; exact lt_irrefl _ h1
  have key : ∀ i ∈ J, ∀ j ∈ J, J.idxOf i < J.idxOf j → firstAt x P m q j < firstAt x P m q i := by
    intro i hi j hj hij
    have h1 := List.idxOf_lt_length_iff.mpr hi
    have h2 := List.idxOf_lt_length_iff.mpr hj
    have := List.pairwise_iff_getElem.mp hp _ _ h1 h2 hij
    rwa [List.getElem_idxOf, List.getElem_idxOf] at this
  have hinj : ∀ i ∈ J, ∀ j ∈ J, J.idxOf i = J.idxOf j → i = j := fun i hi j hj h => by
    exact (List.idxOf_inj hi).mp h
  refine ⟨fun i hi j hj h => ?_, fun i hi j hj h => hinj i hi j hj h, hnd, fun i hi j hj => ⟨fun h => ?_, key i hi j hj⟩⟩
  · rcases lt_trichotomy (J.idxOf i) (J.idxOf j) with h1 | h1 | h1
    · have := key i hi j hj h1; omega
    · exact hinj i hi j hj h1
    · have := key j hj i hi h1; omega
  · by_contra hn
    rcases Nat.lt_or_ge (J.idxOf j) (J.idxOf i) with h1 | h1
    · have := key j hj i hi h1; omega
    · have := hinj i hi j hj (by omega); subst this; omega

/-- **The place of a bridge child among the designated bridges** is read off from its rank. -/
theorem bridge_place (A : Adm x P q m) {n : S12.Address} {S J} (hS : Served q n S J) {κ : ℚ} {ranks : Finset ℕ}
    (hc : ranks.card = (bridgesOf q J).card)
    (ht : ∀ ρ ∈ ranks, ∃ (i : ℕ) (t : MosaicTime), q[i]? = some (MosaicRequest.terminal (child n (kid false κ ρ)) t))
    {ρ : ℕ} (hρ : ρ ∈ ranks) {d} (hd : mosaicCaller x (child n (kid false κ ρ)) = some d) :
    ∃ j ∈ bridgesOf q J, (∃ e : PeelEvent (ST1.representative x.2.1.1.1),
        (mosaicTrace x n)[firstAt x P m q j]? = some e ∧ d.disk = e.child) ∧
      ((bridgesOf q J).filter fun i => J.idxOf i < J.idxOf j).card = (ranks.filter fun ρ' => ρ < ρ').card := by
  obtain ⟨i0, t0, hi0, hch⟩ := id hS
  obtain ⟨finj, -, -, ford⟩ := first_inj A.toFine hch
  have hJ := (chain_ledger A.toFine hch).2.2.2.2.1
  have hB : ∀ j ∈ bridgesOf q J, j ∈ J := fun j hj => (List.mem_filter.mp (List.mem_toFinset.mp hj)).1
  have step : ∀ ρ ∈ ranks, ∃ j ∈ bridgesOf q J,
      (mosaicJumpIndices x n (palmBlue x) κ false)[ρ]? = some (firstAt x P m q j) ∧
      ∀ d, mosaicCaller x (child n (kid false κ ρ)) = some d → ∃ e : PeelEvent (ST1.representative x.2.1.1.1),
        (mosaicTrace x n)[firstAt x P m q j]? = some e ∧ d.disk = e.child := by
    intro ρ hρ
    obtain ⟨i, t, hi⟩ := ht ρ hρ
    obtain ⟨d, hd, -⟩ := A.darts hi
    obtain ⟨f, κ', r, l, e, h0, hr, he, hde, hk⟩ := child_data hd
    have h0' : (f, κ', r) = (false, κ, ρ) := Option.some.inj (h0.symm.trans (Encodable.encodek (false, κ, ρ)))
    obtain ⟨rfl, rfl, rfl⟩ : f = false ∧ κ' = κ ∧ r = ρ := by simpa using h0'
    obtain ⟨c, hc, -⟩ := under_some (.single ⟨_, rfl⟩) hd
    obtain ⟨j, hj, hjl⟩ := birth_step A hi hS (l := l) (by
      rw [nameDarts_eq hd, hde]; exact child_at hc he)
    subst hjl
    obtain ⟨r', hr', hju, ha⟩ := hJ j hj
    refine ⟨j, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hj, ?_⟩), hr, fun d' hd' => ?_⟩
    · rcases jump_kind A hr' hju ha he with ⟨-, h, -⟩ | ⟨⟨s, runs, h⟩, -⟩
      · simp [hr', h]
      · rw [h] at hk; cases hk
    · obtain rfl := Option.some.inj (hd.symm.trans hd')
      exact ⟨e, he, hde⟩
  choose! g hg1 hg2 hg3 using step
  have hsort : ∀ ρ ∈ ranks, ∀ ρ' ∈ ranks, ρ < ρ' → firstAt x P m q (g ρ) < firstAt x P m q (g ρ') := by
    intro ρ h ρ' h' hlt
    obtain ⟨a1, a2⟩ := List.getElem?_eq_some_iff.mp (hg2 ρ h)
    obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.mp (hg2 ρ' h')
    have hs : (mosaicJumpIndices x n (palmBlue x) κ false).Pairwise (· < ·) :=
      List.Pairwise.filter _ List.pairwise_lt_range
    rw [← a2, ← b2]
    exact List.pairwise_iff_getElem.mp hs _ _ a1 b1 hlt
  have ginj : InjOn g ranks := by
    intro ρ h ρ' h' hgg
    rcases lt_trichotomy ρ ρ' with h1 | h1 | h1
    · have := hsort ρ h ρ' h' h1; rw [hgg] at this; omega
    · exact h1
    · have := hsort ρ' h' ρ h h1; rw [hgg] at this; omega
  have himg : ranks.image g = bridgesOf q J := by
    refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · obtain ⟨ρ, h, rfl⟩ := Finset.mem_image.mp hj; exact hg1 ρ h
    · rw [Finset.card_image_of_injOn ginj, hc]
  refine ⟨g ρ, hg1 ρ hρ, hg3 ρ hρ d hd, ?_⟩
  rw [← Finset.card_image_of_injOn (s := ranks.filter fun ρ' => ρ < ρ') (f := g)
    (ginj.mono fun a ha => (Finset.mem_filter.mp ha).1)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hj, hlt⟩
    have hj' := hj
    rw [← himg] at hj'
    obtain ⟨ρ', h', rfl⟩ := Finset.mem_image.mp hj'
    have h1 := (ford _ (hB _ hj) _ (hB _ (hg1 ρ hρ))).mpr hlt
    refine ⟨ρ', ⟨h', ?_⟩, rfl⟩
    by_contra hn
    rcases Nat.lt_or_ge ρ' ρ with h2 | h2
    · have := hsort ρ' h' ρ hρ h2; omega
    · obtain rfl : ρ = ρ' := by omega
      omega
  · rintro ⟨ρ', ⟨h', h2⟩, rfl⟩
    exact ⟨hg1 _ h', (ford _ (hB _ (hg1 _ h')) _ (hB _ (hg1 ρ hρ))).mp (hsort ρ hρ ρ' h' h2)⟩

end CriticalFK.P865
