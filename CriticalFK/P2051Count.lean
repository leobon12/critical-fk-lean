import CriticalFK.P2051Fill

/-! P2051: counting. `few`: two candidates with the typical properties of the actual scene are glued alike at all but few places. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2051
open I01 P1856

/-! ### Numbers of elements -/
section count
variable {α β : Type}

def cnt (s : Set α) : ℝ≥0∞ := (s.encard : ℝ≥0∞)

theorem cnt_mono {s t : Set α} (h : s ⊆ t) : cnt s ≤ cnt t := by
  unfold cnt; exact_mod_cast encard_le_encard h
theorem cnt_union (s t : Set α) : cnt (s ∪ t) ≤ cnt s + cnt t := by
  unfold cnt; exact_mod_cast encard_union_le s t
theorem cnt_nat {s : Set α} {n : ℕ} (h : s.encard ≤ n) : cnt s ≤ n := by
  unfold cnt; exact_mod_cast h
theorem cnt_inj {s : Set α} {t : Set β} (f : α → β) (hf : ∀ a ∈ s, f a ∈ t) (hi : InjOn f s) : cnt s ≤ cnt t := by
  unfold cnt; exact_mod_cast encard_le_encard_of_injOn hf hi

theorem cnt_finset {ι : Type} (I : Finset ι) (R : ι → Set α) {K : ℝ≥0∞} (h : ∀ i ∈ I, cnt (R i) ≤ K) : cnt (⋃ i ∈ I, R i) ≤ I.card * K := by
  induction I using Finset.induction_on with
  | empty => simp [cnt]
  | insert i I hi ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi]
    refine (cnt_union _ _).trans ?_
    push_cast
    rw [add_mul, one_mul, add_comm]
    exact add_le_add (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) (h i (Finset.mem_insert_self _ _))

theorem cnt_fibre (T : Set β) (R : β → Set α) {K : ℝ≥0∞} (hK : 1 ≤ K) (h : ∀ b ∈ T, cnt (R b) ≤ K) : cnt (⋃ b ∈ T, R b) ≤ K * cnt T := by
  by_cases hT : T.Finite
  · have h1 := cnt_finset hT.toFinset R (fun b hb => h b (hT.mem_toFinset.1 hb))
    have h2 : cnt T = hT.toFinset.card := by unfold cnt; rw [hT.encard_eq_coe_toFinset_card]; rfl
    rw [h2, mul_comm]
    simpa using h1
  · have : cnt T = ⊤ := by unfold cnt; rw [Set.Infinite.encard_eq hT]; rfl
    rw [this, ENNReal.mul_top (by exact (zero_lt_one.trans_le hK).ne')]
    exact le_top
end count

section
variable {S S' : Scene} {η : ℝ} {Z : Set ℂ} {N : ℕ}

theorem small_slots (F : Facts S N) {δ : ℝ} (k y : ℕ) (l : (ℕ × ℕ) × ℤ × ℤ) :
    cnt {n : ℕ | ∃ a' p', S.Near Z a' ∧ a'.1 = l.1.1 ∧ Rim S a' l.1.2 p' ∧ Small S δ a' ∧ (n : ℤ) = l.2.1 * p' + l.2.2} ≤
      cnt {a | S.Near Z a ∧ ∃ t, S.flag a = some t ∧ (∃ y p, Rim S a y p) ∧ (S.loopSize t : ℝ≥0∞) ≤ ENNReal.ofReal (δ * S.real.scale)} := by
  let P : ℕ → Spot → Prop := fun n a' => ∃ p', S.Near Z a' ∧ a'.1 = l.1.1 ∧ Rim S a' l.1.2 p' ∧ Small S δ a' ∧ (n : ℤ) = l.2.1 * p' + l.2.2
  let f : ℕ → Spot := fun n => if h : ∃ a, P n a then h.choose else (0,0,false)
  have hf {n : ℕ} (h : ∃ a, P n a) : P n (f n) := by simp only [f, dif_pos h]; exact h.choose_spec
  refine cnt_inj f (fun n hn => ?_) fun n hn m hm he => ?_
  · obtain ⟨p, h1, h2, h3, ⟨t, h4, h5⟩, h6⟩ := hf hn
    exact ⟨h1, t, h4, ⟨_, p, h3⟩, h5⟩
  · obtain ⟨p, -, h2, ⟨t, h3, h3'⟩, -, h6⟩ := hf hn
    obtain ⟨p', -, h2', ⟨t', h4, h4'⟩, -, h6'⟩ := hf hm
    rw [← he] at h4 h4'
    obtain rfl := Option.some.inj (h3.symm.trans h4)
    rw [F.portInj _ _ _ _ _ h3' h4'] at h6
    exact_mod_cast h6.trans h6'.symm

theorem bad_slots (F : Facts S N) (G : Cover S N) {δ β ε₁ : ℝ} (hA : LargeRims Z ε₁ δ S) (hC : LinesApart Z ε₁ β S) (k y : ℕ) :
    cnt (BadSlot S Z δ β k y) ≤ (N * N + N) * ENNReal.ofReal (ε₁ * S.real.scale) := by
  have hfin : {l : (ℕ × ℕ) × ℤ × ℤ | Line S k y l.1 l.2.1 l.2.2}.Finite := Set.finite_of_encard_le_coe (G.lines k y)
  let L := hfin.toFinset
  have hL : (L.card : ℝ≥0∞) ≤ N := by
    have h1 := G.lines k y
    rw [hfin.encard_eq_coe_toFinset_card] at h1
    exact_mod_cast h1
  let R1 : (((ℕ × ℕ) × ℤ × ℤ) × ((ℕ × ℕ) × ℤ × ℤ)) → Set ℕ := fun q => if q.1 = q.2 then ∅ else TwoAt S Z β k y q.1 q.2
  let R2 : ((ℕ × ℕ) × ℤ × ℤ) → Set ℕ := fun l =>
    {n : ℕ | ∃ a' p', S.Near Z a' ∧ a'.1 = l.1.1 ∧ Rim S a' l.1.2 p' ∧ Small S δ a' ∧ (n : ℤ) = l.2.1 * p' + l.2.2}
  have h1 : BadSlot S Z δ β k y ⊆ (⋃ q ∈ L ×ˢ L, R1 q) ∪ ⋃ l ∈ L, R2 l := by
    rintro n (⟨l, l', a, b, c, d⟩ | ⟨l, a, b⟩)
    · refine Or.inl (mem_iUnion₂.2 ⟨(l,l'), Finset.mem_product.2 ⟨hfin.mem_toFinset.2 a, hfin.mem_toFinset.2 b⟩, ?_⟩)
      simp only [R1, if_neg c]; exact d
    · exact Or.inr (mem_iUnion₂.2 ⟨l, hfin.mem_toFinset.2 a, b⟩)
  refine (cnt_mono h1).trans ((cnt_union _ _).trans ?_)
  rw [add_mul]
  refine add_le_add ((cnt_finset _ _ fun q hq => ?_).trans (mul_le_mul_left ?_ _)) ((cnt_finset _ _ fun l _ => ?_).trans (mul_le_mul_left hL _))
  · obtain ⟨m1, m2⟩ := Finset.mem_product.1 hq
    simp only [R1]
    split
    · simp [cnt]
    · next h => exact hC k y q.1 q.2 (hfin.mem_toFinset.1 m1) (hfin.mem_toFinset.1 m2) h
  · rw [Finset.card_product]; push_cast; exact mul_le_mul' hL hL
  · exact (small_slots F k y l).trans hA

/-- The bad places of S. -/
def BadPlace (S : Scene) (Z : Set ℂ) (δ β ρ : ℝ) : Set Spot :=
  {a | S.Near Z a ∧ ∃ t, S.flag a = some t ∧ (∃ y p, Rim S a y p) ∧ (S.loopSize t : ℝ≥0∞) ≤ ENNReal.ofReal (δ * S.real.scale)} ∪
  {a | S.Near Z a ∧ (∃ y p, Open S a y p) ∧ ¬ Anchored S ρ a} ∪
  {a | ∃ t k y n, S.flag a = some t ∧ Slot S k y n (label S t) ∧ n ∈ BadSlot S Z δ β k y}

theorem label_spots (F : Facts S N) (v : ℕ) : cnt {a | ∃ t, S.flag a = some t ∧ label S t = v} ≤ 2 * N := by
  by_cases h : ∃ t, label S t = v
  · obtain ⟨t, rfl⟩ := h
    refine (cnt_mono (t := {a | S.flag a = some t} ∪ {a | S.flag a = some (S03.seam S.map t)}) ?_).trans ((cnt_union _ _).trans ?_)
    · rintro a ⟨u, h1, h2⟩
      rcases label_cases S h2.symm with rfl | rfl
      · exact Or.inl h1
      · exact Or.inr h1
    · rw [two_mul]; exact add_le_add (cnt_nat (F.fibre _)) (cnt_nat (F.fibre _))
  · have : {a | ∃ t, S.flag a = some t ∧ label S t = v} = ∅ := by
      ext a; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨t, -, h2⟩; exact h ⟨t, h2⟩
    rw [this]; simp [cnt]

theorem bad_places (F : Facts S N) (G : Cover S N) (hN : 1 ≤ N) {δ β ρ ε₁ : ℝ} (hA : LargeRims Z ε₁ δ S) (hC : LinesApart Z ε₁ β S)
    (hE : ShortTrees Z ε₁ ρ S) :
    cnt (BadPlace S Z δ β ρ) ≤ (2 + 2 * N * (2 * N * (N * N + N))) * ENNReal.ofReal (ε₁ * S.real.scale) := by
  set B := ENNReal.ofReal (ε₁ * S.real.scale) with hB
  have hN' : (1:ℝ≥0∞) ≤ 2 * N := by
    have : (1:ℝ≥0∞) ≤ N := by exact_mod_cast hN
    exact this.trans (le_mul_of_one_le_left (zero_le) (by norm_num))
  have h3 : cnt {a | ∃ t k y n, S.flag a = some t ∧ Slot S k y n (label S t) ∧ n ∈ BadSlot S Z δ β k y} ≤
      (2 * N * (2 * N * (N * N + N))) * B := by
    let W : ℕ × ℕ → Set Spot := fun q => ⋃ n ∈ BadSlot S Z δ β q.1 q.2, {a | ∃ t, S.flag a = some t ∧ Slot S q.1 q.2 n (label S t)}
    have hsub : {a | ∃ t k y n, S.flag a = some t ∧ Slot S k y n (label S t) ∧ n ∈ BadSlot S Z δ β k y} ⊆
        ⋃ q ∈ Finset.range N ×ˢ Finset.range 2, W q := by
      rintro a ⟨t, k, y, n, h1, h2, h3⟩
      have h4 := F.consumers _ _ _ _ h2
      exact mem_iUnion₂.2 ⟨(k,y), Finset.mem_product.2 ⟨Finset.mem_range.2 h4.1, Finset.mem_range.2 h4.2⟩, mem_iUnion₂.2 ⟨n, h3, t, h1, h2⟩⟩
    have hW : ∀ q ∈ Finset.range N ×ˢ Finset.range 2, cnt (W q) ≤ (2 * N) * ((N * N + N) * B) := fun q _ => by
      refine (cnt_fibre _ _ hN' fun n _ => ?_).trans (mul_le_mul_right (bad_slots F G hA hC q.1 q.2) _)
      by_cases h : ∃ v, Slot S q.1 q.2 n v
      · obtain ⟨v, hv⟩ := h
        refine (cnt_mono (t := {a | ∃ t, S.flag a = some t ∧ label S t = v}) ?_).trans (label_spots F v)
        rintro a ⟨t, h1, h2⟩
        exact ⟨t, h1, F.slotOne _ _ _ _ _ h2 hv⟩
      · have : {a | ∃ t, S.flag a = some t ∧ Slot S q.1 q.2 n (label S t)} = ∅ := by
          ext a; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨t, -, h2⟩; exact h ⟨_, h2⟩
        rw [this]; simp [cnt]
    refine (cnt_mono hsub).trans ((cnt_finset _ _ hW).trans (le_of_eq ?_))
    simp only [Finset.card_product, Finset.card_range]
    push_cast; ring
  refine (cnt_union _ _).trans ?_
  rw [add_mul, two_mul]
  exact add_le_add ((cnt_union _ _).trans (add_le_add hA hE)) h3

/-- **Two candidates agree at all but few places.** -/
theorem few {Z₁ : Set ℂ} (T : Twins S S' η Z N) (hN : 1 ≤ N) {κ ρ R δ β κ₁ ε ε₁ r₀ : ℝ} (hη : 0 ≤ η) (hκ : 0 ≤ κ) (hR0 : 0 ≤ R)
    (hr : ∀ x, ∀ z ∈ pt '' Z₁, dist x z ≤ r₀ → x ∈ pt '' Z) (hr₀ : R + 22 * η ≤ r₀)
    (hR : 2 * N * (κ + 10 * η) + 20 * η ≤ R) (hκ₁ : 2 * N * (κ + 10 * η) + 20 * η ≤ κ₁)
    (hA : LargeRims Z ε₁ δ S) (hB : NearOnLoop Z δ β κ₁ S) (hC : LinesApart Z ε₁ β S) (hM : PortMesh Z κ ρ S) (hE : ShortTrees Z ε₁ ρ S)
    (hsum : (N + N * N : ℝ≥0∞) + 2 * N * ((2 + 2 * N * (2 * N * (N * N + N))) * ENNReal.ofReal (ε₁ * S.real.scale)) ≤
      ENNReal.ofReal (ε * S.real.scale)) : S.Few S' ε Z₁ := by
  obtain ⟨E, hE1, hmeet⟩ := T.facts.meet
  choose I hI1 hI2 using fun k => (T.rigid k).inner
  let A := BadPlace S Z δ β ρ
  let F : Set (Fl S) := {t | ∃ a ∈ A, S.flag a = some t}
  let X : Set Spot := ⋃ t ∈ F, {a | S.flag a = some t}
  let Y : Set Spot := ⋃ t ∈ F, {a | S.flag a = some (opp S t)}
  have hNe : (1:ℝ≥0∞) ≤ N := by exact_mod_cast hN
  have hF : cnt F ≤ cnt A := by
    let f : Fl S → Spot := fun t => if h : ∃ a ∈ A, S.flag a = some t then h.choose else (0,0,false)
    have hf {t : Fl S} (h : t ∈ F) : f t ∈ A ∧ S.flag (f t) = some t := by
      have h' : ∃ a ∈ A, S.flag a = some t := h
      simp only [f, dif_pos h']; exact h'.choose_spec
    refine cnt_inj f (fun t ht => (hf ht).1) fun t ht u hu he => ?_
    exact Option.some.inj ((hf ht).2.symm.trans (he ▸ (hf hu).2))
  -- a place whose flag is not bad is good
  have good : ∀ (a : Spot) (t : Fl S) (y p : ℕ) (o z : ST1.Sphere), S.flag a = some t → t ∉ F → Open S a y p → o ∈ S.tile t → z ∈ pt '' Z₁ →
      dist o z ≤ 2 * η → Good S S' a := by
    intro a t y p o z ha hF hO hoa hz hoz
    have ho : ∀ x, dist x o ≤ R + 20 * η → x ∈ pt '' Z := fun x hx => hr x z hz (by linarith [dist_triangle x o z])
    have hNa : S.Near Z a := ⟨o, by rwa [spot_eq ha], ho o (by rw [dist_self]; linarith)⟩
    have hnA : a ∉ A := fun h => hF ⟨a, h, ha⟩
    simp only [A, BadPlace, mem_union, not_or] at hnA
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnA
    refine T.fill_or hη hκ hM hB ha hO hoa ho ?_ hR hκ₁ hR0 (fun h => ?_) fun k y n h4 h5 => h3 ⟨t, k, y, n, ha, h4, h5⟩
    · by_contra h; exact h2 ⟨hNa, ⟨y, p, hO⟩, h⟩
    · obtain ⟨u, e1, e2⟩ := h; exact h1 ⟨hNa, u, e1, ⟨y, p, hO.toRim⟩, e2⟩
  have hsub : {a | S.Near Z₁ a ∧ ¬ S.AlikeAt S' a} ⊆ (E ∪ ⋃ k ∈ Finset.range N, I k) ∪ (X ∪ Y) := by
    rintro a ⟨⟨x₀, hx₀, hz₀⟩, hna⟩
    by_contra hn
    simp only [mem_union, not_or] at hn
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hn
    refine hna ?_
    have hsm : ∃ t, S.flag a = some t := by
      cases h : S.flag a with
      | none => simp [Scene.spot, h] at hx₀
      | some t => exact ⟨t, rfl⟩
    obtain ⟨t, ht⟩ := hsm
    rw [spot_eq ht] at hx₀
    obtain ⟨t', ht', -, hside⟩ := T.shape a ht
    have m1 : t ∉ F := fun h => n3 (mem_iUnion₂.2 ⟨t, h, ht⟩)
    have m2 : opp S t ∉ F := fun h => n4 (mem_iUnion₂.2 ⟨_, h, by rw [mem_ofPred_eq, opp_opp]; exact ht⟩)
    have n2' : a ∉ I a.1 := fun h => n2 (mem_iUnion₂.2 ⟨a.1, Finset.mem_range.2 (T.facts.pieces a t ht), h⟩)
    have hZ : (S.tile t ∩ pt '' Z).Nonempty := ⟨x₀, hx₀, hr x₀ x₀ hz₀ (by rw [dist_self]; linarith)⟩
    -- every contact of a in S is one in S'
    have claim : ∀ i c, S.flag c = some (ST1.across S.map.1.val i t) → S'.flag c = some (ST1.across S'.map.1.val i t') := by
      intro i c hc
      have plain : (i = side S t → ¬ Op S t ∧ ¬ Op S (opp S t)) → S'.flag c = some (ST1.across S'.map.1.val i t') := by
        intro hi
        obtain ⟨c', e1, e2⟩ := hmeet a n1 t ht i c hc hi
        obtain ⟨t₁, f1, f2⟩ := (hI2 a.1 a n2' rfl c' e1 i (fun u hu => by
          obtain rfl := Option.some.inj (ht.symm.trans hu); exact hi)).1 ⟨t, ht, e2.trans hc⟩
        obtain rfl := Option.some.inj (ht'.symm.trans f1)
        rw [← (T.same c' c).1 e2, f2]
      by_cases hi : i = side S t
      · subst hi
        have hop : ST1.across S'.map.1.val (side S t) t' = opp S' t' := by rw [← hside]; rfl
        by_cases o1 : Op S t
        · obtain ⟨a₂, y, p, h1, h2⟩ := o1
          have hG := good a₂ t y p x₀ x₀ h1 m1 h2 hx₀ hz₀ (by rw [dist_self]; linarith)
          have h3 : S'.flag a₂ = some t' := by rw [← (T.same a a₂).1 (ht.trans h1.symm)]; exact ht'
          obtain ⟨z, hz1, hz2⟩ := tile_opp S t
          have hzx : dist z x₀ ≤ η := T.fine t z hz1 x₀ hx₀
          rw [hop]
          exact T.contact h1 hG hc ⟨z, hz2, hr z x₀ hz₀ (by linarith)⟩
            (fun c₂ y₂ p₂ k1 k2 => good c₂ _ y₂ p₂ z x₀ k1 m2 k2 hz2 hz₀ (by linarith)) t' h3
        · by_cases o2 : Op S (opp S t)
          · obtain ⟨a₂, y, p, h1, h2⟩ := o2
            obtain ⟨z, hz1, hz2⟩ := tile_opp S t
            have hzx : dist z x₀ ≤ η := T.fine t z hz1 x₀ hx₀
            have hG := good a₂ _ y p z x₀ h1 m2 h2 hz2 hz₀ (by linarith)
            obtain ⟨u', hu', -, -⟩ := T.shape a₂ h1
            have h3 := T.contact h1 hG (c := a) (by rw [opp_opp]; exact ht) (by rw [opp_opp]; exact hZ)
              (fun c₂ y₂ p₂ k1 k2 => by
                rw [opp_opp] at k1
                exact good c₂ t y₂ p₂ x₀ x₀ k1 m1 k2 hx₀ hz₀ (by rw [dist_self]; linarith)) u' hu'
            have h4 : t' = opp S' u' := Option.some.inj (ht'.symm.trans h3)
            rw [hop, h4, opp_opp, ← hu']
            exact (T.same c a₂).1 (hc.trans h1.symm)
          · exact plain fun _ => ⟨o1, o2⟩
      · exact plain fun h => absurd h hi
    refine ⟨T.isSome a, fun c => ⟨T.isSome c, T.same a c, fun i => ?_⟩⟩
    obtain ⟨z, hz1, hz2⟩ := tile_across S t i
    have hzx : dist z x₀ ≤ η := T.fine t z hz1 x₀ hx₀
    obtain ⟨c₀, hc₀⟩ := T.cover.seen Z T.covers _ ⟨z, hz2, hr z x₀ hz₀ (by linarith)⟩
    rw [ht, ht', Option.map_some, Option.map_some, ← hc₀, ← claim i c₀ hc₀]
    exact T.same c₀ c
  have hX : cnt X ≤ N * cnt F := cnt_fibre F _ hNe fun t _ => cnt_nat (T.facts.fibre t)
  have hY : cnt Y ≤ N * cnt F := cnt_fibre F _ hNe fun t _ => cnt_nat (T.facts.fibre (opp S t))
  have hFb : cnt F ≤ (2 + 2 * N * (2 * N * (N * N + N))) * ENNReal.ofReal (ε₁ * S.real.scale) :=
    hF.trans (bad_places T.facts T.cover hN hA hC hE)
  have hI : cnt (⋃ k ∈ Finset.range N, I k) ≤ N * N := by
    have := cnt_finset (Finset.range N) I (K := N) fun k _ => cnt_nat (hI1 k)
    rwa [Finset.card_range] at this
  refine le_trans ?_ hsum
  refine (cnt_mono hsub).trans ((cnt_union _ _).trans (add_le_add ((cnt_union _ _).trans (add_le_add (cnt_nat hE1) hI)) ?_))
  refine (cnt_union _ _).trans ((add_le_add hX hY).trans ?_)
  rw [← two_mul, mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right hFb _) _
end
end CriticalFK.P2051
