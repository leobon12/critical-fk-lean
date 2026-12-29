import CriticalFK.P1688Rank

/-! P1688: from places without obstacles near the marks to the weights of the marks. One sample. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1688
open I01 S08 S03 P872 P873 P865 P1514 P875 P1686

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {c : FiniteChartCode} {b : S12.Address} {u v : ℕ}

/-- The mark number `i` of `b` is farther than `K` from all places which it has to avoid. -/
def Far {x : PalmSample} (ps : List (MosaicPiece x)) (h : ℕ) (b : S12.Address) (I : Finset ℕ) (K i : ℕ) : Prop :=
  ∀ e ∈ obst ps h b I i, (K : ℤ) < |e - birthMarkValue x (b, i)|

/-- The numbers of the targets of `b` in the code. -/
def tgts (c : FiniteChartCode) (b : S12.Address) : Finset ℕ :=
  ((c.key.marks.filter fun k => k.1 = b ∧ 0 < k.2).map fun k => k.2 - 1).toFinset

theorem mem_tgts {j : ℕ} : j ∈ tgts c b ↔ (b, j + 1) ∈ c.key.marks := by
  simp only [tgts, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, k⟩, ⟨h1, rfl, h2⟩, rfl⟩
    dsimp only at h2 ⊢
    rwa [Nat.sub_add_cancel h2]
  · exact fun h => ⟨_, ⟨h, rfl, Nat.succ_pos _⟩, rfl⟩

theorem take_count {l : List ℕ} (hl : l.Nodup) {α : ℕ} (hα : l[α]? = some u) (s : ℕ) :
    total (l.take s) (Finsupp.single u 1) = if α < s then 1 else 0 := by
  split_ifs with h
  · refine total_one (hl.sublist (List.take_sublist _ _)) (List.mem_of_getElem? (i := α) ?_)
    rw [List.getElem?_take_of_lt h]; exact hα
  · refine total_none fun hm => h ?_
    obtain ⟨β, hβ⟩ := List.mem_iff_getElem?.1 hm
    have h1 : β < s := by
      by_contra h1
      rw [List.getElem?_take_eq_none (not_lt.1 h1)] at hβ; cases hβ
    rw [List.getElem?_take_of_lt h1] at hβ
    have := (hl.getElem?_inj (List.getElem?_eq_some_iff.1 hβ).1).1 (hβ.trans hα.symm)
    omega

/-- A free slot in a window. -/
theorem window (hx : c.Realized x P m) {l : List ℕ} (hl : l.Nodup) {lo : ℕ} (h : lo + (few c + 1) ≤ l.length) :
    ∃ α v, lo ≤ α ∧ α < lo + (few c + 1) ∧ l[α]? = some v ∧ ¬ P1630.Taboo c x P m v := by
  obtain ⟨v, hv, hn⟩ := exists_free hx (l := (l.drop lo).take (few c + 1))
    ((hl.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)) (by rw [List.length_take, List.length_drop]; omega)
  obtain ⟨β, hβ⟩ := List.mem_iff_getElem?.1 hv
  have h1 : β < few c + 1 := by
    by_contra h1
    rw [List.getElem?_take_eq_none (not_lt.1 h1)] at hβ; cases hβ
  rw [List.getElem?_take_of_lt h1, List.getElem?_drop] at hβ
  exact ⟨lo + β, v, by omega, by omega, hβ, hn⟩

/-- Between two breaks nothing changes. -/
theorem flat {ps : List (MosaicPiece x)} {h i κ : ℕ} (hi : i < (mosaicRequests h).length) (hκ : κ < 7) (hs : Sees h b i κ) {a a' : ℕ} (haa : a ≤ a')
    (ha' : a' < (rimOf x b).length) (hno : ∀ k ∈ breaks ps h b, ¬ (a < k ∧ k ≤ a')) :
    ((rimOf x b)[a]?.getD 0 ∈ slotsOf ps i κ ↔ (rimOf x b)[a']?.getD 0 ∈ slotsOf ps i κ) := by
  induction a', haa using Nat.le_induction with
  | base => rfl
  | succ a' h1 ih =>
    rw [ih (by omega) fun k hk h => hno k hk ⟨h.1, by omega⟩]
    by_contra hn
    refine hno (a' + 1) ?_ ⟨by omega, le_rfl⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), .inr (.inr ⟨i, hi, κ, hκ, hs, ?_⟩)⟩
    rw [Nat.add_sub_cancel]; exact hn

theorem Pair.of_flat {α β : ℕ} (h1 : (rimOf x b)[α]? = some u) (h2 : (rimOf x b)[β]? = some v) (f1 : ¬ P1630.Taboo c x P m u) (f2 : ¬ P1630.Taboo c x P m v)
    (hle : α ≤ β) (hno : ∀ k ∈ breaks (finiteMosaicPieces x P c.key.requests m) c.key.requests b, ¬ (α < k ∧ k ≤ β)) : Pair c x P m b u v := by
  refine ⟨List.mem_of_getElem? h1, List.mem_of_getElem? h2, f1, f2, fun i κ hi hκ hs => ?_⟩
  have := flat hi hκ hs hle (List.getElem?_eq_some_iff.1 h2).1 hno
  rwa [h1, h2] at this

/-- The numbers of a birth: the rim, the source, the targets. -/
structure Nums (x : PalmSample) (b : S12.Address) (σ : ℕ) : Prop where
  nodup : (rimOf x b).Nodup
  src : birthMarkValue x (b, 0) = σ
  le : σ ≤ (rimOf x b).length
  cnt0 : ∀ w, markCount x (Encodable.encode b) 0 w = total ((rimOf x b).take σ) w
  cnt : ∀ j, birthMarkValue x (b, j + 1) ≠ 0 → ∃ τ : ℕ, birthMarkValue x (b, j + 1) = τ ∧ τ ≤ (rimOf x b).length ∧
    ∀ w, markCount x (Encodable.encode b) (j + 1) w = total (((rimOf x b).rotate σ).take τ) w

theorem nums {q : MosaicRequests} (B : Born x q b) : ∃ σ, Nums x b σ := by
  obtain ⟨d, hd, ⟨D, pos, rfl⟩, -⟩ := B.birth
  have ed : rimOf x b = D.boundary := by unfold rimOf; rw [hd]; rfl
  refine ⟨(freshCaller x.2.1 D pos).sourceIndex, ?_, ?_, ?_, fun w => ?_, fun j hj => ?_⟩
  · rw [ed]; exact P656.boundary_nodup _ (B.inj _ hd)
  · unfold birthMarkValue; dsimp only; rw [hd]
  · rw [ed, P656.boundary_length]
    change ((cyclicSlot D.filling.1 (sourceSeed x.2.1.2 D.key)).map Fin.val).getD 0 ≤ _
    cases cyclicSlot D.filling.1 (sourceSeed x.2.1.2 D.key) with
    | none => exact Nat.zero_le _
    | some i => exact i.2.le
  · unfold markCount; rw [Encodable.encodek, Option.getD_some, hd, ed]; rfl
  · unfold birthMarkValue at hj ⊢
    dsimp only at hj ⊢
    rw [hd] at hj ⊢
    dsimp only at hj ⊢
    cases ht : (freshCaller x.2.1 D pos).targetAt x.2.1 j with
    | none => rw [ht] at hj; exact (hj rfl).elim
    | some t =>
      refine ⟨(freshCaller x.2.1 D pos).originalRim.idxOf t, rfl, ?_, fun w => ?_⟩
      · rw [ed]; exact List.idxOf_le_length.trans (List.length_rotate ..).le
      unfold markCount
      rw [Encodable.encodek, Option.getD_some, hd]
      dsimp only
      rw [ht, ed]; rfl

theorem mem_breaks_zero (ps : List (MosaicPiece x)) (h : ℕ) : 0 ∈ breaks ps h b := Finset.mem_filter.2 ⟨by simp, .inl rfl⟩
theorem mem_breaks_len (ps : List (MosaicPiece x)) (h : ℕ) : (rimOf x b).length ∈ breaks ps h b :=
  Finset.mem_filter.2 ⟨by simp, .inr (.inl rfl)⟩

theorem rot_get {l : List ℕ} {σ t : ℕ} (hσ : σ ≤ l.length) (ht : t < l.length) : (l.rotate σ)[t]? = l[if σ + t < l.length then σ + t else σ + t - l.length]? := by
  rw [List.getElem?_rotate ht]
  congr 1
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

section pairs
variable (hx : c.Realized x P m) {σ : ℕ} (N : Nums x b σ) {I : Finset ℕ}

local notation "ps" => finiteMosaicPieces x P c.key.requests m

include N in
theorem src_inside (F : Far ps c.key.requests b I (few c + 1) 0) : few c + 1 < σ ∧ σ + (few c + 1) < (rimOf x b).length ∧
    ∀ k ∈ breaks ps c.key.requests b, ¬ (σ < k + (few c + 1) ∧ k ≤ σ + (few c + 1)) := by
  have key : ∀ k ∈ breaks ps c.key.requests b, k + (few c + 1) < σ ∨ σ + (few c + 1) < k := by
    intro k hk
    have := F k (Finset.mem_image_of_mem _ hk)
    rw [N.src] at this
    rcases lt_abs.1 this with h | h <;> omega
  have h0 := key 0 (mem_breaks_zero _ _)
  have h1 := key _ (mem_breaks_len ps c.key.requests)
  have h2 := N.le
  refine ⟨by omega, by omega, fun k hk h => ?_⟩
  have := key k hk; omega

include hx N

/-- **The pair around a target.** -/
theorem target_pair (F0 : Far ps c.key.requests b I (few c + 1) 0) {j : ℕ} (F : Far ps c.key.requests b I (few c + 1) (j + 1)) :
    ∃ u v, Pair c x P m b u v ∧ markCount x (Encodable.encode b) (j + 1) (Finsupp.single u 1 - Finsupp.single v 1) = 1 ∧
      markCount x (Encodable.encode b) 0 (Finsupp.single u 1 - Finsupp.single v 1) = 0 ∧
      ∀ j' ∈ I, j' ≠ j → birthMarkValue x (b, j' + 1) ≠ 0 →
        markCount x (Encodable.encode b) (j' + 1) (Finsupp.single u 1 - Finsupp.single v 1) = 0 := by
  obtain ⟨s1, s2, -⟩ := src_inside N F0
  set p := (rimOf x b).length with hp
  have e0 : (few c + 1 : ℤ) < |0 - birthMarkValue x (b, j + 1)| := by
    have := F 0 (by simp [obst]); push_cast at this; exact this
  have ep : (few c + 1 : ℤ) < |(p : ℤ) - birthMarkValue x (b, j + 1)| := by
    have := F p (by simp [obst, hp]); push_cast at this; exact this
  obtain ⟨τ, hτ, hτp, cτ⟩ := N.cnt j (fun h => by rw [h] at e0; simp at e0; omega)
  rw [hτ] at e0 ep
  have t1 : few c + 1 < τ := by rcases lt_abs.1 e0 with h | h <;> omega
  have t2 : τ + (few c + 1) < p := by rcases lt_abs.1 ep with h | h <;> omega
  have hR : ((rimOf x b).rotate σ).Nodup := List.nodup_rotate.2 N.nodup
  have hRl : ((rimOf x b).rotate σ).length = p := List.length_rotate ..
  obtain ⟨α, u, a1, a2, a3, a4⟩ := window hx hR (lo := τ - (few c + 1)) (by omega)
  obtain ⟨β, v, b1, b2, b3, b4⟩ := window hx hR (lo := τ) (by omega)
  have key : ∀ k ∈ breaks ps c.key.requests b, (few c + 1 : ℤ) < |(k : ℤ) - σ - τ| ∧ (few c + 1 : ℤ) < |(k : ℤ) - σ + p - τ| := by
    intro k hk
    constructor
    · have := F ((k : ℤ) - birthMarkValue x (b, 0)) (by simp only [obst, Finset.mem_union, Finset.mem_image]; exact .inl (.inl (.inl ⟨k, hk, rfl⟩)))
      rw [hτ, N.src] at this; push_cast at this; exact this
    · have := F ((k : ℤ) - birthMarkValue x (b, 0) + p) (by simp only [obst, Finset.mem_union, Finset.mem_image]; exact .inl (.inl (.inr ⟨k, hk, rfl⟩)))
      rw [hτ, N.src] at this; push_cast at this; exact this
  have kp := (key p (mem_breaks_len _ _)).1
  rw [rot_get (by omega) (by omega)] at a3 b3
  have a3' := a3
  have b3' := b3
  have split : (σ + τ + (few c + 1) < p) ∨ p + (few c + 1) < σ + τ := by rcases lt_abs.1 kp with h | h <;> omega
  have ab : ∃ α' β', (rimOf x b)[α']? = some u ∧ (rimOf x b)[β']? = some v ∧ ((σ ≤ α' ∧ σ ≤ β') ∨ (α' < σ ∧ β' < σ)) ∧ α' ≤ β' ∧
      ∀ k ∈ breaks ps c.key.requests b, ¬ (α' < k ∧ k ≤ β') := by
    rcases split with h | h
    · rw [ite_eq_left (by omega)] at a3 b3
      refine ⟨_, _, a3, b3, .inl ⟨by omega, by omega⟩, by omega, fun k hk ⟨h1, h2⟩ => ?_⟩
      have := (key k hk).1
      rcases lt_abs.1 this with h | h <;> omega
    · rw [ite_eq_right (by omega)] at a3 b3
      refine ⟨_, _, a3, b3, .inr ⟨by omega, by omega⟩, by omega, fun k hk ⟨h1, h2⟩ => ?_⟩
      have := (key k hk).2
      rcases lt_abs.1 this with h | h <;> omega
  obtain ⟨α', β', a5, b5, hside, hab, hno⟩ := ab
  rw [← rot_get (by omega) (by omega)] at a3' b3'
  refine ⟨u, v, .of_flat a5 b5 a4 b4 hab hno, ?_, ?_, fun j' hj' hne h0 => ?_⟩
  · rw [cτ, map_sub, take_count hR a3', take_count hR b3', ite_eq_left (by omega), ite_eq_right (by omega)]; rfl
  · rw [N.cnt0, map_sub, take_count N.nodup a5, take_count N.nodup b5]
    rcases hside with h | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; rfl
  · obtain ⟨τ', hτ', -, cτ'⟩ := N.cnt j' h0
    have := F (birthMarkValue x (b, j' + 1)) (by
      simp only [obst, Finset.mem_union, Finset.mem_image]
      exact .inr ⟨j', Finset.mem_erase.2 ⟨hne, hj'⟩, rfl⟩)
    rw [hτ, hτ'] at this
    push_cast at this
    rw [cτ', map_sub, take_count hR a3', take_count hR b3']
    rcases lt_abs.1 this with h | h
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

/-- **The pair around the source.** -/
theorem source_pair (F0 : Far ps c.key.requests b I (few c + 1) 0) : ∃ u v, Pair c x P m b u v ∧
    markCount x (Encodable.encode b) 0 (Finsupp.single u 1 - Finsupp.single v 1) = 1 ∧
    ∀ j, Far ps c.key.requests b I (few c + 1) (j + 1) → markCount x (Encodable.encode b) (j + 1) (Finsupp.single u 1 - Finsupp.single v 1) = -1 := by
  obtain ⟨s1, s2, s3⟩ := src_inside N F0
  set p := (rimOf x b).length with hp
  obtain ⟨α, u, a1, a2, a3, a4⟩ := window hx N.nodup (lo := σ - (few c + 1)) (by omega)
  obtain ⟨β, v, b1, b2, b3, b4⟩ := window hx N.nodup (lo := σ) (by omega)
  refine ⟨u, v, .of_flat a3 b3 a4 b4 (by omega) fun k hk h => s3 k hk ⟨by omega, by omega⟩, ?_, fun j F => ?_⟩
  · rw [N.cnt0, map_sub, take_count N.nodup a3, take_count N.nodup b3, ite_eq_left (by omega), ite_eq_right (by omega)]; rfl
  · have e0 : (few c + 1 : ℤ) < |0 - birthMarkValue x (b, j + 1)| := by
      have := F 0 (by simp [obst]); push_cast at this; exact this
    have ep : (few c + 1 : ℤ) < |(p : ℤ) - birthMarkValue x (b, j + 1)| := by
      have := F p (by simp [obst, hp]); push_cast at this; exact this
    obtain ⟨τ, hτ, hτp, cτ⟩ := N.cnt j (fun h => by rw [h] at e0; simp at e0; omega)
    rw [hτ] at e0 ep
    have t1 : few c + 1 < τ := by rcases lt_abs.1 e0 with h | h <;> omega
    have t2 : τ + (few c + 1) < p := by rcases lt_abs.1 ep with h | h <;> omega
    have hR : ((rimOf x b).rotate σ).Nodup := List.nodup_rotate.2 N.nodup
    have a5 : ((rimOf x b).rotate σ)[p - σ + α]? = some u := by
      rw [rot_get (by omega) (by omega), ite_eq_right (by omega), ← a3]; congr 1; omega
    have b5 : ((rimOf x b).rotate σ)[β - σ]? = some v := by
      rw [rot_get (by omega) (by omega), ite_eq_left (by omega), ← b3]; congr 1; omega
    rw [cτ, map_sub, take_count hR a5, take_count hR b5, ite_eq_right (by omega), ite_eq_left (by omega)]; rfl

end pairs

theorem first_all (hx : c.Realized x P m) : c.key.schema.first.Nodup := by
  have h0 := hx.1.2.2.2.2.2.2.2.1
  refine List.nodup_append.2 ⟨h0.filter _, (marks_nodup hx).map fun k k' h => ?_, ?_⟩
  · simp only [S12.CoordinateKey.freshMark.injEq, Encodable.encode_inj] at h
    exact Prod.ext h.1 h.2
  · intro a ha a' hb hab
    subst hab
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hb
    have := (List.mem_filter.1 ha).2
    simp at this

theorem mark_key {k : S12.CoordinateKey} (hk : k ∈ c.key.schema.first) {b0 j : ℕ} (h : k = .freshMark b0 j) :
    ∃ b, (b, j) ∈ c.key.marks ∧ Encodable.encode b = b0 := by
  subst h
  rcases List.mem_append.1 hk with h | h
  · have := (List.mem_filter.1 h).2; simp at this
  · obtain ⟨⟨b, j'⟩, hk', h⟩ := List.mem_map.1 h
    cases h; exact ⟨b, hk', rfl⟩

/-- With a target the source is a mark, too. -/
theorem mark_zero (hx : c.Realized x P m) {i : ℕ} (h : (b, i) ∈ c.key.marks) : (b, 0) ∈ c.key.marks := by
  have e : c.key = chartKey x c.key.requests := (congrArg FiniteChartCode.key hx.2).symm
  have e' : c.key.marks = chartMarkKeys x c.key.requests := congrArg SlotChartKey.marks e
  rw [e'] at h ⊢
  obtain ⟨r, hr, hk⟩ := List.mem_flatMap.1 (List.mem_dedup.1 h)
  refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨r, hr, ?_⟩)
  have use : (b, i) ∈ callerMarkKeys x r.address → (b, 0) ∈ callerMarkKeys x r.address := by
    intro hk
    unfold callerMarkKeys at hk ⊢
    rcases List.mem_cons.1 hk with hk | hk
    · cases hk; exact List.mem_cons_self
    · obtain ⟨j, -, hj⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hk)
      cases hj; exact List.mem_cons_self
  split at hk
  · simp at hk
  · simp at hk
  · next h1 h2 => simpa only [h1, h2] using use hk

/-- **Marks far from their obstacles have their weights.** -/
theorem straddles_of_far (hx : c.Realized x P m) (S : Sit x P (mosaicRequests c.key.requests) m)
    (F : ∀ b i, (b, i) ∈ c.key.marks → Far (finiteMosaicPieces x P c.key.requests m) c.key.requests b (tgts c b) (few c + 1) i) :
    P1630.Straddles c x P m 2 := by
  intro i hi
  obtain ⟨b, q, hbq, hki⟩ : ∃ b q, (b, q) ∈ c.key.marks ∧ c.key.schema.first[i] = .freshMark (Encodable.encode b) q := by
    cases h : c.key.schema.first[i] with
    | freshMark b0 q =>
      obtain ⟨b, h1, rfl⟩ := mark_key (List.getElem_mem i.isLt) h
      exact ⟨b, q, h1, rfl⟩
    | _ => rw [h] at hi; simp [P553.coordinateFamily] at hi
  have B := mark_born hx hbq
  obtain ⟨σ, N⟩ := nums B
  have F0 := F b 0 (mark_zero hx hbq)
  have T : ∀ j ∈ tgts c b, _ := fun j hj => target_pair hx N F0 (F b (j + 1) (mem_tgts.1 hj))
  -- it is enough to count the marks of `b`
  have fin : ∀ w ∈ P1630.even c x P m, (∀ k ∈ c.key.schema.first, (∀ j, k ≠ .freshMark (Encodable.encode b) j) →
      birthRank c.key.requests x P m k ≤ toLex (b.length + 1, 0) → keyCount c.key.requests x P m k w = 0) →
      markCount x (Encodable.encode b) q w = 1 → (∀ j, (b, j) ∈ c.key.marks → j ≠ q → markCount x (Encodable.encode b) j w = 0) →
      ∃ w ∈ P1630.even c x P m, coordinateCount c x P m w i = 1 ∧ ∀ l : Fin c.key.schema.first.length, l ≠ i →
        birthRank c.key.requests x P m c.key.schema.first[l] ≤ birthRank c.key.requests x P m c.key.schema.first[i] →
          coordinateCount c x P m w l = 0 := by
    intro w hw h1 h2 h3
    refine ⟨w, hw, ?_, fun l hl hle => ?_⟩
    · change keyCount c.key.requests x P m c.key.schema.first[i] w = 1
      rw [hki]; exact h2
    · change keyCount c.key.requests x P m c.key.schema.first[l] w = 0
      by_cases ho : ∃ j, c.key.schema.first[l] = .freshMark (Encodable.encode b) j
      · obtain ⟨j, hj⟩ := ho
        obtain ⟨b', h4, h5⟩ := mark_key (List.getElem_mem l.isLt) hj
        obtain rfl := Encodable.encode_injective h5
        rw [hj]
        refine h3 j h4 fun h => hl ?_
        subst h
        exact Fin.ext ((first_all hx).getElem_inj_iff.1 (hj.trans hki.symm))
      · push Not at ho
        refine h1 _ (List.getElem_mem l.isLt) ho (hle.trans_eq ?_)
        rw [hki]; simp [birthRank]
  have ks : ∀ {u v}, Pair c x P m b u v → ∀ k ∈ c.key.schema.first, (∀ j, k ≠ .freshMark (Encodable.encode b) j) →
      birthRank c.key.requests x P m k ≤ toLex (b.length + 1, 0) → keyCount c.key.requests x P m k (Finsupp.single u 1 - Finsupp.single v 1) = 0 :=
    fun H k hk ho hle => by rw [map_sub, key_same hx S B H hk ho hle, sub_self]
  have nz : ∀ j ∈ tgts c b, birthMarkValue x (b, j + 1) ≠ 0 := fun j hj h => by
    have := F b (j + 1) (mem_tgts.1 hj) 0 (by simp [obst])
    rw [h] at this; simp at this; omega
  cases q with
  | succ j =>
    have hj : j ∈ tgts c b := mem_tgts.2 hbq
    obtain ⟨u, v, H, t1, t2, t3⟩ := T j hj
    refine fin _ (pair_even hx S B H) (ks H) t1 fun j' hj' hne => ?_
    cases j' with
    | zero => exact t2
    | succ j' => exact t3 j' (mem_tgts.2 hj') (fun h => hne (h ▸ rfl)) (nz _ (mem_tgts.2 hj'))
  | zero =>
    obtain ⟨u, v, H, s1, s2⟩ := source_pair hx N F0
    choose! U V hT using T
    refine fin ((Finsupp.single u 1 - Finsupp.single v 1) + ∑ j ∈ tgts c b, (Finsupp.single (U j) 1 - Finsupp.single (V j) 1))
      (Submodule.add_mem _ (pair_even hx S B H) (Submodule.sum_mem _ fun j hj => pair_even hx S B (hT j hj).1)) (fun k hk ho hle => ?_) ?_ fun j' hj' hne => ?_
    · rw [map_add, map_sum, ks H k hk ho hle, zero_add]
      exact Finset.sum_eq_zero fun j hj => ks (hT j hj).1 k hk ho hle
    · rw [map_add, map_sum, s1, Finset.sum_eq_zero fun j hj => (hT j hj).2.2.1, add_zero]
    · cases j' with
      | zero => exact (hne rfl).elim
      | succ j' =>
        have hj := mem_tgts.2 hj'
        rw [map_add, map_sum, s2 j' (F b (j' + 1) hj'), Finset.sum_eq_single_of_mem j' hj fun j hj1 hj2 =>
          (hT j hj1).2.2.2 j' hj (Ne.symm hj2) (nz _ hj), (hT j' hj).2.1]
        norm_num

end CriticalFK.P1688
#print axioms CriticalFK.P1688.straddles_of_far
