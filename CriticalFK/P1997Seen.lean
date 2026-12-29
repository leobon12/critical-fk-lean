import CriticalFK.P1997Stop

/-! P1997: the notions of `P1997Defs` for the input `seenBy t z a v` (unit t, chart seen through w ↦ z + a w). Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1997
open I01 P701 P598 P1996 P1998

variable {t : ℝ} (ht : 0 < t) {z a : ℂ} (ha : a ≠ 0) {v : SurfaceInput} (hd : Function.Injective v.2.1.1.1.2)

theorem node_seen (b : S12.Address) : nodeAt (seenBy t z a v) b = (nodeAt v b).map (convertNode t) := node_unit t _ b

theorem seen_node {b : S12.Address} {q} (h : nodeAt (seenBy t z a v) b = some q) : ∃ p, nodeAt v b = some p ∧ q = convertNode t p := by
  rw [node_seen] at h
  obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.1 h
  exact ⟨p, h1, h2.symm⟩

theorem node_there {b : S12.Address} {p} (h : nodeAt v b = some p) : nodeAt (seenBy t z a v) b = some (convertNode t p) := by rw [node_seen, h]; rfl

theorem tree_seen (b e : S12.Address) : named (treeBelow b (seenBy t z a v).1 e) = named (treeBelow b v.1 e) := by
  unfold treeBelow
  show named ((((v.1 (below' b e)).map id (convertNode t))).map id _) = _
  cases v.1 (below' b e) <;> rfl

theorem mode_seen (p : S12.PrimaryNode) : modeOf (convertNode t p) = modeOf p := rfl

include ht in
theorem offset_seen (p : S12.PrimaryNode) (j : ℕ) : offset (convertNode t p) j = (offset p j).map (t⁻¹ * ·) := by
  unfold offset
  rw [perim_unit ht, side_unit ht, mul_zero]
  show (match p.2.2.2.2.2.2.2.1 j with | .inl _ => none | .inr y => if y < 1 then some (Int.fract (y - sourceOf p) * (t⁻¹ * perimOf p) - t⁻¹ * sideOf p 0 0) else none) = _
  cases p.2.2.2.2.2.2.2.1 j with
  | inl _ => rfl
  | inr y =>
    dsimp only
    split_ifs
    · rw [Option.map_some]; congr 1; ring
    · rfl

include ht in
theorem remains_seen (p : S12.PrimaryNode) (s : ℝ≥0) (j : ℕ) : remains (convertNode t p) s j = (remains p (t.toNNReal * s) j).map (t⁻¹ * ·) := by
  have hi : 0 < t⁻¹ := inv_pos.2 ht
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  have key (y : ℝ) : (∀ u ≤ s, -sideOf (convertNode t p) 0 u < t⁻¹ * y ∧ t⁻¹ * y < sideOf (convertNode t p) 1 u) ↔ ∀ u ≤ t.toNNReal * s, -sideOf p 0 u < y ∧ y < sideOf p 1 u := by
    have e (u : ℝ≥0) : (-sideOf (convertNode t p) 0 u < t⁻¹ * y ∧ t⁻¹ * y < sideOf (convertNode t p) 1 u) ↔ -sideOf p 0 (t.toNNReal * u) < y ∧ y < sideOf p 1 (t.toNNReal * u) := by
      rw [side_unit ht, side_unit ht, ← mul_neg, mul_lt_mul_iff_right₀ hi, mul_lt_mul_iff_right₀ hi]
    simp only [e]
    refine ⟨fun h u hu => ?_, fun h u hu => h _ (mul_le_mul_right hu _)⟩
    have h1 := h (t.toNNReal⁻¹ * u) (by rw [inv_mul_le_iff₀ hT]; exact hu)
    rwa [time_back ht] at h1
  refine Option.ext fun y => ?_
  rw [remains_iff, offset_seen ht, Option.map_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨x, h1, rfl⟩, h2⟩
    exact ⟨x, remains_iff.2 ⟨h1, (key x).1 h2⟩, rfl⟩
  · rintro ⟨x, h1, rfl⟩
    obtain ⟨h1, h2⟩ := remains_iff.1 h1
    exact ⟨⟨x, h1, rfl⟩, (key x).2 h2⟩

include ht in
theorem seat_seen (p : S12.PrimaryNode) (s : ℝ≥0) (j : ℕ) : seat (convertNode t p) s j = seat p (t.toNNReal * s) j := by
  unfold seat
  rw [remains_seen ht]
  cases remains p (t.toNNReal * s) j with
  | none => rfl
  | some y =>
    rw [Option.map_some, side_unit ht, side_unit ht]
    dsimp only
    rw [← mul_add, ← mul_add, mul_div_mul_left _ _ (inv_pos.2 ht).ne']

include ht ha hd in
theorem rank_seen {D : Set S12.Address} (hD : ∀ d ∈ D, ∃ p, nodeAt v d = some p) (d : S12.Address) (n : ℕ) : HasRank (seenBy t z a v) D d n ↔ HasRank v D d n := by
  have key : ∀ d ∈ D, Twin (affineSphere z a) t⁻¹ v d (seenBy t z a v) d := fun d hd' => by
    obtain ⟨p, hp⟩ := hD d hd'
    exact ⟨fun e => core_seen ha hd _, p, _, hp, node_there hp, perim_unit ht p⟩
  have hT : Twins (affineSphere z a) t⁻¹ v D (seenBy t z a v) D := ⟨fun d hd => ⟨d, hd, key d hd⟩, fun d hd => ⟨d, hd, key d hd⟩⟩
  constructor
  · intro h; exact (hT.rank (inv_pos.2 ht) h.1 h.1 (key d h.1) n).1 h
  · intro h; exact (hT.rank (inv_pos.2 ht) h.1 h.1 (key d h.1) n).2 h

theorem kids_after {l : Spot} : ∀ d ∈ kidsAfter v l, ∃ p, nodeAt v d = some p := by
  rintro _ ⟨i, _, _, rfl, h, _⟩; exact kid_node h

theorem kids_in {l : Spot} : ∀ d ∈ kidsIn v l, ∃ p, nodeAt v d = some p := by
  rintro _ ⟨i, _, _, rfl, h, _⟩; exact kid_node h

include ht in
theorem born_back {b : S12.Address} {i : ℕ} {k : Fin 2} {τ : ℝ≥0} : BornAt v b i k τ ↔ BornAt (seenBy t z a v) b i k (t.toNNReal⁻¹ * τ) := by
  rw [born_seen ht, time_back ht]

include ht ha hd in
theorem Tidy.seen (h : Tidy v) : Tidy (seenBy t z a v) where
  form b q hq := by
    obtain ⟨p, h1, rfl⟩ := seen_node hq
    exact h.form b p h1
  born b i q hq := by
    obtain ⟨p, h1, rfl⟩ := seen_node hq
    obtain ⟨k, τ, h2⟩ := h.born b i p h1
    exact ⟨k, _, (born_back ht).1 h2⟩
  apart b b' i i' q q' h1 h2 h3 := by
    obtain ⟨p, g1, rfl⟩ := seen_node h1
    obtain ⟨p', g2, rfl⟩ := seen_node h2
    rw [perim_unit ht, perim_unit ht] at h3
    exact h.apart _ _ _ _ _ _ g1 g2 (mul_left_cancel₀ (inv_pos.2 ht).ne' h3)
  ranked b q hq r u := by
    obtain ⟨p, h1, rfl⟩ := seen_node hq
    have h2 := h.ranked b p h1 r (t.toNNReal * u)
    have e : (b, (0 : ℝ≥0), u) = down t (b, 0, t.toNNReal * u) := by
      unfold down; rw [mul_zero, inv_mul_cancel_left₀ (Real.toNNReal_pos.2 ht).ne']
    rw [e, down_after ht, rank_seen ht ha hd kids_after]
    exact h2
  own b q hq hs j := by
    obtain ⟨p, h1, rfl⟩ := seen_node hq
    rw [remains_seen ht, mul_zero, Option.isSome_map]
    exact h.own b p h1 hs j
  passes b i k τ q q' h1 h2 hb hs j := by
    obtain ⟨p, g1, rfl⟩ := seen_node h1
    obtain ⟨c, g2, rfl⟩ := seen_node h2
    refine (h.passes b i k _ p c g1 g2 ((born_seen ht _ _ _ _).1 hb) hs j).trans ?_
    simp only [remains_seen ht, Option.isSome_map]
    refine and_congr_left fun _ => ⟨fun h u hu => h _ (mul_lt_mul_of_pos_left hu (Real.toNNReal_pos.2 ht)), fun h u hu => ?_⟩
    have h3 := h (t.toNNReal⁻¹ * u) (by rwa [inv_mul_lt_iff₀ (Real.toNNReal_pos.2 ht)])
    rwa [time_back ht] at h3

include ht ha hd in
theorem Stopped.seen {l : Spot} {m : EntryMode} {T : S12.PrimaryInput} (h : Stopped v l m T) : Stopped (seenBy t z a v) (down t l) m T := by
  obtain ⟨p, hp, h⟩ := h
  have e : t.toNNReal * (down t l).2.1 = l.2.1 := time_back ht _
  have e0 : (down t l).2.1 = 0 ↔ l.2.1 = 0 := by
    rw [← e]; simp [(Real.toNNReal_pos.2 ht).ne']
  have es : seat (convertNode t p) (down t l).2.1 = seat p l.2.1 := funext fun j => by rw [seat_seen ht, e]
  refine ⟨_, node_there hp, ?_⟩
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact .inl ⟨e0.2 h1, h2, h3, fun e => by rw [h4]; exact (tree_seen _ e).symm⟩
  · refine .inr ⟨fun h => h1 ⟨e0.1 h.1, h.2⟩, by rw [es]; exact h2, by rw [es]; exact h3, fun r => ?_⟩
    obtain ⟨d, g1, g2⟩ := h4 r
    refine ⟨d, by rw [down_after ht, rank_seen ht ha hd kids_after]; exact g1, fun e => ?_⟩
    rw [g2, rekey_named, rekey_named, tree_seen]

include ht ha hd in
theorem Swept.seen {D : Set S12.Address} (hD : ∀ d ∈ D, ∃ p, nodeAt v d = some p) {n : ℕ} {m : EntryMode} {T : S12.PrimaryInput} (h : Swept v D n m T) : Swept (seenBy t z a v) D n m T := by
  rcases h with ⟨d, p, h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · exact .inl ⟨d, _, (rank_seen ht ha hd hD d n).2 h1, node_there h2, h3, fun e => by rw [h4, tree_seen]⟩
  · exact .inr ⟨fun d h => h1 d ((rank_seen ht ha hd hD d n).1 h), h2, h3⟩

end CriticalFK.P1997
