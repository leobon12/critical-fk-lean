import CriticalFK.P2046Late
import CriticalFK.P1294Match

/-! P2143: `P2046.Gap6` (fine tables exist), the deterministic part. If the children of every caller have strictly decreasing perimeters and different
times of birth, if only finitely many cells are large, and if the children of a caller which are born between two births of a finite list are close to
each other (`Ready`), then there is a table with small balls. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2143
open I01 P2046
open P1294 (RankedJump)

/-- What is used of the limit: D a k is the cell of the child number k of a, in the chart. -/
structure Ready (v : Look) (D : S12.Address → ℕ → Set ST1.Sphere) : Prop where
  pos : ∀ a, 0 < P1295.nodePerim (v.2.1 a)
  anti : ∀ a, StrictAnti fun k => P1295.nodePerim (v.2.1 (a ++ [k]))
  time : ∀ a k, ∃ s, RankedJump (pathOf (v.2.1 a)) (lifeOf (v.2.1 a)) k s
  nest : ∀ a k j, D (a ++ [k]) j ⊆ D a k
  mesh : ∀ ε : ℝ, 0 < ε → {a : S12.Address | ∃ b k, a = b ++ [k] ∧ ¬ Small ε (D b k)}.Finite
  close : ∀ a, ∀ ε : ℝ, 0 < ε → ∃ F : Finset ℕ, ∀ k ∉ F, ∀ k' ∉ F, (∀ f ∈ F, Before v.2.1 a f k ↔ Before v.2.1 a f k') →
    ∀ x ∈ D a k, ∀ y ∈ D a k', dist x y < ε
  seen : ∀ a k i, v.2.2 (a ++ [k]) i = true → (D a k ∩ ballUnion i).Nonempty

theorem snoc_inj {a b : S12.Address} {k j : ℕ} (h : a ++ [k] = b ++ [j]) : a = b ∧ k = j := by
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  exact ⟨h1, by simpa using h2⟩

/-- A rational ball around a small set. -/
theorem ball_exists {S : Set ST1.Sphere} {δ : ℝ} (hδ : 0 < δ) (hS : ∀ x ∈ S, ∀ y ∈ S, dist x y < δ / 16) :
    ∃ B : RationalBall, 0 < B.2.2 ∧ (4 * B.2.2 : ℝ) ≤ δ ∧ S ⊆ Metric.closedBall (rationalCenter B) B.2.2 := by
  obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show δ / 8 < δ / 4 by linarith)
  have r0 : (0 : ℚ) < r := by have : (0 : ℝ) < r := by linarith
                              exact_mod_cast this
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨(0, 0, r), r0, by linarith, empty_subset _⟩
  · obtain ⟨u, hu⟩ := P591.center_dense.exists_dist_lt x (show 0 < δ / 16 by linarith)
    refine ⟨(u.1, u.2.1, r), r0, by linarith, fun y hy => ?_⟩
    have h1 : dist x (rationalCenter (u.1, u.2.1, r)) < δ / 16 := hu
    have h2 := dist_triangle y x (rationalCenter (u.1, u.2.1, r))
    exact Metric.mem_closedBall.2 (by linarith [hS y hy x hx])

variable {v : Look} {D : S12.Address → ℕ → Set ST1.Sphere}

/-- A window which holds one child only. -/
theorem window_exists (R : Ready v D) (b : S12.Address) (k : ℕ) : ∃ w : ℚ × ℚ, 0 < w.1 ∧ ∀ j,
    if j = k then (w.1 : ℝ) * P1295.nodePerim (v.2.1 b) < P1295.nodePerim (v.2.1 (b ++ [j])) ∧
      P1295.nodePerim (v.2.1 (b ++ [j])) < w.2 * P1295.nodePerim (v.2.1 b)
    else P1295.nodePerim (v.2.1 (b ++ [j])) < w.1 * P1295.nodePerim (v.2.1 b) ∨
      (w.2 : ℝ) * P1295.nodePerim (v.2.1 b) < P1295.nodePerim (v.2.1 (b ++ [j])) := by
  have hP := R.pos b
  set P := P1295.nodePerim (v.2.1 b)
  set f := fun j => P1295.nodePerim (v.2.1 (b ++ [j])) with hf
  have ha : StrictAnti f := R.anti b
  have h0 : ∀ j, 0 < f j := fun j => R.pos _
  obtain ⟨p, p1, p2⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right hP).2 (ha (Nat.lt_succ_self k)))
  have p0 : (0 : ℝ) < p := (div_pos (h0 _) hP).trans p1
  obtain ⟨u, hu, hu'⟩ : ∃ u, f k < u ∧ ∀ j < k, u ≤ f j := by
    cases k with
    | zero => exact ⟨f 0 + 1, by linarith, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k => exact ⟨f k, ha (Nat.lt_succ_self k), fun j hj => ha.antitone (Nat.le_of_lt_succ hj)⟩
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right hP).2 hu)
  refine ⟨(p, q), by exact_mod_cast p0, fun j => ?_⟩
  split_ifs with h
  · subst h
    exact ⟨(lt_div_iff₀ hP).1 p2, (div_lt_iff₀ hP).1 q1⟩
  · rcases lt_or_gt_of_ne h with h | h
    · exact .inr (((lt_div_iff₀ hP).1 q2).trans_le (hu' j h))
    · exact .inl ((ha.antitone (Nat.succ_le_of_lt h)).trans_lt ((div_lt_iff₀ hP).1 p1))

/-- Equal numbers of earlier births in a finite list: the same earlier births. -/
theorem same_births (R : Ready v D) (a : S12.Address) {L : Set ℕ} (hL : L.Finite) {j j' : ℕ}
    (h : {i | i ∈ L ∧ Before v.2.1 a i j}.ncard = {i | i ∈ L ∧ Before v.2.1 a i j'}.ncard) :
    ∀ f ∈ L, Before v.2.1 a f j ↔ Before v.2.1 a f j' := by
  choose s hs using R.time a
  have hb : ∀ i l, Before v.2.1 a i l ↔ s i < s l := fun i l => by
    constructor
    · rintro ⟨x, y, h1, h2, h3⟩
      rwa [h2.time_unique (hs i), h3.time_unique (hs l)] at h1
    · exact fun h => ⟨_, _, h, hs i, hs l⟩
  have key : ∀ {l l' : ℕ}, s l ≤ s l' → {i | i ∈ L ∧ Before v.2.1 a i l}.ncard = {i | i ∈ L ∧ Before v.2.1 a i l'}.ncard →
      {i | i ∈ L ∧ Before v.2.1 a i l} = {i | i ∈ L ∧ Before v.2.1 a i l'} := fun {l l'} hle he =>
    Set.eq_of_subset_of_ncard_le (fun i hi => ⟨hi.1, (hb _ _).2 (((hb _ _).1 hi.2).trans_le hle)⟩) he.ge (hL.subset fun i hi => hi.1)
  have he : {i | i ∈ L ∧ Before v.2.1 a i j} = {i | i ∈ L ∧ Before v.2.1 a i j'} := by
    rcases le_total (s j) (s j') with h1 | h1
    · exact key h1 h
    · exact (key h1 h.symm).symm
  exact fun f hf => ⟨fun h1 => ((Set.ext_iff.1 he f).1 ⟨hf, h1⟩).2, fun h1 => ((Set.ext_iff.1 he f).2 ⟨hf, h1⟩).2⟩

/-- **Fine tables exist.** -/
theorem table_exists (R : Ready v D) {δ : ℝ} (hδ : 0 < δ) : ∃ h, Shown h v ∧ ∀ r ∈ h, ∀ B ∈ r.2.2, (4 * B.2.2 : ℝ) ≤ δ := by
  have hε : 0 < δ / 16 := by linarith
  -- the callers with large cells, closed under parents
  obtain ⟨M, m0, m1, m2⟩ : ∃ M : Finset S12.Address, [] ∈ M ∧ (∀ a k, a ++ [k] ∈ M → a ∈ M) ∧ ∀ b k, b ++ [k] ∉ M → Small (δ / 16) (D b k) := by
    refine ⟨insert [] ((R.mesh _ hε).toFinset.biUnion fun a => a.inits.toFinset), Finset.mem_insert_self _ _, fun a k h => ?_, fun b k h => ?_⟩
    · rcases Finset.mem_insert.1 h with h | h
      · simp at h
      · obtain ⟨c, h1, h2⟩ := Finset.mem_biUnion.1 h
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨c, h1, ?_⟩)
        rw [List.mem_toFinset, List.mem_inits] at h2 ⊢
        exact (List.prefix_append _ _).trans h2
    · by_contra hn
      refine h (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨b ++ [k], (R.mesh _ hε).mem_toFinset.2 ⟨b, k, rfl, hn⟩, ?_⟩))
      rw [List.mem_toFinset, List.mem_inits]
  choose F hF using fun a => R.close a _ hε
  set A : Finset S12.Address := M ∪ M.biUnion fun a => (F a).image fun k => a ++ [k] with hA
  have a1 : ∀ a k, a ++ [k] ∈ A → a ∈ M := fun a k h => by
    rcases Finset.mem_union.1 h with h | h
    · exact m1 a k h
    · obtain ⟨b, hb, h⟩ := Finset.mem_biUnion.1 h
      obtain ⟨j, -, h⟩ := Finset.mem_image.1 h
      rw [← (snoc_inj h).1]; exact hb
  have a2 : ∀ a ∈ M, ∀ k ∈ F a, a ++ [k] ∈ A := fun a ha k hk =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_image.2 ⟨k, hk, rfl⟩⟩)
  set L : S12.Address → Set ℕ := fun a => {k | a ++ [k] ∈ A} with hLd
  have hL : ∀ a, (L a).Finite := fun a => A.finite_toSet.preimage fun k _ j _ h => (snoc_inj h).2
  -- children of one stretch are close
  have key : ∀ a ∈ A, ∀ k ∉ L a, ∀ k' ∉ L a, {i | i ∈ L a ∧ Before v.2.1 a i k}.ncard = {i | i ∈ L a ∧ Before v.2.1 a i k'}.ncard →
      ∀ x ∈ D a k, ∀ y ∈ D a k', dist x y < δ / 16 := by
    intro a ha k hk k' hk' he
    by_cases hm : a ∈ M
    · exact hF a k (fun h => hk (a2 a hm k h)) k' (fun h => hk' (a2 a hm k' h)) fun f hf => same_births R a (hL a) he f (a2 a hm f hf)
    · rcases Finset.mem_union.1 ha with h | h
      · exact absurd h hm
      obtain ⟨b, -, h⟩ := Finset.mem_biUnion.1 h
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact fun x hx y hy => m2 b j hm x (R.nest b j k hx) y (R.nest b j k' hy)
  have hball : ∀ a n, ∃ B : RationalBall, 0 < B.2.2 ∧ (4 * B.2.2 : ℝ) ≤ δ ∧ (a ∈ A → ∀ k ∉ L a, {i | i ∈ L a ∧ Before v.2.1 a i k}.ncard = n →
      D a k ⊆ Metric.closedBall (rationalCenter B) B.2.2) := by
    intro a n
    by_cases ha : a ∈ A
    · obtain ⟨B, b1, b2, b3⟩ := ball_exists (S := ⋃ k ∈ {k | k ∉ L a ∧ {i | i ∈ L a ∧ Before v.2.1 a i k}.ncard = n}, D a k) hδ (by
        intro x hx y hy
        obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 hx
        obtain ⟨k', hk', hy⟩ := mem_iUnion₂.1 hy
        exact key a ha k hk.1 k' hk'.1 (hk.2.trans hk'.2.symm) x hx y hy)
      exact ⟨B, b1, b2, fun _ k hk hn => (subset_iUnion₂_of_subset k ⟨hk, hn⟩ subset_rfl).trans b3⟩
    · obtain ⟨B, b1, b2, -⟩ := ball_exists (S := ∅) hδ (by simp)
      exact ⟨B, b1, b2, fun h => absurd h ha⟩
  choose B b1 b2 b3 using hball
  choose W w1 w2 using window_exists R
  let w : S12.Address → ℚ × ℚ := fun a => if h : ∃ b k, a = b ++ [k] then W h.choose h.choose_spec.choose else (0, 0)
  have hw : ∀ b k, w (b ++ [k]) = W b k := fun b k => by
    have h : ∃ b' k', b ++ [k] = b' ++ [k'] := ⟨b, k, rfl⟩
    obtain ⟨h1, h2⟩ := snoc_inj h.choose_spec.choose_spec
    simp only [w, dite_eq_left h]
    exact congrArg₂ W h1.symm h2.symm
  let row : S12.Address → Row := fun a => (a, w a, (List.range ((L a).ncard + 1)).map (B a))
  have hrow : ∀ r, r ∈ A.toList.map row ↔ r.1 ∈ A ∧ r = row r.1 := fun r => by
    rw [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨Finset.mem_toList.1 ha, rfl⟩
    · rintro ⟨h1, h2⟩; exact ⟨r.1, Finset.mem_toList.2 h1, h2.symm⟩
  have hin : ∀ a ∈ A, ∃ w Bs, (a, w, Bs) ∈ A.toList.map row := fun a ha => ⟨w a, (row a).2.2, (hrow (row a)).2 ⟨ha, rfl⟩⟩
  have hlist : ∀ a k, Listed (A.toList.map row) a k ↔ k ∈ L a := fun a k =>
    ⟨fun ⟨w, Bs, h⟩ => ((hrow _).1 h).1, fun h => hin _ h⟩
  refine ⟨A.toList.map row, ⟨hin _ (Finset.mem_union_left _ m0), ?_, fun r _ => R.pos _, fun a i h => ?_, fun a i p q Bs h => ?_, fun r hr => ?_, fun r hr j C hj hC => ?_⟩,
    fun r hr C hC => ?_⟩
  · rw [List.map_map]
    exact (List.map_id _).symm ▸ A.nodup_toList
  · exact hin _ (Finset.mem_union_left _ (a1 a i ((hlist a i).1 h)))
  · have h1 := congrArg (fun r : Row => r.2.1) ((hrow _).1 h).2
    have h1 : (p, q) = W a i := h1.trans (hw a i)
    have h2 := w1 a i
    have h3 := w2 a i
    rw [← h1] at h2 h3
    exact ⟨h2, h3⟩
  · obtain ⟨-, h2⟩ := (hrow _).1 hr
    rw [h2]
    refine ⟨?_, fun C hC => ?_⟩
    · simp only [row, List.length_map, List.length_range, hlist, ofPred_mem_eq]
    · obtain ⟨n, -, rfl⟩ := List.mem_map.1 hC
      exact b1 _ _
  · obtain ⟨h1, h2⟩ := (hrow _).1 hr
    rw [h2] at hC
    simp only [row, hlist] at hC hj
    rw [List.getElem?_map] at hC
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 hC
    have hn' : {i | i ∈ L r.1 ∧ Before v.2.1 r.1 i j}.ncard = n := by
      obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 hn
      rwa [List.getElem_range] at h4
    intro i hi
    by_contra hs
    obtain ⟨y, y1, y2⟩ := R.seen r.1 j i (by simpa using hs)
    exact disjoint_left.1 hi y2 (b3 r.1 n h1 j hj hn' y1)
  · obtain ⟨-, h2⟩ := (hrow _).1 hr
    rw [h2] at hC
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hC
    exact b2 _ _

end CriticalFK.P2143
#print axioms CriticalFK.P2143.table_exists
