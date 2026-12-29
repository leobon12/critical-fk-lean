import CriticalFK.P1663Induct

/-! P1663: the possible targets of a query, seen from its source. A window is a fixed interval of positive length, so for a large
perimeter it is wide. The targets of a query are a union of finitely many such sets. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1663
open I01 P1193 S48

/-- Window `[c,d]`, seen from the slot `s`. -/
def view (k s : ℕ) (c d : ℝ) : Set ℕ := {t | t < k ∧ c ≤ (((t + s) % k : ℕ) : ℝ) / k ∧ (((t + s) % k : ℕ) : ℝ) / k ≤ d}

/-- What is known of a window at the perimeter `k`. -/
def Seen (ρ : ℝ) (k : ℕ) (W : Set ℕ) : Prop := ∃ E, Wide ρ k E ∧ ∀ t, 0 < t → t < k → (t ∈ W ↔ t ∈ E)

/-- What is known of `n` windows at the perimeter `k`. -/
def SeenN (n : ℕ) (ρ : ℝ) (k : ℕ) (W : Set ℕ) : Prop := ∃ E, Broad ρ k n E ∧ ∀ t, 0 < t → t < k → (t ∈ W ↔ t ∈ E)

theorem mod_cases {k s t : ℕ} (hs : s < k) (ht : t < k) :
    (t + s < k ∧ (t + s) % k = t + s) ∨ (k ≤ t + s ∧ (t + s) % k = t + s - k) := by
  rcases lt_or_ge (t + s) k with h | h
  · exact .inl ⟨h, Nat.mod_eq_of_lt h⟩
  · exact .inr ⟨h, by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]⟩

/-- An interval of positive length, cut at the source. -/
theorem seen_interval {v c d : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → Seen ρ k (view k ⌊v * k⌋₊ c d) := by
  let g0 : ℝ := if v < d then d - max c v else 1
  let g1 : ℝ := if c < v then min d v - c else 1
  have hg0 : 0 < g0 := by
    simp only [g0]
    split_ifs with h
    · exact sub_pos.2 (max_lt hcd h)
    · exact one_pos
  have hg1 : 0 < g1 := by
    simp only [g1]
    split_ifs with h
    · exact sub_pos.2 (lt_min hcd h)
    · exact one_pos
  have hg : 0 < min g0 g1 := lt_min hg0 hg1
  refine ⟨min g0 g1 / 2, by positivity, ⌈6 / min g0 g1⌉₊ + 1, fun k hk => ?_⟩
  have hk0 : 0 < k := by omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hbig : 6 ≤ min g0 g1 * k := by
    have := (Nat.le_ceil (6 / min g0 g1)).trans (Nat.cast_le (α := ℝ).2 ((Nat.le_succ _).trans hk))
    rwa [div_le_iff₀' hg] at this
  have b0 : min g0 g1 * k ≤ g0 * k := mul_le_mul_of_nonneg_right (min_le_left _ _) hk'.le
  have b1 : min g0 g1 * k ≤ g1 * k := mul_le_mul_of_nonneg_right (min_le_right _ _) hk'.le
  set s := ⌊v * k⌋₊ with hsdef
  have f1 : (s : ℝ) ≤ v * k := Nat.floor_le (by positivity)
  have f2 : v * k < s + 1 := Nat.lt_floor_add_one _
  have hs : s < k := by
    have : (s:ℝ) < k := by nlinarith
    exact_mod_cast this
  have hd0 : 0 < d := hc.trans_lt hcd
  -- the slots of the window are `Y0 ≤ y < Y1`
  set Y0 := ⌈c * k⌉₊ with hY0
  set Y1 := min k (⌊d * k⌋₊ + 1) with hY1
  have e1 : (Y0:ℝ) < c * k + 1 := Nat.ceil_lt_add_one (by positivity)
  have e2 : d * k ≤ Y1 := by
    rw [hY1, Nat.cast_min, le_min_iff]
    refine ⟨by nlinarith, ?_⟩
    push_cast; exact (Nat.lt_floor_add_one _).le
  have hY1k : Y1 ≤ k := min_le_left _ _
  have hmem : ∀ y : ℕ, y < k → ((c ≤ (y:ℝ) / k ∧ (y:ℝ) / k ≤ d) ↔ Y0 ≤ y ∧ y < Y1) := fun y hy => by
    rw [le_div_iff₀ hk', div_le_iff₀ hk', hY0, Nat.ceil_le, hY1, lt_min_iff, Nat.lt_succ_iff, Nat.le_floor_iff (by positivity)]
    tauto
  let A : Fin 2 → ℕ := ![max Y0 s - s, Y0 + k - s]
  let B : Fin 2 → ℕ := ![if v < d then Y1 - s else 0, if c < v then min Y1 s + k - s else 0]
  have p0 : v < d → s ≤ Y1 ∧ min g0 g1 / 2 * k ≤ ((Y1 - s : ℕ) : ℝ) - ((max Y0 s - s : ℕ) : ℝ) := fun h => by
    have h1 : (s:ℝ) ≤ Y1 := by nlinarith
    have h1' : s ≤ Y1 := by exact_mod_cast h1
    refine ⟨h1', ?_⟩
    have b0' : min g0 g1 * k ≤ (d - max c v) * k := by rwa [show g0 = d - max c v from ite_eq_left h] at b0 ⊢
    rw [Nat.cast_sub h1', Nat.cast_sub (le_max_right _ _), Nat.cast_max]
    have h2 : max (Y0:ℝ) s ≤ max c v * k + 1 := by
      refine max_le ?_ ?_
      · have := mul_le_mul_of_nonneg_right (le_max_left c v) hk'.le; linarith
      · have := mul_le_mul_of_nonneg_right (le_max_right c v) hk'.le; linarith
    nlinarith
  have p1 : c < v → min g0 g1 / 2 * k ≤ ((min Y1 s + k - s : ℕ) : ℝ) - ((Y0 + k - s : ℕ) : ℝ) := fun h => by
    have b1' : min g0 g1 * k ≤ (min d v - c) * k := by rwa [show g1 = min d v - c from ite_eq_left h] at b1 ⊢
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    have h2 : min d v * k - 1 ≤ min (Y1:ℝ) s := by
      refine le_min ?_ ?_
      · have := mul_le_mul_of_nonneg_right (min_le_left d v) hk'.le; linarith
      · have := mul_le_mul_of_nonneg_right (min_le_right d v) hk'.le; linarith
    nlinarith
  have hpos : 0 < min g0 g1 / 2 * k := by positivity
  refine ⟨arcs A B, ⟨A, B, rfl, fun i => ?_, ?_⟩, fun t h0 ht => ?_⟩
  · fin_cases i
    · change (if v < d then Y1 - s else 0) ≤ k ∧ ((if v < d then Y1 - s else 0) ≤ max Y0 s - s ∨
        min g0 g1 / 2 * k ≤ (((if v < d then Y1 - s else 0 : ℕ)) : ℝ) - ((max Y0 s - s : ℕ) : ℝ))
      split_ifs with h
      · exact ⟨by omega, .inr (p0 h).2⟩
      · exact ⟨Nat.zero_le _, .inl (Nat.zero_le _)⟩
    · change (if c < v then min Y1 s + k - s else 0) ≤ k ∧ ((if c < v then min Y1 s + k - s else 0) ≤ Y0 + k - s ∨
        min g0 g1 / 2 * k ≤ (((if c < v then min Y1 s + k - s else 0 : ℕ)) : ℝ) - ((Y0 + k - s : ℕ) : ℝ))
      split_ifs with h
      · exact ⟨by omega, .inr (p1 h)⟩
      · exact ⟨Nat.zero_le _, .inl (Nat.zero_le _)⟩
  · by_cases h : v < d
    · refine ⟨0, ?_⟩
      change max Y0 s - s < (if v < d then Y1 - s else 0)
      rw [ite_eq_left h]
      have := (p0 h).2
      have h2 : ((max Y0 s - s : ℕ) : ℝ) < ((Y1 - s : ℕ) : ℝ) := by linarith
      exact_mod_cast h2
    · have h' : c < v := hcd.trans_le (not_lt.1 h)
      refine ⟨1, ?_⟩
      change Y0 + k - s < (if c < v then min Y1 s + k - s else 0)
      rw [ite_eq_left h']
      have := p1 h'
      have h2 : ((Y0 + k - s : ℕ) : ℝ) < ((min Y1 s + k - s : ℕ) : ℝ) := by linarith
      exact_mod_cast h2
  · have hE : t ∈ arcs A B ↔ (max Y0 s - s ≤ t ∧ t < (if v < d then Y1 - s else 0)) ∨
        (Y0 + k - s ≤ t ∧ t < (if c < v then min Y1 s + k - s else 0)) := by
      change (∃ i, A i ≤ t ∧ t < B i) ↔ _
      rw [Fin.exists_fin_two]; rfl
    -- if the source is not before `d`, there is nothing after it; similarly for `c`
    have q0 : ¬ v < d → Y1 ≤ s + 1 := fun h => by
      have h1 : ⌊d * k⌋₊ ≤ s := Nat.floor_mono (mul_le_mul_of_nonneg_right (not_lt.1 h) hk'.le)
      omega
    have q1 : ¬ c < v → s ≤ Y0 := fun h => by
      have h1 : (s:ℝ) ≤ Y0 := f1.trans ((mul_le_mul_of_nonneg_right (not_lt.1 h) hk'.le).trans (Nat.le_ceil _))
      exact_mod_cast h1
    have hy := hmem ((t + s) % k) (Nat.mod_lt _ hk0)
    rw [hE]
    unfold view
    rw [mem_ofPred_eq, hy]
    rcases mod_cases hs ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> split_ifs with h3 h4 h4 <;>
      first | omega | (have := q0 h3; omega) | (have := q1 h4; omega)

/-- Finitely many windows. -/
theorem seen_windows {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) : ∀ ws : List (ℝ × ℝ),
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → SeenN ws.length ρ k
      {t | t < k ∧ ∃ w ∈ ws, 0 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 1 ∧ w.1 ≤ (((t + ⌊v * k⌋₊) % k : ℕ) : ℝ) / k ∧ (((t + ⌊v * k⌋₊) % k : ℕ) : ℝ) / k ≤ w.2}
  | [] => ⟨1, one_pos, 0, fun k _ => ⟨∅, rfl, fun t _ _ => by simp⟩⟩
  | w :: ws => by
    obtain ⟨ρ, hρ, K, hK⟩ := seen_windows hv hv1 ws
    by_cases hw : 0 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 1
    · obtain ⟨ρ', hρ', K', hK'⟩ := seen_interval hv hv1 hw.1 hw.2.1 hw.2.2
      refine ⟨min ρ' ρ, lt_min hρ' hρ, max K' K, fun k hk => ?_⟩
      obtain ⟨F, hF, h1⟩ := hK' k (le_of_max_le_left hk)
      obtain ⟨G, hG, h2⟩ := hK k (le_of_max_le_right hk)
      refine ⟨F ∪ G, ⟨F, G, rfl, .inr (hF.mono (min_le_left _ _)), hG.mono (min_le_right _ _)⟩, fun t h0 ht => ?_⟩
      rw [mem_union, ← h1 t h0 ht, ← h2 t h0 ht]
      simp only [view, mem_ofPred_eq, List.mem_cons, exists_eq_or_imp]
      tauto
    · refine ⟨ρ, hρ, K, fun k hk => ?_⟩
      obtain ⟨G, hG, h2⟩ := hK k hk
      refine ⟨G, ⟨∅, G, by simp, .inl rfl, hG⟩, fun t h0 ht => ?_⟩
      rw [← h2 t h0 ht]
      simp only [mem_ofPred_eq, List.mem_cons, exists_eq_or_imp]
      tauto

/-- The source of a query is at a fixed relative place. -/
theorem source_eq (u : ℝ) : ∃ v : ℝ, 0 ≤ v ∧ v < 1 ∧ ∀ k : ℕ, 0 < k → ((cyclicSlot k u).map Fin.val).getD 0 = ⌊v * k⌋₊ := by
  by_cases hu : 0 ≤ u
  · refine ⟨Int.fract u, Int.fract_nonneg u, Int.fract_lt_one u, fun k hk => ?_⟩
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    simp only [cyclicSlot, dite_eq_left hk, Option.map_some, Option.getD_some]
    have h1 : u * k = Int.fract u * k + ((⌊u⌋₊ * k : ℕ) : ℝ) := by
      have h2 : (⌊u⌋₊ : ℝ) = ⌊u⌋ := natCast_floor_eq_intCast_floor hu
      push_cast; rw [h2, ← add_mul, Int.fract_add_floor]
    rw [h1, Nat.floor_add_natCast (mul_nonneg (Int.fract_nonneg u) hk'.le), Nat.add_mul_mod_self_right]
    refine Nat.mod_eq_of_lt ?_
    rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg u) hk'.le)]
    nlinarith [Int.fract_lt_one u]
  · refine ⟨0, le_rfl, one_pos, fun k hk => ?_⟩
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    simp only [cyclicSlot, dite_eq_left hk, Option.map_some, Option.getD_some, zero_mul, Nat.floor_zero]
    rw [Nat.floor_of_nonpos (by nlinarith), Nat.zero_mod]

/-- **Targets of a query**, for a large perimeter. -/
theorem seen_aims (q : ℕ) : ∃ n : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → SeenN (n+1) ρ k (aims k q) := by
  cases q with
  | zero =>
    refine ⟨0, 1, one_pos, 1, fun k hk => ⟨Iio k, ⟨Iio k, ∅, by simp, .inr ⟨fun _ => 0, fun _ => k, ?_, fun i => ⟨le_rfl, .inr ?_⟩, 0, (by omega : 0 < k)⟩, rfl⟩,
      fun t _ _ => Iff.rfl⟩⟩
    · ext t; simp [arcs]
    · simp
  | succ j =>
    obtain ⟨v, hv, hv1, h⟩ := source_eq (diskEntryQuery j).1
    obtain ⟨ρ, hρ, K, hK⟩ := seen_windows hv hv1 (diskEntryQuery j).2
    refine ⟨(diskEntryQuery j).2.length, ρ, hρ, K + 1, fun k hk => ?_⟩
    obtain ⟨E, hE, h1⟩ := hK k (by omega)
    refine ⟨E, ⟨∅, E, by simp, .inl rfl, hE⟩, fun t h0 ht => ?_⟩
    rw [← h1 t h0 ht, ← h k (by omega)]
    rfl

end CriticalFK.P1663
