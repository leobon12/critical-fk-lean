import CriticalFK.P1997Node

/-! P1997: the labels of a child which is cut off after the stop, seen from two callers which are the same from there on. Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1997
open I01 P701 P598 P1996

section
variable {v v' : SurfaceInput} (hv : Tidy v) (hv' : Tidy v') {a a' : S12.Address} {s s' : ℝ≥0} {p p' : S12.PrimaryNode} (hp : nodeAt v a = some p) (hp' : nodeAt v' a' = some p')
  (hs : ∀ (k : Fin 2) (u : ℝ≥0), ((s + u : ℝ≥0) : ℝ≥0∞) < lifeOf p → sideOf p k (s + u) = sideOf p' k (s' + u)) (hk : ∀ k, kept p s k = kept p' s' k)

include hk in
/-- Labels with the same number have the same place. -/
theorem left_place {k j : ℕ} (h : left p s k = some j) : ∃ j' z, left p' s' k = some j' ∧ remains p s j = some z ∧ remains p' s' j' = some z := by
  have h1 := hk k
  rw [kept_eq, kept_eq] at h1
  change (left p s k).bind _ = (left p' s' k).bind _ at h1
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (nth_iff.1 h).1
  rw [h, Option.bind_some, hz] at h1
  obtain ⟨j', h2, h3⟩ := Option.bind_eq_some_iff.1 h1.symm
  exact ⟨j', z, h2, hz, h3⟩

include hk in
theorem left_some (k : ℕ) : (left p s k).isSome = (left p' s' k).isSome := by
  cases h : left p s k with
  | some j => obtain ⟨j', z, h1, -⟩ := left_place hk h; rw [h1]; rfl
  | none =>
    cases h' : left p' s' k with
    | none => rfl
    | some j' => obtain ⟨j, z, h1, -⟩ := left_place (fun k => (hk k).symm) h'; rw [h] at h1; cases h1

section Child
variable {i i' : ℕ} {k : Fin 2} {u : ℝ≥0} (hu : 0 < u) (hb : BornAt v a i k (s + u)) (hb' : BornAt v' a' i' k (s' + u)) {c c' : S12.PrimaryNode}
  (q1 : ∀ j, labelOf c j < 1 ↔ (∀ r < s + u, (remains p r j).isSome) ∧ ¬ (remains p (s + u) j).isSome)
  (q2 : ∀ j, labelOf c' j < 1 ↔ (∀ r < s' + u, (remains p' r j).isSome) ∧ ¬ (remains p' (s' + u) j).isSome)

include hp hs hk hb q1 q2 in
/-- Labels with the same number go to the two children together. -/
theorem label_key (n j j' : ℕ) (hj : left p s n = some j) (hj' : left p' s' n = some j') : labelOf c j < 1 ↔ labelOf c' j' < 1 := by
    have hlt : ((s + u : ℝ≥0) : ℝ≥0∞) < lifeOf p := by
      obtain ⟨p0, _, h1, -, -, -, h2, -⟩ := hb
      rw [hp] at h1; cases h1; exact h2
    obtain ⟨j0, z, h1, h2, h3⟩ := left_place hk hj
    rw [hj'] at h1; cases h1
    have later (r : ℝ≥0) (hr : r ≤ u) : (remains p (s + r) j).isSome ↔ (remains p' (s' + r) j').isSome := by
      rw [remains_later h2, remains_later h3]
      refine forall₂_congr fun w hw => ?_
      have h4 : ((s + w : ℝ≥0) : ℝ≥0∞) < lifeOf p := lt_of_le_of_lt (by exact_mod_cast add_le_add_right (hw.trans hr) s) hlt
      rw [hs 0 w h4, hs 1 w h4]
    rw [q1, q2, later u le_rfl]
    refine and_congr_left fun _ => ?_
    have side {q : S12.PrimaryNode} {r₀ : ℝ≥0} {l : ℕ} (h0 : (remains q r₀ l).isSome) : (∀ r < r₀ + u, (remains q r l).isSome) ↔ ∀ r < u, (remains q (r₀ + r) l).isSome := by
      refine ⟨fun h r hr => h _ (add_lt_add_right hr r₀), fun h r hr => ?_⟩
      rcases le_total r r₀ with h5 | h5
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h0
        rw [remains_mono h5 hy]; rfl
      · obtain ⟨y, rfl⟩ := exists_add_of_le h5
        exact h y (lt_of_add_lt_add_left hr)
    rw [side (by rw [h2]; rfl), side (by rw [h3]; rfl)]
    exact forall₂_congr fun r hr => later r hr.le

include hu hk q1 q2 in
/-- Positions of the labels at a node below the two children. -/
theorem label_below {w w' : S12.PrimaryNode} (key : ∀ n j j', left p s n = some j → left p' s' n = some j' → (labelOf c j < 1 ↔ labelOf c' j' < 1))
    (o1 : ∀ j, ¬ labelOf c j < 1 → labelOf w j = 1) (o2 : ∀ j, ¬ labelOf c' j < 1 → labelOf w' j = 1)
    (g4 : relabel (transmitted c.2.2.2.2.2.2.2.1) (ordered (labelOf w)).1 = relabel (transmitted c'.2.2.2.2.2.2.2.1) (ordered (labelOf w')).1) (n : ℕ) :
    (left p s n).map (labelOf w) = (left p' s' n).map (labelOf w') := by
    cases hj : left p s n with
    | none =>
      have h1 := left_some hk n
      rw [hj] at h1
      cases hj' : left p' s' n with
      | none => rfl
      | some _ => rw [hj'] at h1; cases h1
    | some j =>
      obtain ⟨j', z, hj', h2, h3⟩ := left_place hk hj
      rw [hj', Option.map_some, Option.map_some]
      by_cases hr : labelOf c j < 1
      · obtain ⟨q, h4, h5⟩ := nth_same (S := fun j => (remains p s j).isSome) (S' := fun j => (remains p' s' j).isSome) (A := fun j => onRim (c.2.2.2.2.2.2.2.1 j)) (A' := fun j => onRim (c'.2.2.2.2.2.2.2.1 j))
          (fun j h => ((q1 j).1 ((rim_iff c j).1 h)).1 s (lt_add_of_pos_right s hu)) (fun j h => ((q2 j).1 ((rim_iff c' j).1 h)).1 s' (lt_add_of_pos_right s' hu))
          (left_some hk) (fun n j j' h h' => by rw [rim_iff, rim_iff]; exact key n j j' h h') hj hj' ((rim_iff c j).2 hr)
        have h6 := pull_back g4 q
        rw [transmitted_eq, transmitted_eq, h4, h5] at h6
        exact h6
      · have hr' := (key n j j' hj hj').not.1 hr
        rw [o1 j hr, o2 j' hr']
end Child
end

end CriticalFK.P1997
