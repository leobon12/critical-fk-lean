import CriticalFK.S21StatementsGraph

/-! D11.2-TimeNodes: blocks of full leaves, regular centers, number of nodes. -/
noncomputable section
open scoped BigOperators Classical
namespace CriticalFK.P404
open CriticalFK.S21

theorem r_pos {s : Scales} (hT : 0 < s.T) (hR : 2 ≤ s.R) (j : ℕ) : 0 < s.r j := by
  have : (0 : ℝ) < s.R := by exact_mod_cast (by omega : 0 < s.R)
  unfold Scales.r; positivity

theorem same_refl {n : ℕ} (F : Leaves n) (r : ℝ) (e : Fin n) : F.SameBlock r e e :=
  Relation.EqvGen.refl e

theorem same_node {n : ℕ} (F : Leaves n) (r : ℝ) (e : Fin n) :
    F.SameBlock r e (F.node r e) := by
  classical
  have h : (Finset.univ.filter (F.SameBlock r e)).Nonempty :=
    ⟨e, by simpa using same_refl F r e⟩
  have h2 := Finset.min'_mem _ h
  unfold Leaves.node
  simp only [h, dite_eq_left]
  simpa using h2

theorem node_eq_iff {n : ℕ} (F : Leaves n) (r : ℝ) (e f : Fin n) :
    F.node r e = F.node r f ↔ F.SameBlock r e f := by
  constructor
  · intro h
    have h1 := same_node F r e
    rw [h] at h1
    exact h1.trans _ _ _ ((same_node F r f).symm _ _)
  · intro h
    have : F.SameBlock r e = F.SameBlock r f := by
      funext x
      exact propext ⟨fun hx => (h.symm _ _).trans _ _ _ hx, fun hx => h.trans _ _ _ hx⟩
    have h1 : (Finset.univ.filter (F.SameBlock r e)).Nonempty :=
      ⟨e, by simpa using same_refl F r e⟩
    have h2 : (Finset.univ.filter (F.SameBlock r f)).Nonempty :=
      ⟨f, by simpa using same_refl F r f⟩
    unfold Leaves.node
    simp only [h2, dite_eq_left, this]

theorem node_of_close {n : ℕ} (F : Leaves n) (r : ℝ) (e f : Fin n)
    (h : |(F.time e : ℝ) - F.time f| ≤ 8 * r) : F.node r e = F.node r f :=
  (node_eq_iff F r e f).2 (.rel _ _ h)

/-- Two times in one half-open box differ by less than the width. -/
theorem box_close {r U x y : ℝ} (hr : 0 < r) (h : gridBox r U x = gridBox r U y) :
    |x - y| < r := by
  have := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sub_div, abs_div, abs_of_pos hr, div_lt_one hr] at this
  simpa using this

theorem small_radius {r : ℝ} (hr : 0 < r) {R : ℕ} (hR : 2 ≤ R) :
    0 < r / (R : ℝ) ^ 4 ∧ r / (R : ℝ) ^ 4 ≤ r / 16 := by
  have h2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have h : (16 : ℝ) ≤ (R : ℝ) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 4
  exact ⟨by positivity, div_le_div_of_nonneg_left hr.le (by norm_num) h⟩

theorem regular_block {n : ℕ} (F : Leaves n) {r : ℝ} (hr : 0 < r) {R : ℕ} (hR : 2 ≤ R)
    {j : ℕ} {e : Fin n} (he : F.RegularCenter r R j e) (f : Fin n) :
    F.node r f = F.node r e ↔ |(F.time f : ℝ) - F.time e| < r / (R : ℝ) ^ 4 := by
  obtain ⟨h0, h1⟩ := small_radius hr hR
  constructor
  · rw [node_eq_iff]
    intro h
    have key : ∀ x y, F.SameBlock r x y →
        (|(F.time x : ℝ) - F.time e| < r / (R : ℝ) ^ 4 ↔
          |(F.time y : ℝ) - F.time e| < r / (R : ℝ) ^ 4) := by
      intro x y hxy
      induction hxy with
      | rel x y h =>
        have h' : |(F.time x : ℝ) - F.time y| ≤ 8 * r := h
        rw [abs_le] at h'
        constructor
        · intro hx
          rcases he.2 y with h2 | h2
          · exact h2
          · rw [abs_lt] at hx
            rcases lt_abs.1 h2 with h3 | h3 <;> linarith
        · intro hx
          rcases he.2 x with h2 | h2
          · exact h2
          · rw [abs_lt] at hx
            rcases lt_abs.1 h2 with h3 | h3 <;> linarith
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    exact (key f e h).2 (by simpa using h0)
  · intro h
    exact node_of_close F r f e (by linarith)

theorem center_spec {n : ℕ} (F : Leaves n) (r : ℝ) (R j : ℕ) (v : Fin n)
    (h : F.Regular r R j v) :
    ∃ e, F.center r R j v = some e ∧ F.node r e = v ∧ F.RegularCenter r R j e := by
  classical
  obtain ⟨e, he⟩ := h
  have hS : (Finset.univ.filter fun e => F.node r e = v ∧ F.RegularCenter r R j e).Nonempty :=
    ⟨e, by simpa using he⟩
  have h2 := Finset.min'_mem _ hS
  refine ⟨_, by unfold Leaves.center; simp only [hS, dite_eq_left]; rfl, ?_⟩
  simpa using h2

/-- The node belonging to an occupied box. -/
theorem exists_boxNode {n : ℕ} (F : Leaves n) {r : ℝ} (hr : 0 < r) (U : ℝ) :
    ∃ ν : ℤ → Option (Fin n), ∀ e, ν (gridBox r U (F.time e)) = some (F.node r e) := by
  classical
  refine ⟨fun k => if h : ∃ e, gridBox r U (F.time e) = k then some (F.node r h.choose)
    else none, fun e => ?_⟩
  have h : ∃ f, gridBox r U (F.time f) = gridBox r U (F.time e) := ⟨e, rfl⟩
  simp only [h, dite_eq_left, Option.some.injEq]
  exact node_of_close F r _ _ (by linarith [box_close hr h.choose_spec])

theorem nodes_card_le {n : ℕ} (F : Leaves n) (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R)
    (U : ℝ) (j : ℕ) : (F.nodes (s.r j) j).card ≤ F.m s U j := by
  classical
  obtain ⟨ν, hν⟩ := exists_boxNode F (r_pos hT hR j) U
  have h : (F.nodes (s.r j) j).image some ⊆ (F.boxes s U j).image ν := by
    intro x hx
    simp only [Leaves.nodes, Leaves.boxes, Finset.mem_image] at hx ⊢
    obtain ⟨_, ⟨e, he, rfl⟩, rfl⟩ := hx
    exact ⟨_, ⟨e, he, rfl⟩, hν e⟩
  calc _ = ((F.nodes (s.r j) j).image some).card :=
        (Finset.card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ _ := (Finset.card_le_card h).trans Finset.card_image_le

theorem D11_2_TimeNodes_of : CriticalFK.S21.D11_2_TimeNodes := by
  intro n F s hT hR U j
  have hr := r_pos hT hR j
  refine ⟨nodes_card_le F s hT hR U j, fun e f h => ?_, fun e he f => ⟨fun h => ?_, fun h => ?_⟩,
    fun v hv => ?_⟩
  · by_contra h2
    exact h (node_of_close F _ e f (not_lt.1 h2))
  · exact (regular_block F hr hR he f).1 h
  · rcases he.2 f with h2 | h2
    · exact absurd ((regular_block F hr hR he f).2 h2) h
    · exact h2
  · obtain ⟨e, h1, _, h3⟩ := center_spec F _ _ _ _ hv
    exact ⟨e, h1, h3⟩

end CriticalFK.P404
