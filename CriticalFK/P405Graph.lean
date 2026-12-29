import CriticalFK.S21StatementsGraph

/-! P405: D11.2-Graph, SelectedWalls and U11.2-Selection (pp. 201, 202).
All three are deterministic and proved without hypotheses. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P405
open CriticalFK.S21

/-! ### Blocks of leaves -/

theorem sameBlock_node {n : ℕ} (F : Leaves n) (r : ℝ) (e : Fin n) :
    F.SameBlock r e (F.node r e) := by
  have h : (Finset.univ.filter (F.SameBlock r e)).Nonempty :=
    ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.EqvGen.refl e⟩⟩
  have hm := Finset.min'_mem _ h
  have he : F.node r e = (Finset.univ.filter (F.SameBlock r e)).min' h := by
    simp only [Leaves.node]
    rw [dite_eq_left h]
  rw [he]
  exact (Finset.mem_filter.1 hm).2

theorem node_eq_of_sameBlock {n : ℕ} (F : Leaves n) (r : ℝ) {e f : Fin n}
    (h : F.SameBlock r e f) : F.node r e = F.node r f := by
  have hS : (Finset.univ.filter (F.SameBlock r e)) = Finset.univ.filter (F.SameBlock r f) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => .trans _ _ _ (.symm _ _ h) hx, fun hx => .trans _ _ _ h hx⟩
  have hf : (Finset.univ.filter (F.SameBlock r f)).Nonempty :=
    ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.EqvGen.refl f⟩⟩
  simp only [Leaves.node, hS]
  rw [dite_eq_left hf, dite_eq_left hf]

theorem sameBlock_of_node_eq {n : ℕ} (F : Leaves n) (r : ℝ) {e f : Fin n}
    (h : F.node r e = F.node r f) : F.SameBlock r e f :=
  .trans _ _ _ (sameBlock_node F r e) (h ▸ .symm _ _ (sameBlock_node F r f))

/-- Different blocks are more than `8 r` apart. -/
theorem gap_of_node_ne {n : ℕ} (F : Leaves n) (r : ℝ) {e f : Fin n}
    (h : F.node r e ≠ F.node r f) : 8 * r < |(F.time e : ℝ) - F.time f| := by
  by_contra hc
  exact h (node_eq_of_sameBlock F r (.rel _ _ (not_lt.1 hc)))

/-- The whole block of a regular center lies in its core. -/
theorem near_center {n : ℕ} (F : Leaves n) {r : ℝ} (hr : 0 < r) {R : ℕ} (hR : 1 ≤ R)
    {j : ℕ} {e : Fin n} (he : F.RegularCenter r R j e) {f : Fin n}
    (hf : F.node r f = F.node r e) : |(F.time f : ℝ) - F.time e| < r / (R : ℝ) ^ 4 := by
  have hR4 : (1 : ℝ) ≤ (R : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hR)
  have hle : r / (R : ℝ) ^ 4 ≤ r := div_le_self hr.le hR4
  have step : ∀ a b, |(F.time a : ℝ) - F.time b| ≤ 8 * r →
      |(F.time a : ℝ) - F.time e| < r / (R : ℝ) ^ 4 →
      |(F.time b : ℝ) - F.time e| < r / (R : ℝ) ^ 4 := by
    intro a b hab ha
    rcases he.2 b with h | h
    · exact h
    · have h3 := abs_sub_le (F.time b : ℝ) (F.time a) (F.time e)
      rw [abs_sub_comm (F.time b : ℝ) (F.time a)] at h3
      linarith
  have key : ∀ a b, F.SameBlock r a b →
      (|(F.time a : ℝ) - F.time e| < r / (R : ℝ) ^ 4 ↔
        |(F.time b : ℝ) - F.time e| < r / (R : ℝ) ^ 4) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      exact ⟨step a b h, step b a (by rw [abs_sub_comm]; exact h)⟩
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  refine (key f e (sameBlock_of_node_eq F r hf)).2 ?_
  simpa using div_pos hr (lt_of_lt_of_le one_pos hR4)

/-! ### Components -/

theorem component_eq_of_connected {n m : ℕ} (D : EqualityData n m) (r : ℝ) (j : ℕ)
    {u w : Fin n} (hw : w ∈ D.leaves.nodes r j) (h : D.Connected r j u w) :
    D.component r j u = D.component r j w := by
  have hS : (D.leaves.nodes r j).filter (D.Connected r j u) =
      (D.leaves.nodes r j).filter (D.Connected r j w) := by
    ext x
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ =>
      ⟨fun hx => .trans _ _ _ (.symm _ _ h) hx, fun hx => .trans _ _ _ h hx⟩
  have hn : ((D.leaves.nodes r j).filter (D.Connected r j w)).Nonempty :=
    ⟨w, Finset.mem_filter.2 ⟨hw, Relation.EqvGen.refl w⟩⟩
  simp only [EqualityData.component, hS]
  rw [dite_eq_left hn, dite_eq_left hn]

theorem component_has_base {n m J : ℕ} (D : EqualityData n m) (hD : D.Valid J)
    (r : ℝ) (j : ℕ) : ∀ v ∈ D.components r j, ∃ e ∈ D.bases,
      D.component r j (D.leaves.node r e) = v := by
  obtain ⟨-, hbase, hrow, hcov⟩ := hD
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hw
  by_cases hb : e ∈ D.bases
  · exact ⟨e, hb, rfl⟩
  · obtain ⟨a, rfl⟩ := hcov e hb
    refine ⟨(D.row a).source, (hrow a).1, component_eq_of_connected D r j hw ?_⟩
    refine .rel _ _ ⟨a, ?_, rfl, rfl⟩
    rw [(hrow a).2]
    exact (Finset.mem_filter.1 he).2

/-- D11.2-Graph, p. 201. -/
theorem D11_2_Graph_of : CriticalFK.S21.D11_2_Graph := by
  intro n m J D hD r j _ _
  have hB := component_has_base D hD r j
  have hsub : D.singletons r j ⊆ D.components r j := Finset.filter_subset _ _
  have hcard : D.u r j ≤ (D.components r j).card := Finset.card_le_card hsub
  have hcomp : (D.components r j).card ≤ (D.leaves.nodes r j).card := Finset.card_image_le
  have hbases : (D.components r j).card ≤ D.bases.card := by
    refine (Finset.card_le_card (t := D.bases.image
      fun e => D.component r j (D.leaves.node r e)) ?_).trans Finset.card_image_le
    intro v hv
    obtain ⟨e, he, h⟩ := hB v hv
    exact Finset.mem_image.2 ⟨e, he, h⟩
  have hsum : (D.leaves.nodes r j).card =
      ∑ v ∈ D.components r j, D.componentSize r j v := by
    have := Finset.card_eq_sum_card_image (D.component r j) (D.leaves.nodes r j)
    simpa only [EqualityData.components, EqualityData.componentSize] using this
  have hpos : ∀ v ∈ D.components r j, 1 ≤ D.componentSize r j v := by
    intro v hv
    obtain ⟨w, hw, h⟩ := Finset.mem_image.1 hv
    exact Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨hw, h⟩⟩
  have hsplit := Finset.sum_sdiff (f := fun v => D.componentSize r j v) hsub
  have hone : ∑ v ∈ D.singletons r j, D.componentSize r j v = D.u r j := by
    have h1 : ∀ v ∈ D.singletons r j, D.componentSize r j v = 1 :=
      fun v hv => (Finset.mem_filter.1 hv).2
    rw [Finset.sum_congr rfl h1]
    simp [EqualityData.u]
  have htwo : 2 * (D.components r j \ D.singletons r j).card ≤
      ∑ v ∈ D.components r j \ D.singletons r j, D.componentSize r j v := by
    rw [mul_comm, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun v hv => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
    have h3 := hpos v h1
    have h4 : D.componentSize r j v ≠ 1 := fun h => h2 (Finset.mem_filter.2 ⟨h1, h⟩)
    omega
  have hsd : (D.components r j \ D.singletons r j).card = D.c r j :=
    Finset.card_sdiff_of_subset hsub
  rw [hsd] at htwo
  refine ⟨hB, ?_, ?_, ?_⟩
  · simp only [EqualityData.c]; omega
  · simp only [EqualityData.v]; omega
  · simp only [EqualityData.v]; omega

/-! ### Walls of the selected row -/

theorem selectedRow_spec {n m : ℕ} (D : EqualityData n m) (s : Scales) (j : ℕ)
    (v : Fin n) (e : Fin m) (h : D.selectedRow s j v = some e) :
    j ≤ (D.row e).depth ∧ (D.row e).width ≤ s.P (j + 1) ∧
    D.leaves.node (s.r j) (D.row e).source ≠ D.leaves.node (s.r j) (D.row e).target ∧
    (D.leaves.node (s.r j) (D.row e).source = v ∨
      D.leaves.node (s.r j) (D.row e).target = v) := by
  simp only [EqualityData.selectedRow] at h
  split_ifs at h with hS
  have hm := Finset.min'_mem _ hS
  rw [Option.some.inj h] at hm
  exact (Finset.mem_filter.1 hm).2

theorem center_spec {n : ℕ} (F : Leaves n) (r : ℝ) (R j : ℕ) (v : Fin n)
    (h : F.Regular r R j v) : ∃ c, F.center r R j v = some c ∧
      F.node r c = v ∧ F.RegularCenter r R j c := by
  obtain ⟨e, he⟩ := h
  have hS : (Finset.univ.filter fun e => F.node r e = v ∧ F.RegularCenter r R j e).Nonempty :=
    ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
  refine ⟨_, ?_, (Finset.mem_filter.1 (Finset.min'_mem _ hS)).2⟩
  simp only [Leaves.center]
  rw [dite_eq_left hS]

/-- A wall between `t` and `q`, far apart, gives the one-sided test at `t`. -/
theorem positiveBit_of_wall (X : ℤ → Fin 2 → ℤ) (t q : ℤ) (c : Fin 2) (w P r i : ℝ)
    (hr : 0 < r) (hi : 0 ≤ i) (hw : w ≤ P) (hgap : 8 * r < |(t : ℝ) - q|)
    (hwall : ∀ x : ℤ, min t q ≤ x → x ≤ max t q → (X t c : ℝ) - w ≤ X x c) :
    PositiveBit X t ⟨c, decide (t < q)⟩ i (r / 2) P := by
  intro u hu1 hu2
  have hu0 : 0 ≤ u := by exact_mod_cast hi.trans hu1
  have hu : (u : ℝ) < |(t : ℝ) - q| := by linarith
  have hu' : u < |t - q| := by exact_mod_cast hu
  have hx : (X t c : ℝ) - w ≤ X (t + (Bit.sign ⟨c, decide (t < q)⟩) * u) c := by
    by_cases h : t < q
    · rw [abs_of_neg (by omega)] at hu'
      apply hwall <;> simp only [Bit.sign, h, decide_true, ite_true] <;> omega
    · rw [abs_of_nonneg (by omega)] at hu'
      apply hwall <;> simp only [Bit.sign, h, decide_false, Bool.false_eq_true, ite_false] <;> omega
  show -P ≤ (X (t + (Bit.sign ⟨c, decide (t < q)⟩) * u) c : ℝ) - X t c
  linarith

/-- Necessary wall at the endpoint of the selected row, pp. 201, 202. -/
theorem SelectedWalls_of : CriticalFK.S21.SelectedWalls := by
  intro n m D X s hR hT hrows j v e hreg hsel
  obtain ⟨-, hw, hne, hor⟩ := selectedRow_spec D s j v e hsel
  obtain ⟨ce, hce, hcv, hcr⟩ := center_spec D.leaves _ _ _ _ hreg
  have hR0 : (0 : ℝ) < s.R := by exact_mod_cast (by omega : 0 < s.R)
  have hr : ∀ k, 0 < s.r k := fun k => div_pos hT (pow_pos hR0 k)
  have hi : 0 ≤ 4 * s.r (j + 1) := by linarith [hr (j + 1)]
  have hgap := gap_of_node_ne D.leaves (s.r j) hne
  have hrow := (hrows e).2
  have hnear : ∀ f, D.leaves.node (s.r j) f = v →
      |(D.leaves.time f : ℝ) - D.leaves.time ce| < s.r j / (s.R : ℝ) ^ 4 := fun f hf =>
    near_center D.leaves (hr j) (by omega) hcr (hf.trans hcv.symm)
  by_cases hs : D.leaves.node (s.r j) (D.row e).source = v
  · simp only [hs, ite_true]
    exact ⟨positiveBit_of_wall X _ _ _ _ _ _ _ (hr j) hi hw hgap
      fun x h1 h2 => (hrow x h1 h2).1, ce, hce, hnear _ hs⟩
  · have ht := hor.resolve_left hs
    simp only [hs, ite_false]
    refine ⟨positiveBit_of_wall X _ _ _ _ _ _ _ (hr j) hi hw
      (by rw [abs_sub_comm]; exact hgap) fun x h1 h2 => (hrow x ?_ ?_).2, ce, hce, hnear _ ht⟩
    · rwa [min_comm]
    · rwa [max_comm]

/-! ### Ordered selection -/

/-- U11.2-Selection, p. 202. -/
theorem U11_2_Selection_of : CriticalFK.S21.U11_2_Selection := by
  intro n m D s j v qualifies
  constructor
  · simp only [selectedBase]
    split_ifs with h
    · simp only [false_iff, not_not]
      obtain ⟨e, he⟩ := h
      exact ⟨e, Finset.mem_filter.1 he⟩
    · simp only [true_iff]
      rintro ⟨e, he⟩
      exact h ⟨e, Finset.mem_filter.2 he⟩
  · intro e h
    simp only [selectedBase] at h
    split_ifs at h with hS
    have hm := Finset.min'_mem _ hS
    rw [Option.some.inj h] at hm
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hm
    refine ⟨h1, h2, h3, fun f hf hq hv => ?_⟩
    rw [← Option.some.inj h]
    exact Finset.min'_le _ f (Finset.mem_filter.2 ⟨hf, hq, hv⟩)

end CriticalFK.P405
