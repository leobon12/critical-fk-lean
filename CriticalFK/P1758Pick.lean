import CriticalFK.P1602Gaps

/-! P1758: choice of an index by one uniform number (inverse distribution function), jointly measurable. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1758
open CriticalFK.I01

/-- Partial sums exceed the level u times the whole sum. -/
def Hit (w : ℕ → ℝ≥0∞) (u : ℝ) (n : ℕ) : Prop := ENNReal.ofReal u * ∑' k, w k < ∑ k ∈ Finset.range (n+1), w k

theorem hit_total (w : ℕ → ℝ≥0∞) (u : ℝ) : ∃ n, Hit w u n ∨ ∀ m, ¬ Hit w u m := by
  by_cases h : ∃ n, Hit w u n
  · exact h.imp fun _ => Or.inl
  · exact ⟨0,Or.inr fun m hm => h ⟨m,hm⟩⟩

/-- The first index at which the partial sums exceed the level. -/
def pick (w : ℕ → ℝ≥0∞) (u : ℝ) : ℕ := Nat.find (hit_total w u)

theorem hit_measurable {X : Type*} [MeasurableSpace X] {w : X → ℕ → ℝ≥0∞} (hw : ∀ n, Measurable fun x => w x n)
    {u : X → ℝ} (hu : Measurable u) (n : ℕ) : MeasurableSet {x | Hit (w x) (u x) n} :=
  measurableSet_lt (hu.ennreal_ofReal.mul (Measurable.tsum hw))
    (Finset.measurable_sum _ fun k _ => hw k)

theorem pick_measurable {X : Type*} [MeasurableSpace X] {w : X → ℕ → ℝ≥0∞} (hw : ∀ n, Measurable fun x => w x n)
    {u : X → ℝ} (hu : Measurable u) : Measurable fun x => pick (w x) (u x) := by
  refine measurable_find (fun x => hit_total (w x) (u x)) fun n => ?_
  refine (hit_measurable hw hu n).union ?_
  have : {x | ∀ m, ¬ Hit (w x) (u x) m} = ⋂ m, {x | Hit (w x) (u x) m}ᶜ := by ext; simp
  change MeasurableSet {x | ∀ m, ¬ Hit (w x) (u x) m}
  rw [this]
  exact .iInter fun m => (hit_measurable hw hu m).compl

variable {w : ℕ → ℝ≥0∞} {u : ℝ}

theorem sums_mono (w : ℕ → ℝ≥0∞) : Monotone fun n => ∑ k ∈ Finset.range n, w k := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem exists_hit (h0 : ∑' k, w k ≠ 0) (h1 : ∑' k, w k ≠ ∞) (hu : u < 1) : ∃ n, Hit w u n := by
  have h : ENNReal.ofReal u * ∑' k, w k < ∑' k, w k := by
    calc _ < 1 * ∑' k, w k := (ENNReal.mul_lt_mul_iff_left h0 h1).2 (by simpa using hu)
      _ = _ := one_mul _
  have h2 := (ENNReal.tendsto_nat_tsum w).eventually (lt_mem_nhds h)
  obtain ⟨n, hn⟩ := h2.exists
  exact ⟨n, hn.trans_le (sums_mono w n.le_succ)⟩

theorem pick_eq (h0 : ∑' k, w k ≠ 0) (h1 : ∑' k, w k ≠ ∞) (hu : u < 1) (n : ℕ) :
    pick w u = n ↔ ∑ k ∈ Finset.range n, w k ≤ ENNReal.ofReal u * ∑' k, w k ∧ Hit w u n := by
  have he := exists_hit h0 h1 hu
  have hs : Hit w u (pick w u) := (Nat.find_spec (hit_total w u)).resolve_right fun h => he.elim h
  have hm : ∀ m, m < pick w u → ¬ Hit w u m := fun m h hh => Nat.find_min (hit_total w u) h (Or.inl hh)
  constructor
  · rintro rfl
    refine ⟨?_,hs⟩
    rcases Nat.eq_zero_or_pos (pick w u) with h | h
    · simp [h]
    · have := hm (pick w u - 1) (by omega)
      rw [Hit, not_lt, Nat.sub_add_cancel h] at this
      exact this
  · rintro ⟨h2,h3⟩
    refine le_antisymm (not_lt.1 fun h => hm n h h3) (not_lt.1 fun h => ?_)
    exact absurd (hs.trans_le ((sums_mono w (Nat.succ_le_of_lt h)).trans h2)) (lt_irrefl _)

theorem pick_pos (h0 : ∑' k, w k ≠ 0) (h1 : ∑' k, w k ≠ ∞) (hu : u < 1) : w (pick w u) ≠ 0 := by
  intro h
  have h2 := (pick_eq h0 h1 hu (pick w u)).1 rfl
  have h3 := h2.2
  rw [Hit, Finset.sum_range_succ, h, add_zero] at h3
  exact absurd (h3.trans_le h2.1) (lt_irrefl _)

/-- The index n has the chance w n / total. -/
theorem pick_law (h0 : ∑' k, w k ≠ 0) (h1 : ∑' k, w k ≠ ∞) (n : ℕ) :
    seedLaw {u | pick w u = n} = w n / ∑' k, w k := by
  set T := ∑' k, w k with hT
  set S : ℕ → ℝ≥0∞ := fun n => ∑ k ∈ Finset.range n, w k with hS
  have hST : ∀ n, S n ≤ T := fun n => ENNReal.sum_le_tsum _
  have hf : ∀ n, S n / T ≠ ∞ := fun n => ENNReal.div_ne_top (ne_top_of_le_ne_top h1 (hST n)) h0
  have hm : MeasurableSet {u | pick w u = n} := measurableSet_eq_fun
    (pick_measurable (X := ℝ) (w := fun _ => w) (fun _ => measurable_const) measurable_id) measurable_const
  have h01 : ∀ n, (S n / T).toReal ≤ 1 := fun n => by
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [ENNReal.ofReal_one]
    exact ENNReal.div_le_of_le_mul (by simpa using hST n)
  have he : {u | pick w u = n} ∩ Ico 0 1 = Ico (S n / T).toReal (S (n+1) / T).toReal := by
    ext u
    constructor
    · rintro ⟨h2,h3⟩
      obtain ⟨h4,h5⟩ := (pick_eq h0 h1 h3.2 n).1 h2
      refine ⟨?_,?_⟩
      · refine ENNReal.toReal_le_of_le_ofReal h3.1 (ENNReal.div_le_of_le_mul h4)
      · refine (ENNReal.ofReal_lt_iff_lt_toReal h3.1 (hf _)).1 ?_
        exact (ENNReal.lt_div_iff_mul_lt (Or.inl h0) (Or.inl h1)).2 h5
    · rintro ⟨h2,h3⟩
      have hu0 : 0 ≤ u := ENNReal.toReal_nonneg.trans h2
      have hu1 : u < 1 := h3.trans_le (h01 _)
      refine ⟨(pick_eq h0 h1 hu1 n).2 ⟨?_,?_⟩,hu0,hu1⟩
      · exact (ENNReal.div_le_iff h0 h1).1 ((ENNReal.le_ofReal_iff_toReal_le (hf n) hu0).2 h2)
      · exact (ENNReal.lt_div_iff_mul_lt (Or.inl h0) (Or.inl h1)).1
          ((ENNReal.ofReal_lt_iff_lt_toReal hu0 (hf _)).2 h3)
  rw [seedLaw, Measure.restrict_apply hm, he, Real.volume_Ico, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (hf _), ENNReal.ofReal_toReal (hf _)]
  have h5 : S (n+1) / T = S n / T + w n / T := by
    rw [← ENNReal.add_div]; congr 1; exact Finset.sum_range_succ _ _
  rw [h5, ENNReal.add_sub_cancel_left (hf n)]

/-- Laws which are bounded by one law have indices bounded together. -/
theorem pick_bounded {q₀ : ℕ → ℝ≥0∞} (h₀ : ∑' k, q₀ k ≠ ∞) {C : ℝ≥0∞} (hC : C ≠ ∞) (hu : u < 1) :
    ∃ n, ∀ q : ℕ → ℝ≥0∞, ∑' k, q k = 1 → (∀ k, q k ≤ C * q₀ k) → pick q u < n := by
  have h2 : Tendsto (fun n => C * ∑' k, q₀ (k+n)) atTop (𝓝 (C * 0)) :=
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_sum_nat_add q₀ h₀) (Or.inr hC)
  rw [mul_zero] at h2
  have h3 : (0:ℝ≥0∞) < 1 - ENNReal.ofReal u := tsub_pos_of_lt (by simpa using hu)
  obtain ⟨n, hn⟩ := (h2.eventually (gt_mem_nhds h3)).exists
  refine ⟨n+1, fun q hq hb => ?_⟩
  have h4 : ENNReal.ofReal u < ∑ k ∈ Finset.range n, q k := by
    by_contra hh
    have h5 : (1:ℝ≥0∞) = ∑ k ∈ Finset.range n, q k + ∑' k, q (k+n) := by
      rw [← hq, ENNReal.summable.sum_add_tsum_nat_add' ]
    have h6 : ∑' k, q (k+n) ≤ C * ∑' k, q₀ (k+n) := by
      rw [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_le_tsum fun k => hb _
    have h7 : (1:ℝ≥0∞) < ENNReal.ofReal u + (1 - ENNReal.ofReal u) := by
      calc (1:ℝ≥0∞) = _ := h5
        _ ≤ ENNReal.ofReal u + ∑' k, q (k+n) := by gcongr; exact not_lt.1 hh
        _ < _ := ENNReal.add_lt_add_left ENNReal.ofReal_ne_top (h6.trans_lt hn)
    rw [add_tsub_cancel_of_le (by simpa using hu.le)] at h7
    exact lt_irrefl _ h7
  refine Nat.lt_succ_of_le (Nat.find_min' _ (Or.inl ?_))
  rw [Hit, hq, mul_one]
  exact h4.trans_le (sums_mono q n.le_succ)

end CriticalFK.P1758
