import CriticalFK.S09StatementsBoundary

/-! U5.12b: at most `K` selected fresh frontiers, each bounded by the supremum of the
fresh probabilities over large perimeters. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P182
open S09

theorem sigma_fiber_measurable {p : ℕ} : MeasurableSet {x : Σ p, S03.Disk p | x.1 = p} :=
  MeasurableSpace.measurableSet_iInf.mpr fun _ => MeasurableSpace.measurableSet_top

/-- One selected frontier. -/
theorem one_selected {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (count : Ω → ℕ) (sel : Ω → Σ p, S03.Disk p) (hc : Measurable count) (hs : Measurable sel) (j : ℕ)
    (hatom : ∀ p (A : Set (S03.Disk p)), μ {ω | j < count ω ∧ sel ω ∈ Sigma.mk p '' A} =
      μ {ω | j < count ω ∧ (sel ω).1 = p} * S03.criticalDisk p A)
    (ε r : ℝ) (δ : ℝ≥0∞) (hδ : ∀ p : ℕ, r ≤ p → S03.criticalDisk p (pinchEvent p ε) ≤ δ) :
    μ {ω | j < count ω ∧ r ≤ ((sel ω).1 : ℝ) ∧ (sel ω).2 ∈ pinchEvent (sel ω).1 ε} ≤ δ := by
  have hsub : {ω | j < count ω ∧ r ≤ ((sel ω).1 : ℝ) ∧ (sel ω).2 ∈ pinchEvent (sel ω).1 ε} ⊆
      ⋃ p : ℕ, if r ≤ (p : ℝ) then
        {ω | j < count ω ∧ sel ω ∈ Sigma.mk p '' pinchEvent p ε} else ∅ := by
    rintro ω ⟨h1, h2, h3⟩
    refine mem_iUnion.mpr ⟨(sel ω).1, ?_⟩
    rw [ite_eq_left h2]
    exact ⟨h1, (sel ω).2, h3, rfl⟩
  have hm : ∀ p : ℕ, MeasurableSet {ω | j < count ω ∧ (sel ω).1 = p} := fun p =>
    (measurableSet_lt measurable_const hc).inter (hs sigma_fiber_measurable)
  calc _ ≤ ∑' p : ℕ, μ (if r ≤ (p : ℝ) then
        {ω | j < count ω ∧ sel ω ∈ Sigma.mk p '' pinchEvent p ε} else ∅) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' p : ℕ, μ {ω | j < count ω ∧ (sel ω).1 = p} * δ := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        split_ifs with h
        · rw [hatom]; gcongr; exact hδ p h
        · simp
    _ = μ (⋃ p : ℕ, {ω | j < count ω ∧ (sel ω).1 = p}) * δ := by
        rw [ENNReal.tsum_mul_right, measure_iUnion _ hm]
        intro p q hpq
        exact disjoint_left.mpr fun ω h1 h2 => hpq (h1.2.symm.trans h2.2)
    _ ≤ δ := mul_le_of_le_one_left zero_le prob_le_one

theorem U5_12b_of (h : S09.L5_12_fresh) : S09.U5_12b := by
  intro Ω _ μ hμ P count sel hP hcm hsm hatom htight a ha ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro η hη
  by_cases htop : η = ⊤
  · exact ⟨0, fun n _ => htop ▸ le_top⟩
  have hη' : 0 < η.toReal := ENNReal.toReal_pos hη.ne' htop
  obtain ⟨K, hK⟩ := htight (η.toReal / 2) (by positivity)
  have hδ0 : 0 < ENNReal.ofReal (η.toReal / 2) / ((K : ℝ≥0∞) + 1) :=
    ENNReal.div_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' (by simp)
  obtain ⟨p₀, hp₀⟩ := (ENNReal.tendsto_atTop_zero.mp (h.1 ε hε)) _ hδ0
  have hev : ∀ᶠ n in atTop, μ n {ω | ∃ j, j < count n ω ∧ a * P n ≤ ((sel n ω j).1 : ℝ) ∧
      (sel n ω j).2 ∈ pinchEvent (sel n ω j).1 ε} ≤ η := by
    filter_upwards [hK, hP.eventually_ge_atTop (p₀ / a)] with n hn hPn
    have := hμ n
    have hr : (p₀ : ℝ) ≤ a * P n := by rwa [div_le_iff₀ ha, mul_comm] at hPn
    have hone : ∀ j, μ n {ω | j < count n ω ∧ a * P n ≤ ((sel n ω j).1 : ℝ) ∧
        (sel n ω j).2 ∈ pinchEvent (sel n ω j).1 ε} ≤
          ENNReal.ofReal (η.toReal / 2) / ((K : ℝ≥0∞) + 1) := fun j =>
      one_selected (μ n) (count n) (fun ω => sel n ω j) (hcm n) (hsm n j) j (hatom n j) ε _ _
        fun p hp => hp₀ p (by exact_mod_cast hr.trans hp)
    have hsub : {ω | ∃ j, j < count n ω ∧ a * P n ≤ ((sel n ω j).1 : ℝ) ∧
        (sel n ω j).2 ∈ pinchEvent (sel n ω j).1 ε} ⊆ {ω | K < count n ω} ∪
          ⋃ j ∈ Finset.range K, {ω | j < count n ω ∧ a * P n ≤ ((sel n ω j).1 : ℝ) ∧
            (sel n ω j).2 ∈ pinchEvent (sel n ω j).1 ε} := by
      rintro ω ⟨j, h1, h2⟩
      by_cases hk : K < count n ω
      · exact Or.inl hk
      · exact Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega), h1, h2⟩)
    calc _ ≤ _ := measure_mono hsub
      _ ≤ ENNReal.ofReal (η.toReal / 2) + ∑ j ∈ Finset.range K,
          ENNReal.ofReal (η.toReal / 2) / ((K : ℝ≥0∞) + 1) :=
        (measure_union_le _ _).trans (add_le_add hn.le
          ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => hone j)))
      _ ≤ ENNReal.ofReal (η.toReal / 2) + ENNReal.ofReal (η.toReal / 2) := by
        gcongr
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc (K : ℝ≥0∞) * (ENNReal.ofReal (η.toReal / 2) / ((K : ℝ≥0∞) + 1))
            ≤ ((K : ℝ≥0∞) + 1) * (ENNReal.ofReal (η.toReal / 2) / ((K : ℝ≥0∞) + 1)) := by
              gcongr; exact le_self_add
          _ = _ := ENNReal.mul_div_cancel (by simp) (by simp)
      _ = η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ENNReal.ofReal_toReal htop]
  exact eventually_atTop.mp hev

theorem L5_12_of (h1 : S09.L5_12_fresh) (h2 : S09.U5_12b) : S09.L5_12 := ⟨h1, h2⟩
end CriticalFK.P182
