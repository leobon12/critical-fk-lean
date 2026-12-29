import CriticalFK.P143Dips

/-! # P143, part 14. A record inside a cell gives, with probability 1/2, a grid record -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 MoT.Lev

variable {μ : Measure SP} {τ : ℝ≥0}

lemma half_down (hμ : IsC μ) (t : ℝ≥0) : 2⁻¹ ≤ μ {w | w.val t ≤ 0} := by
  have := hμ.prob
  have h1 : μ {w | 0 ≤ w.val t} = μ {w | w.val t ≤ 0} := by
    rw [← (neg_preserving hμ).measure_preimage
      (measurableSet_le (measurable_eval t) measurable_const).nullMeasurableSet]
    congr 1
    ext w; simp
  have h2 : (1 : ℝ≥0∞) ≤ μ {w | w.val t ≤ 0} + μ {w | 0 ≤ w.val t} := by
    rw [← measure_univ (μ := μ)]
    refine (measure_mono fun w _ => ?_).trans (measure_union_le _ _)
    exact le_total (w.val t) 0
  rw [h1, ← two_mul] at h2
  rw [ENNReal.inv_le_iff_le_mul (by simp) (by simp)]
  exact h2

/-- A finite reflection principle: at the first of the times `r ∈ T` where `A r` occurs, the
increment up to `b` is nonpositive with probability at least 1/2. -/
lemma reflect_finite (hμ : IsC μ) {a b : ℝ≥0} {E : Set SP} (hE : MeasurableSet[past μ a] E)
    (T : Finset ℝ≥0) (hT : ∀ r ∈ T, a ≤ r ∧ r ≤ b) {A : ℝ≥0 → Set SP}
    (hA : ∀ r ∈ T, MeasurableSet[past μ r] (A r)) :
    μ (E ∩ ⋃ r ∈ T, A r) ≤ 2 * μ (E ∩ ⋃ r ∈ T, (A r ∩ {w | w.val b ≤ w.val r})) := by
  let G : ℝ≥0 → Set SP := fun r => (E ∩ A r) ∩ ⋂ s ∈ T.filter (· < r), (A s)ᶜ
  have hG : ∀ r ∈ T, MeasurableSet[past μ r] (G r) := fun r hr =>
    (((past μ).mono (hT r hr).1 _ hE).inter (hA r hr)).inter
      (Finset.measurableSet_biInter _ fun s hs =>
        ((past μ).mono (Finset.mem_filter.1 hs).2.le _ (hA s (Finset.mem_filter.1 hs).1)).compl)
  have hd : ∀ r ∈ T, ∀ s ∈ T, r ≠ s → Disjoint (G r) (G s) := by
    have key : ∀ r ∈ T, ∀ s ∈ T, r < s → Disjoint (G r) (G s) := by
      intro r hr s hs hrs
      rw [Set.disjoint_left]
      intro w h1 h2
      exact mem_iInter₂.1 h2.2 r (Finset.mem_filter.2 ⟨hr, hrs⟩) h1.1.2
    intro r hr s hs hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key r hr s hs h
    · exact (key s hs r hr h).symm
  have hcov : E ∩ ⋃ r ∈ T, A r ⊆ ⋃ r ∈ T, G r := by
    rintro w ⟨hwE, hw⟩
    simp only [mem_iUnion, exists_prop] at hw
    obtain ⟨r, hr, hrA⟩ := hw
    have hne : (T.filter fun r => w ∈ A r).Nonempty := ⟨r, Finset.mem_filter.2 ⟨hr, hrA⟩⟩
    have hm := Finset.min'_mem _ hne
    set r₀ := (T.filter fun r => w ∈ A r).min' hne
    simp only [mem_iUnion, exists_prop]
    refine ⟨r₀, (Finset.mem_filter.1 hm).1, ⟨hwE, (Finset.mem_filter.1 hm).2⟩, ?_⟩
    simp only [mem_iInter]
    intro s hs hsA
    have := Finset.min'_le (T.filter fun r => w ∈ A r) s
      (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, hsA⟩)
    exact absurd (Finset.mem_filter.1 hs).2 (not_lt.2 this)
  have hhalf : ∀ r ∈ T, μ (G r) ≤ 2 * μ (G r ∩ {w | w.val b ≤ w.val r}) := by
    intro r hr
    have e : {w : SP | w.val b ≤ w.val r} = shift r ⁻¹' {w | w.val (b - r) ≤ 0} := by
      ext w
      simp only [mem_ofPred_eq, mem_preimage, shift_val, add_tsub_cancel_of_le (hT r hr).2, sub_nonpos]
    rw [e, past_future hμ (hG r hr) (measurableSet_le (measurable_eval _) measurable_const)]
    calc μ (G r) = μ (G r) * (2 * 2⁻¹) := by
          rw [ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
      _ ≤ μ (G r) * (2 * μ {w | w.val (b - r) ≤ 0}) := by gcongr; exact half_down hμ _
      _ = _ := by ring
  calc _ ≤ ∑ r ∈ T, μ (G r) := (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ r ∈ T, 2 * μ (G r ∩ {w | w.val b ≤ w.val r}) := Finset.sum_le_sum hhalf
    _ = 2 * μ (⋃ r ∈ T, (G r ∩ {w | w.val b ≤ w.val r})) := by
        rw [← Finset.mul_sum, measure_biUnion_finset
          (fun r hr s hs hrs => (hd r hr s hs hrs).mono inter_subset_left inter_subset_left)
          fun r hr => ((past μ).le _ _ (hG r hr)).inter
            (measurableSet_le (measurable_eval _) (measurable_eval _))]
    _ ≤ _ := by
        gcongr
        refine iUnion₂_subset fun r hr w hw => ⟨hw.1.1.1, ?_⟩
        exact mem_iUnion₂.2 ⟨r, hr, hw.1.1.2, hw.2⟩

/-- The value at `r` is below the `n` grid values before the cell `k`. -/
def below (τ : ℝ≥0) (n k : ℕ) (r : ℝ≥0) : Set SP :=
  {w | ∀ j ≤ n, 1 ≤ j → j ≤ k → w.val r < w.val (pt τ (k - j))}

/-- A record inside the cell `k`, which is the open interval between the grid times `k-1`, `k`. -/
def cell (τ : ℝ≥0) (n k : ℕ) : Set SP :=
  ⋃ i : {i : ℕ // TopologicalSpace.denseSeq ℝ≥0 i ∈ Ioo (pt τ (k - 1)) (pt τ k)}, below τ n k (TopologicalSpace.denseSeq ℝ≥0 i)

lemma past_below (hμ : IsC μ) {n k : ℕ} {r : ℝ≥0} (hr : pt τ (k - 1) ≤ r) :
    MeasurableSet[past μ r] (below τ n k r) := by
  refine past_forall n fun j _ => ?_
  by_cases h : 1 ≤ j ∧ j ≤ k
  · simp only [h.1, h.2, true_implies]
    exact @measurableSet_lt _ _ _ _ _ (past μ r) _ _ _ _ _ (past_eval hμ le_rfl)
      (past_eval hμ ((pt_mono τ (by omega)).trans hr))
  · have : {w : SP | 1 ≤ j → j ≤ k → w.val r < w.val (pt τ (k - j))} = univ := by
      ext w; simp only [mem_ofPred_eq, mem_univ, iff_true]; exact fun a b => absurd ⟨a, b⟩ h
    rw [this]; exact MeasurableSet.univ

lemma past_cell (hμ : IsC μ) (n k : ℕ) : MeasurableSet[past μ (pt τ k)] (cell τ n k) :=
  MeasurableSet.iUnion fun i => (past μ).mono i.2.2.le _ (past_below hμ i.2.1.le)

lemma measurable_cell (hμ : IsC μ) (n k : ℕ) : MeasurableSet (cell τ n k) :=
  (past μ).le _ _ (past_cell hμ n k)

lemma cell_reflect (hμ : IsC μ) (n k : ℕ) {E : Set SP}
    (hE : MeasurableSet[past μ (pt τ (k - 1))] E) :
    μ (E ∩ cell τ n k) ≤ 2 * μ ((E ∩ cell τ n k) ∩ backMin τ n k) := by
  let T : ℕ → Finset ℝ≥0 := fun N => ((Finset.range N).image (TopologicalSpace.denseSeq ℝ≥0)).filter
    (· ∈ Ioo (pt τ (k - 1)) (pt τ k))
  have hTm : ∀ N, ∀ r ∈ T N, r ∈ Ioo (pt τ (k - 1)) (pt τ k) := fun N r hr => (Finset.mem_filter.1 hr).2
  have hcell : ∀ N, ⋃ r ∈ T N, below τ n k r ⊆ cell τ n k := by
    intro N
    refine iUnion₂_subset fun r hr => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hr).1
    exact subset_iUnion (fun i : {i : ℕ // TopologicalSpace.denseSeq ℝ≥0 i ∈ Ioo (pt τ (k - 1)) (pt τ k)} => below τ n k (TopologicalSpace.denseSeq ℝ≥0 i))
      ⟨i, (Finset.mem_filter.1 hr).2⟩
  have hU : E ∩ cell τ n k = ⋃ N, (E ∩ ⋃ r ∈ T N, below τ n k r) := by
    rw [← inter_iUnion]
    congr 1
    apply Subset.antisymm
    · refine iUnion_subset fun i => ?_
      refine Subset.trans ?_ (subset_iUnion _ (i.1 + 1))
      exact subset_iUnion₂_of_subset (TopologicalSpace.denseSeq ℝ≥0 i) (Finset.mem_filter.2
        ⟨Finset.mem_image.2 ⟨i, by simp, rfl⟩, i.2⟩) Subset.rfl
    · exact iUnion_subset hcell
  have hmono : Monotone fun N => E ∩ ⋃ r ∈ T N, below τ n k r := by
    intro a b hab
    apply inter_subset_inter_right
    refine biUnion_subset_biUnion_left fun r hr => ?_
    refine Finset.mem_filter.2 ⟨?_, (Finset.mem_filter.1 hr).2⟩
    exact Finset.image_subset_image (Finset.range_mono hab) (Finset.mem_filter.1 hr).1
  conv_lhs => rw [hU]
  rw [hmono.measure_iUnion]
  refine iSup_le fun N => ?_
  refine (reflect_finite hμ hE (T N) (b := pt τ k) (fun r hr => ⟨(hTm N r hr).1.le, (hTm N r hr).2.le⟩)
    fun r hr => past_below hμ (hTm N r hr).1.le).trans ?_
  refine mul_le_mul_right (measure_mono ?_) 2
  rintro w ⟨hwE, hw⟩
  obtain ⟨r, hr, h1, h2⟩ := mem_iUnion₂.1 hw
  refine ⟨⟨hwE, hcell N (mem_iUnion₂.2 ⟨r, hr, h1⟩)⟩, fun j hj hjk => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact le_rfl
  · exact le_trans h2 (h1 j hj hj0 hjk).le

/-- **From cells to grid times**, for any set of cells. -/
theorem cells_le (hμ : IsC μ) (n : ℕ) (J : Finset ℕ) :
    μ (⋃ k ∈ J, cell τ n k) ≤ 2 * μ (⋃ k ∈ J, backMin τ n k) := by
  let F : ℕ → Set SP := fun k => (⋂ j ∈ J.filter (· < k), (cell τ n j)ᶜ) ∩ cell τ n k
  have hE : ∀ k, MeasurableSet[past μ (pt τ (k - 1))] (⋂ j ∈ J.filter (· < k), (cell τ n j)ᶜ) :=
    fun k => Finset.measurableSet_biInter _ fun j hj =>
      ((past μ).mono (pt_mono τ (by have := (Finset.mem_filter.1 hj).2; omega)) _ (past_cell hμ n j)).compl
  have hd : ∀ r ∈ J, ∀ s ∈ J, r ≠ s → Disjoint (F r) (F s) := by
    have key : ∀ r ∈ J, ∀ s ∈ J, r < s → Disjoint (F r) (F s) := by
      intro r hr s hs hrs
      rw [Set.disjoint_left]
      intro w h1 h2
      exact mem_iInter₂.1 h2.1 r (Finset.mem_filter.2 ⟨hr, hrs⟩) h1.2
    intro r hr s hs hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key r hr s hs h
    · exact (key s hs r hr h).symm
  have hcov : ⋃ k ∈ J, cell τ n k ⊆ ⋃ k ∈ J, F k := by
    intro w hw
    simp only [mem_iUnion, exists_prop] at hw
    obtain ⟨r, hr, hrA⟩ := hw
    have hne : (J.filter fun r => w ∈ cell τ n r).Nonempty := ⟨r, Finset.mem_filter.2 ⟨hr, hrA⟩⟩
    have hm := Finset.min'_mem _ hne
    set r₀ := (J.filter fun r => w ∈ cell τ n r).min' hne
    simp only [mem_iUnion, exists_prop]
    refine ⟨r₀, (Finset.mem_filter.1 hm).1, ?_, (Finset.mem_filter.1 hm).2⟩
    simp only [mem_iInter]
    intro s hs hsA
    have := Finset.min'_le (J.filter fun r => w ∈ cell τ n r) s
      (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, hsA⟩)
    exact absurd (Finset.mem_filter.1 hs).2 (not_lt.2 this)
  calc _ ≤ ∑ k ∈ J, μ (F k) := (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ k ∈ J, 2 * μ (F k ∩ backMin τ n k) := Finset.sum_le_sum fun k _ => cell_reflect hμ n k (hE k)
    _ = 2 * μ (⋃ k ∈ J, (F k ∩ backMin τ n k)) := by
        rw [← Finset.mul_sum, measure_biUnion_finset
          (fun r hr s hs hrs => (hd r hr s hs hrs).mono inter_subset_left inter_subset_left)
          fun k _ => (((past μ).le _ _ (hE k)).inter (measurable_cell hμ n k)).inter
            (measurable_backMin hμ n k)]
    _ ≤ _ := by
        gcongr
        exact inter_subset_right

end CriticalFK.P143
