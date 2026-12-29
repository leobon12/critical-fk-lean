import CriticalFK.P30Arc
import Mathlib.Topology.Order.Monotone

/-! P30: the arclength measure of a piece of a curve has mass equal to the variation. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem hausdorff_countable {S : Set X} (h : S.Countable) :
    Measure.hausdorffMeasure 1 S = 0 := by
  have := Measure.nullSingletonClass_hausdorff X (d := 1) one_pos
  exact h.measure_zero _

/-- A connected set has one-dimensional measure at least the distance of any two of its points. -/
theorem edist_le_hausdorff {S : Set X} (hS : IsPreconnected S) {x y : X} (hx : x ∈ S)
    (hy : y ∈ S) : edist x y ≤ Measure.hausdorffMeasure 1 S := by
  have hL : LipschitzWith 1 (fun z => dist x z) := LipschitzWith.dist_right x
  have h1 := hL.hausdorffMeasure_image_le zero_le_one S
  have h2 : Icc 0 (dist x y) ⊆ (fun z => dist x z) '' S := by
    refine (hS.image _ hL.continuous.continuousOn).Icc_subset ⟨x, hx, by simp⟩ ⟨y, hy, rfl⟩
  have h3 : volume (Icc 0 (dist x y)) = edist x y := by
    rw [Real.volume_Icc, sub_zero, edist_dist]
  rw [← h3, ← hausdorffMeasure_real]
  refine (measure_mono h2).trans (h1.trans ?_)
  simp

omit [MeasurableSpace X] [BorelSpace X] in
theorem sum_variation_le (γ : Curve X) (a b : ℝ) (n N : ℕ) :
    ∑ k ∈ Finset.range N, eVariationOn γ (cell a b ∩ cell (k / 2 ^ n) ((k + 1) / 2 ^ n)) ≤
      eVariationOn γ (cell a b ∩ cell 0 (N / 2 ^ n)) := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    refine (add_le_add_left ih _).trans ?_
    refine (eVariationOn.add_le_union γ ?_).trans (eVariationOn.mono γ ?_)
    · rintro s ⟨-, hs⟩ t ⟨-, ht⟩
      exact Subtype.coe_le_coe.1 (hs.2.le.trans ht.1)
    · have h1 : (N : ℝ) / 2 ^ n ≤ ((N + 1 : ℕ) : ℝ) / 2 ^ n := by
        push_cast; gcongr; linarith
      have h0 : (0 : ℝ) ≤ (N : ℝ) / 2 ^ n := by positivity
      rintro t (⟨h, h2⟩ | ⟨h, h2⟩)
      · exact ⟨h, h2.1, h2.2.trans_le h1⟩
      · exact ⟨h, h0.trans h2.1, by push_cast; exact h2.2⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem sum_variation_le' (γ : Curve X) (a b : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 ^ n + 1),
      eVariationOn γ (cell a b ∩ cell (k / 2 ^ n) ((k + 1) / 2 ^ n)) ≤
      eVariationOn γ (cell a b) :=
  (sum_variation_le γ a b n _).trans (eVariationOn.mono γ inter_subset_left)

omit [MeasurableSpace X] [BorelSpace X] in
theorem ediam_image_cell_le (γ : Curve X) (a b : ℝ) :
    Metric.ediam (γ '' cell a b) ≤ eVariationOn γ (cell a b) := by
  refine Metric.ediam_le ?_
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  exact eVariationOn.edist_le γ hs ht

theorem hausdorff_image_le (γ : Curve X) (a b : ℝ) :
    Measure.hausdorffMeasure 1 (γ '' cell a b) ≤ eVariationOn γ (cell a b) := by
  have hUC := CompactSpace.uniformContinuous_of_continuous γ.continuous
  let r : ℕ → ℝ≥0∞ := fun n => ⨆ k : Fin (2 ^ n + 1),
    Metric.ediam (γ '' (cell a b ∩ cell (k / 2 ^ n) ((k + 1) / 2 ^ n)))
  have hr : Tendsto r atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := EMetric.uniformContinuous_iff.1 hUC ε hε
    obtain ⟨N, hN⟩ := ENNReal.exists_inv_two_pow_lt hδ.ne'
    refine ⟨N, fun n hn => iSup_le fun k => Metric.ediam_le ?_⟩
    rintro _ ⟨s, ⟨-, hs⟩, rfl⟩ _ ⟨t, ⟨-, ht⟩, rfl⟩
    refine (hd ?_).le
    refine lt_of_le_of_lt ?_ hN
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have h1 : dist s t ≤ 1 / 2 ^ n := by
      have e2 : ((k : ℝ) + 1) / 2 ^ n = (k : ℝ) / 2 ^ n + 1 / 2 ^ n := by ring
      have := hs.1; have := hs.2; have := ht.1; have := ht.2
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      constructor <;> linarith
    have h2 : (1 : ℝ) / 2 ^ n ≤ 1 / 2 ^ N :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
    rw [edist_dist]
    refine (ENNReal.ofReal_le_ofReal (h1.trans h2)).trans ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by norm_num)]
    simp [ENNReal.inv_pow]
  have h := Measure.hausdorffMeasure_le_liminf_sum (ι := fun n : ℕ => Fin (2 ^ n + 1)) 1
    (γ '' cell a b) r hr
    (fun n k => γ '' (cell a b ∩ cell (k / 2 ^ n) ((k + 1) / 2 ^ n)))
    (Eventually.of_forall fun n k => le_iSup (fun k : Fin (2 ^ n + 1) =>
      Metric.ediam (γ '' (cell a b ∩ cell (k / 2 ^ n) ((k + 1) / 2 ^ n)))) k)
    (Eventually.of_forall fun n => by
      rintro _ ⟨t, ht, rfl⟩
      exact mem_iUnion.2 ⟨⟨idx n t, idx_lt n t⟩, t, ⟨ht, (idx_eq_iff n _ t).1 rfl⟩, rfl⟩)
  refine h.trans (liminf_le_of_le (by isBoundedDefault) fun c hc => ?_)
  obtain ⟨n, hn⟩ := hc.exists
  refine hn.trans ?_
  simp only [ENNReal.rpow_one]
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) ((Finset.sum_range (fun k : ℕ =>
    eVariationOn γ (cell a b ∩ cell (k / 2 ^ n) ((k + 1) / 2 ^ n)))).symm.trans_le
      (sum_variation_le' γ a b n))
  rw [cell_inter]; exact ediam_image_cell_le γ _ _

omit [MeasurableSpace X] [BorelSpace X] in
theorem multOn_union (γ : Curve X) {S T : Set Time} (h : Disjoint S T) (x : X) :
    multOn γ (S ∪ T) x = multOn γ S x + multOn γ T x := by
  simp only [multOn]
  rw [union_inter_distrib_right, encard_union_eq
    (h.mono inter_subset_left inter_subset_left)]
  simp

omit [MeasurableSpace X] [BorelSpace X] in
theorem multOn_mono (γ : Curve X) {S T : Set Time} (h : S ⊆ T) (x : X) :
    multOn γ S x ≤ multOn γ T x :=
  ENat.toENNReal_le.2 (encard_le_encard (inter_subset_inter_left _ h))

omit [MeasurableSpace X] [BorelSpace X] in
theorem indicator_le_multOn (γ : Curve X) (S : Set Time) (x : X) :
    (γ '' S).indicator (fun _ => (1 : ℝ≥0∞)) x ≤ multOn γ S x := by
  by_cases hx : x ∈ γ '' S
  · obtain ⟨t, ht, rfl⟩ := hx
    rw [indicator_of_mem (mem_image_of_mem γ ht)]
    have : (1 : ℕ∞) ≤ (S ∩ γ ⁻¹' {γ t}).encard := one_le_encard_iff_nonempty.2 (⟨t, ht, rfl⟩ : (S ∩ γ ⁻¹' {γ t}).Nonempty)
    simpa [multOn] using ENat.toENNReal_le.2 this
  · rw [indicator_of_notMem hx]; exact zero_le

theorem hausdorff_image_le_arcOn (γ : Curve X) (a b : ℝ) :
    Measure.hausdorffMeasure 1 (γ '' cell a b) ≤ arcOn γ a b univ := by
  rw [arcOn, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← lintegral_indicator_one (measurableSet_image_cell γ a b)]
  exact lintegral_mono fun x => indicator_le_multOn γ _ x

theorem arcOn_add (γ : Curve X) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    arcOn γ a c = arcOn γ a b + arcOn γ b c := by
  have h1 : cell a c = cell a b ∪ cell b c := by
    ext t; simp only [cell, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_ge (t : ℝ) b with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans_le hbc⟩
      · exact ⟨hab.trans h1, h2⟩
  have h2 : Disjoint (cell a b) (cell b c) := by
    rw [disjoint_left]; rintro t ⟨-, h⟩ ⟨h', -⟩; exact absurd h (not_lt.2 h')
  rw [arcOn, h1, arcOn, arcOn, ← withDensity_add_left (measurable_multOn γ a b)]
  congr 1; ext x; exact multOn_union γ h2 x

theorem arcOn_le (γ : Curve X) {a b c d : ℝ} (h : cell a b ⊆ cell c d) :
    arcOn γ a b ≤ arcOn γ c d :=
  withDensity_mono (Eventually.of_forall fun x => multOn_mono γ h x)

/-- The image of a closed interval. -/
theorem edist_le_hausdorff_image (γ : Curve X) {s t : Time} (h : s ≤ t) :
    edist (γ t) (γ s) ≤ Measure.hausdorffMeasure 1 (γ '' cell s t) := by
  have h1 := edist_le_hausdorff ((isPreconnected_Icc (a := s) (b := t)).image γ
    γ.continuous.continuousOn) ⟨t, right_mem_Icc.2 h, rfl⟩ ⟨s, left_mem_Icc.2 h, rfl⟩
  refine h1.trans ?_
  have h2 : γ '' Icc s t ⊆ γ '' cell s t ∪ {γ t} := by
    rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le hu.2 with e | e
    · right; rw [e]; rfl
    · left; exact ⟨u, ⟨hu.1, e⟩, rfl⟩
  refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
  rw [hausdorff_countable (countable_singleton _), add_zero]

/-- **The arclength of a piece of a curve is its variation.** -/
theorem arcOn_univ_eq (γ : Curve X) (a b : ℝ) :
    arcOn γ a b univ = eVariationOn γ (cell a b) := by
  apply le_antisymm
  · rw [arcOn_univ]
    refine iSup_le fun n => (Finset.sum_le_sum fun k _ => ?_).trans (sum_variation_le' γ a b n)
    rw [cell_inter]; exact hausdorff_image_le γ _ _
  · refine iSup_le ?_
    rintro ⟨n, u, hu, hs⟩
    have key : ∀ n : ℕ, ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) ≤
        arcOn γ (u 0) (u n) univ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, arcOn_add γ (b := u n) (hu (Nat.zero_le n))
          (hu (Nat.le_succ n)), Measure.add_apply]
        exact add_le_add ih ((edist_le_hausdorff_image γ (hu (Nat.le_succ n))).trans
          (hausdorff_image_le_arcOn γ _ _))
    refine (key n).trans (arcOn_le γ ?_ univ)
    rintro t ⟨h1, h2⟩
    exact ⟨(hs 0).1.trans h1, h2.trans (hs n).2⟩

theorem arcMeasure_univ_eq (γ : Curve X) : arcMeasure γ univ = eVariationOn γ univ := by
  rw [← arcOn_full, arcOn_univ_eq, cell_univ]

/-- Countable sets have no arclength. -/
theorem arcMeasure_countable (γ : Curve X) {S : Set X} (h : S.Countable) :
    arcMeasure γ S = 0 := by
  have := withDensity_absolutelyContinuous (Measure.hausdorffMeasure 1) (S15.multiplicity γ)
  exact this (hausdorff_countable h)

/-- A curve whose open part lies in `U` has all its arclength in `U`. -/
theorem arcMeasure_compl_of_open_part (γ : Curve X) {U : Set X}
    (h : ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → γ t ∈ U) : arcMeasure γ Uᶜ = 0 := by
  have h1 : arcMeasure γ (range γ)ᶜ = 0 := by
    have hm : MeasurableSet (range γ)ᶜ := (isCompact_range γ.continuous).isClosed.measurableSet.compl
    rw [arcMeasure, withDensity_apply _ hm]
    rw [setLIntegral_congr_fun (g := fun _ => 0) hm]
    · simp
    · intro x hx
      have : γ ⁻¹' {x} = ∅ := by
        ext t; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        exact fun e => hx ⟨t, e⟩
      simp [S15.multiplicity, this]
  have h2 : Uᶜ ⊆ (range γ)ᶜ ∪ {γ ⟨0, by norm_num⟩, γ ⟨1, by norm_num⟩} := by
    intro x hx
    by_cases hr : x ∈ range γ
    · right
      obtain ⟨t, rfl⟩ := hr
      rcases eq_or_lt_of_le t.2.1 with e | e
      · left; congr 1; exact Subtype.ext e.symm
      · rcases eq_or_lt_of_le t.2.2 with e' | e'
        · right; exact congrArg γ (Subtype.ext e')
        · exact absurd (h t e e') hx
    · exact Or.inl hr
  refine measure_mono_null h2 (measure_union_null h1 (arcMeasure_countable γ ?_))
  exact (countable_singleton _).insert _

end CriticalFK.P30
