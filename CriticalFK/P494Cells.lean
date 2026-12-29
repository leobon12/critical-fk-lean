import CriticalFK.P494LimitHalf
import CriticalFK.P494Base
import CriticalFK.P494Pair
import CriticalFK.P494Inputs
import CriticalFK.P494Code

/-! P494: the window of scales is cut into small cells; masses of the cells and what the base weights leave out. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494
open S48 S03 S09

/-! ### Additivity in the set of scales -/

theorem weight_union {J J' : Set ℝ} (h : Disjoint J J') (S : ℝ) : weight (J ∪ J') S = weight J S + weight J' S := by
  unfold weight; rw [indicator_union_of_disjoint h, mul_add]

theorem limitLaw_union {J J' : Set ℝ} (hJ : MeasurableSet J) (h : Disjoint J J') : limitLaw (J ∪ J') = limitLaw J + limitLaw J' := by
  unfold limitLaw
  rw [← Measure.map_add _ _ measurable_place, ← withDensity_add_left (measurable_weightOf hJ)]
  congr 2; funext y; exact weight_union h _

theorem scaleLaw_union {J J' : Set ℝ} (hJ' : MeasurableSet J') (h : Disjoint J J') : scaleLaw (J ∪ J') = scaleLaw J + scaleLaw J' := by
  unfold scaleLaw; rw [Measure.restrict_union h hJ', withDensity_add_measure]

theorem limitLaw_mass {J : Set ℝ} (hJ : MeasurableSet J) {a₀ : ℝ} (h0 : 0 < a₀) (hJ0 : ∀ t ∈ J, a₀ ≤ t) :
    limitLaw J univ ≤ ENNReal.ofReal (4 * Real.exp (-2) / a₀ ^ 2) * scaleLaw J univ := by
  rw [limitLaw, Measure.map_apply measurable_place .univ, preimage_univ, withDensity_apply _ .univ, Measure.restrict_univ,
    lintegral_prod _ (measurable_weightOf hJ).aemeasurable]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (4 * Real.exp (-2) / a₀ ^ 2) * scaleLaw J univ) fun y => ?_).trans
    (by rw [lintegral_const, measure_univ (μ := unitLaw), mul_one])
  have mv : Measurable fun v : ℝ => weight J (y.totalArea + v) := (measurable_weight hJ).comp (measurable_const_add _)
  have e : ∫⁻ y', weight J (y.totalArea + y'.totalArea) ∂unitLaw = ∫⁻ v, weight J (y.totalArea + v) ∂unitArea := by
    rw [← unit_area, lintegral_map mv measurable_totalArea]
  exact (le_of_eq e).trans (weight_bound hJ h0 hJ0 ENNReal.toReal_nonneg)

theorem scaleLaw_point (b : ℝ) : scaleLaw {b} = 0 := by
  have h : (volume : Measure ℝ).restrict {b} = 0 := Measure.restrict_eq_zero.2 Real.volume_singleton
  rw [scaleLaw, h, withDensity_zero_left]

theorem limitLaw_point {b : ℝ} (hb : 0 < b) : limitLaw {b} = 0 := by
  have h := limitLaw_mass (measurableSet_singleton b) hb (fun t ht => le_of_eq (mem_singleton_iff.1 ht).symm)
  rw [scaleLaw_point, Measure.coe_zero, Pi.zero_apply, mul_zero] at h
  exact Measure.measure_univ_eq_zero.1 (le_zero_iff.1 h)

theorem closed_window {a b : ℝ} (ha : 0 < a) (hab : a < b) : limitLaw (Icc a b) = limitLaw (Ico a b) ∧ scaleLaw (Icc a b) = scaleLaw (Ico a b) := by
  have hd : Disjoint (Ico a b) {b} := disjoint_singleton_right.2 fun h => lt_irrefl _ h.2
  rw [← Ico_union_right hab.le, limitLaw_union measurableSet_Ico hd, limitLaw_point (ha.trans hab), add_zero,
    scaleLaw_union (measurableSet_singleton _) hd, scaleLaw_point, add_zero]
  exact ⟨rfl, rfl⟩

/-! ### The grid -/

def cell (a w : ℝ) (i : ℕ) : Set ℝ := Ico (a + i * w) (a + (i + 1 : ℕ) * w)

theorem grid_sum {X : Type} [MeasurableSpace X] (f : Set ℝ → Measure X) (h0 : f ∅ = 0)
    (hu : ∀ J J', MeasurableSet J → MeasurableSet J' → Disjoint J J' → f (J ∪ J') = f J + f J') (a : ℝ) {w : ℝ} (hw : 0 ≤ w) (M : ℕ) :
    f (Ico a (a + M * w)) = ∑ i ∈ Finset.range M, f (cell a w i) := by
  induction M with
  | zero => simp [h0]
  | succ M ih =>
    have h1 : a ≤ a + M * w := by have : 0 ≤ M * w := by positivity
                                  linarith
    have h2 : a + M * w ≤ a + (M + 1 : ℕ) * w := by push_cast; nlinarith
    rw [Finset.sum_range_succ, ← ih, cell, ← Ico_union_Ico_eq_Ico h1 h2]
    exact hu _ _ measurableSet_Ico measurableSet_Ico (Ico_disjoint_Ico_same)

theorem cell_sub {a w b : ℝ} {M i : ℕ} (hw : 0 ≤ w) (hM : a + M * w = b) (hi : i < M) : a ≤ a + i * w ∧ a + (i + 1 : ℕ) * w ≤ b := by
  have h1 : (0 : ℝ) ≤ i * w := by positivity
  have h2 : ((i + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hi
  exact ⟨by linarith, by rw [← hM]; gcongr⟩

theorem cell_subset {a w b : ℝ} {M i : ℕ} (hw : 0 ≤ w) (hM : a + M * w = b) (hi : i < M) : cell a w i ⊆ Icc a b := fun t ht =>
  ⟨(cell_sub hw hM hi).1.trans ht.1, ht.2.le.trans (cell_sub hw hM hi).2⟩

theorem cell_unique {a w t : ℝ} (hw : 0 ≤ w) {i j : ℕ} (hi : t ∈ cell a w i) (hj : t ∈ cell a w j) : i = j := by
  have key : ∀ i j : ℕ, t ∈ cell a w i → t ∈ cell a w j → ¬ i < j := fun i j hi hj h => by
    have h1 : ((i + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast h
    have h2 : a + (i + 1 : ℕ) * w ≤ a + j * w := by gcongr
    exact absurd (hi.2.trans_le h2) (not_lt.2 hj.1)
  exact le_antisymm (not_lt.1 (key j i hj hi)) (not_lt.1 (key i j hi hj))

theorem cell_width {a w t t' : ℝ} {i : ℕ} (h : t ∈ cell a w i) (h' : t' ∈ cell a w i) : |t - t'| ≤ w := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  push_cast at h2 h4
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-! ### The base weights -/

def cellWeight (a w : ℝ) (side : Bool) (η : ℝ) (n i : ℕ) (p : ℕ × ℕ) : ℝ≥0∞ :=
  if InCell side (cell a w i) η n p then ENNReal.ofReal (basePairWeight n p.1 p.2) else 0

def restWeight (a w b : ℝ) (M : ℕ) (side : Bool) (η : ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ≥0∞ :=
  if scaleWindow a b n (tested side p) ∧ ¬ ∃ i < M, InCell side (cell a w i) η n p then ENNReal.ofReal (basePairWeight n p.1 p.2) else 0

theorem split_weight {M : ℕ} {P : ℕ → Prop} {W : Prop} (x : ℝ≥0∞) (h1 : ∀ i < M, P i → W) (h2 : ∀ i j, P i → P j → i = j) :
    ∑ i ∈ Finset.range M, (if P i then x else 0) + (if W ∧ ¬ ∃ i < M, P i then x else 0) = if W then x else 0 := by
  by_cases h : ∃ i < M, P i
  · obtain ⟨i, hi, hP⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj (h2 _ _ h hP)) (fun h => absurd (Finset.mem_range.2 hi) h), ite_eq_left hP,
      ite_eq_left (h1 i hi hP), ite_eq_right (fun h => h.2 ⟨i, hi, hP⟩), add_zero]
  · rw [Finset.sum_eq_zero fun i hi => ite_eq_right fun hP => h ⟨i, Finset.mem_range.1 hi, hP⟩, zero_add]
    exact if_congr (and_iff_left h) rfl rfl

theorem weights_split {a w b : ℝ} {M : ℕ} (hw : 0 ≤ w) (hM : a + M * w = b) (side : Bool) (η : ℝ) (n : ℕ) (p : ℕ × ℕ) :
    ∑ i ∈ Finset.range M, cellWeight a w side η n i p + restWeight a w b M side η n p = windowWeight a b side n p :=
  split_weight _ (fun i hi h => cell_subset hw hM hi h.1) fun i j hi hj => cell_unique hw hi.1 hj.1

/-- For large sizes the weights of every cell are right, and little is left out. -/
theorem grid_ready {a w b : ℝ} (ha : 0 < a) (hab : a < b) {M : ℕ} (hw : 0 ≤ w) (hM : a + M * w = b) (side : Bool) {η : ℝ} (hη : 0 < η)
    {ζ θ : ℝ≥0∞} (hζ : 0 < ζ) (hθ : 0 < θ) (hθ' : θ ≠ ⊤) : ∀ᶠ n : ℕ in atTop, (∀ i ∈ Finset.range M,
      ∑' p, cellWeight a w side η n i p ≤ scaleLaw (cell a w i) univ + ζ ∧ scaleLaw (cell a w i) univ ≤ (∑' p, cellWeight a w side η n i p) + ζ) ∧
      ∑' p, restWeight a w b M side η n p ≤ θ := by
  have hfin : ∀ i ∈ Finset.range M, scaleLaw (cell a w i) univ ≠ ⊤ := fun i hi =>
    (scaleLaw_finite measurableSet_Ico ha (cell_subset hw hM (Finset.mem_range.1 hi))).measure_univ_lt_top.ne
  have hL : scaleLaw (Icc a b) univ ≠ ⊤ := (scaleLaw_finite measurableSet_Icc ha subset_rfl).measure_univ_lt_top.ne
  have t1 : ∀ i ∈ Finset.range M, Tendsto (fun n => ∑' p, cellWeight a w side η n i p) atTop (𝓝 (scaleLaw (cell a w i) univ)) := fun i hi =>
    cell_tendsto base_sum ha hab side (cell_sub hw hM (Finset.mem_range.1 hi)).1 (cell_sub hw hM (Finset.mem_range.1 hi)).2 hη
  have t2 := window_tendsto base_sum ha hab side
  have t3 := tendsto_finsetSum (Finset.range M) t1
  have e1 : ∑ i ∈ Finset.range M, scaleLaw (cell a w i) univ = scaleLaw (Icc a b) univ := by
    have h := grid_sum scaleLaw (by simp [scaleLaw]) (fun J J' _ hJ' h => scaleLaw_union hJ' h) a hw M
    rw [hM] at h
    rw [(closed_window ha hab).2, h, Measure.finsetSum_apply]
  rw [e1] at t3
  have hθ2 : 0 < θ / 2 := ENNReal.div_pos hθ.ne' ENNReal.ofNat_ne_top
  have s1 := (Filter.eventually_all_finset (Finset.range M)).2 fun i hi => (ENNReal.tendsto_nhds (hfin i hi)).1 (t1 i hi) ζ hζ
  filter_upwards [s1, (ENNReal.tendsto_nhds hL).1 t2 _ hθ2, (ENNReal.tendsto_nhds hL).1 t3 _ hθ2] with n h1 h2 h3
  refine ⟨fun i hi => ⟨(h1 i hi).2, tsub_le_iff_right.1 (h1 i hi).1⟩, ?_⟩
  have e2 : windowSum side a b n = ∑ i ∈ Finset.range M, ∑' p, cellWeight a w side η n i p + ∑' p, restWeight a w b M side η n p := by
    have : windowSum side a b n = ∑' p, windowWeight a b side n p := rfl
    rw [this, ← Summable.tsum_finsetSum (fun i _ => ENNReal.summable), ← ENNReal.tsum_add]
    exact tsum_congr fun p => (weights_split hw hM side η n p).symm
  have h4 := h2.2
  have h5 := tsub_le_iff_right.1 h3.1
  rw [e2] at h4
  have h6 : ∑ i ∈ Finset.range M, ∑' p, cellWeight a w side η n i p ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hL, (ENNReal.div_lt_top hθ' two_ne_zero).ne⟩) (le_self_add.trans h4)
  refine (ENNReal.add_le_add_iff_left h6).1 (h4.trans ((add_le_add_left h5 _).trans (le_of_eq ?_)))
  rw [add_assoc, ENNReal.add_halves]

/-- The window of the limit law has positive mass. -/
theorem limitLaw_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) : limitLaw (Icc a b) univ ≠ 0 := by
  have hJ0 : Icc a b ⊆ Ioi 0 := fun t ht => ha.trans_le ht.1
  have fJ := scaleLaw_finite (J := Icc a b) measurableSet_Icc ha subset_rfl
  have e := two_areas measurableSet_Icc hJ0 fJ (G := fun _ => 1) measurable_const
  have mW : Measurable fun q : ℝ × ℝ => weight (Icc a b) (q.1 + q.2) := (measurable_weight measurableSet_Icc).comp (measurable_fst.add measurable_snd)
  have e1 : limitLaw (Icc a b) univ = ∫⁻ x, ∫⁻ y, weight (Icc a b) (x + y) * 1 ∂unitArea ∂unitArea := by
    have mI : Measurable fun x : ℝ => ∫⁻ y, weight (Icc a b) (x + y) * 1 ∂unitArea := by
      simp only [mul_one]; exact Measurable.lintegral_prod_right' mW
    rw [limitLaw, Measure.map_apply measurable_place .univ, preimage_univ, withDensity_apply _ .univ, Measure.restrict_univ,
      lintegral_prod _ (measurable_weightOf measurableSet_Icc).aemeasurable, ← unit_area, lintegral_map (by rw [unit_area]; exact mI) measurable_totalArea]
    refine lintegral_congr fun y => ?_
    have mv : Measurable fun v : ℝ => weight (Icc a b) (y.totalArea + v) * 1 := by
      simp only [mul_one]; exact (measurable_weight measurableSet_Icc).comp (measurable_const_add _)
    rw [lintegral_map mv measurable_totalArea]
    simp only [mul_one]
  rw [e1, ← e]
  have md : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (S03.d q.1 q.2) * (ENNReal.ofReal (S03.d q.1 (1 - q.2)) * 1) :=
    P189.measurable_d.ennreal_ofReal.mul (((P189.measurable_d.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))).ennreal_ofReal).mul_const _)
  intro h0
  rw [lintegral_eq_zero_iff (Measurable.lintegral_prod_right' md)] at h0
  have h1 : ∀ᵐ t ∂scaleLaw (Icc a b), False := by
    have h2 : ∀ᵐ t ∂scaleLaw (Icc a b), t ∈ Icc a b := by
      unfold scaleLaw
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)
    filter_upwards [h0, h2] with t ht ht'
    have t0 : 0 < t := ha.trans_le ht'.1
    have h3 := (lintegral_eq_zero_iff (md.comp measurable_prodMk_left)).1 ht
    have h4 : volume (Ioo (0 : ℝ) 1) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 h3)
      intro v hv hv0
      have p1 : 0 < S03.d t v := by rw [S03.d, ite_eq_left hv.1]; have := hv.1; positivity
      have p2 : 0 < S03.d t (1 - v) := by
        have h5 : 0 < 1 - v := by linarith [hv.2]
        rw [S03.d, ite_eq_left h5]; positivity
      have hv0' : ENNReal.ofReal (S03.d t v) * (ENNReal.ofReal (S03.d t (1 - v)) * 1) = 0 := hv0
      rw [mul_one] at hv0'
      exact mul_ne_zero (ENNReal.ofReal_pos.2 p1).ne' (ENNReal.ofReal_pos.2 p2).ne' hv0'
    rw [Real.volume_Ioo] at h4
    norm_num at h4
  have h5 : scaleLaw (Icc a b) univ = 0 := by simpa using ae_iff.1 h1
  have h6 : scaleLaw (Icc a b) univ ≠ 0 := by
    unfold scaleLaw
    rw [withDensity_apply _ .univ, Measure.restrict_univ, Ne, lintegral_eq_zero_iff (by unfold cp; fun_prop)]
    intro h7
    have h8 : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc a b), False := by
      filter_upwards [h7, ae_restrict_mem measurableSet_Icc] with t h1 h2
      have t0 : 0 < t := ha.trans_le h2.1
      exact absurd h1 (ENNReal.ofReal_pos.2 (mul_pos cp_pos (zpow_pos t0 _))).ne'
    have h9 : (volume : Measure ℝ).restrict (Icc a b) univ = 0 := by simpa using ae_iff.1 h8
    rw [Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.ofReal_eq_zero] at h9
    linarith
  exact h6 h5

end CriticalFK.P494
