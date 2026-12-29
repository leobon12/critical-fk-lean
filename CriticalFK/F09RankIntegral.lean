import CriticalFK.F09Forest
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open scoped BigOperators
open MeasureTheory Set
namespace CriticalFK.F09

variable {E L : Type*} [Fintype E] [Fintype L]

def finiteRank (M : Matrix E L ℤ) (p : Finset E × Finset L) : ℝ :=
  (Matrix.rank (fun (i : p.1) (j : p.2) => (M i.val j.val : ℚ)) : ℝ)

theorem thresholdRank_eq_finiteRank (M : Matrix E L ℤ) (w : E → ℝ) (a : L → ℝ)
    (t : ℝ) : (thresholdRank M w a t : ℝ) = finiteRank M
      (Finset.univ.filter (fun e => Real.log (w e) ≤ t),
       Finset.univ.filter (fun l => t ≤ Real.log (a l))) := by
  classical
  let s := Finset.univ.filter (fun e => Real.log (w e) ≤ t)
  let u := Finset.univ.filter (fun l => t ≤ Real.log (a l))
  let er : {e // Real.log (w e) ≤ t} ≃ s :=
    Equiv.subtypeEquivRight (fun e => by simp [s])
  let ec : {l // t ≤ Real.log (a l)} ≃ u :=
    Equiv.subtypeEquivRight (fun l => by simp [u])
  have h := Matrix.rank_submatrix
    (fun (i : s) (j : u) => (M i.val j.val : ℚ)) er ec
  exact congrArg (fun n : ℕ => (n : ℝ)) h

theorem measurable_thresholdRank (M : Matrix E L ℤ) (w : E → ℝ) (a : L → ℝ) :
    Measurable (fun t : ℝ => (thresholdRank M w a t : ℝ)) := by
  classical
  have hs : Measurable (fun t : ℝ => Finset.univ.filter (fun e => Real.log (w e) ≤ t)) := by
    apply measurable_finset_iff.mpr
    intro e
    simpa using measurableSet_setOfPred.mp (measurableSet_le measurable_const measurable_id)
  have hu : Measurable (fun t : ℝ => Finset.univ.filter (fun l => t ≤ Real.log (a l))) := by
    apply measurable_finset_iff.mpr
    intro l
    simpa using measurableSet_setOfPred.mp (measurableSet_le measurable_id measurable_const)
  simpa only [thresholdRank_eq_finiteRank, Function.comp_def] using
    (measurable_of_countable (finiteRank M)).comp (hs.prodMk hu)

theorem thresholdRank_le (M : Matrix E L ℤ) (w : E → ℝ) (a : L → ℝ) (t : ℝ) :
    thresholdRank M w a t ≤ Fintype.card E := by
  classical
  exact (Matrix.rank_submatrix_le (fun e l => (M e l : ℚ))
    (fun i : {e // Real.log (w e) ≤ t} => i.val)
    (fun j : {l // t ≤ Real.log (a l)} => j.val)).trans
      (Matrix.rank_le_card_height _)

theorem thresholdRank_eq_zero_below (M : Matrix E L ℤ) (w : E → ℝ) (a : L → ℝ)
    (lo t : ℝ) (hlo : ∀ e, lo ≤ Real.log (w e)) (ht : t < lo) :
    thresholdRank M w a t = 0 := by
  classical
  let : IsEmpty {e // Real.log (w e) ≤ t} :=
    ⟨fun e => (not_le_of_gt (ht.trans_le (hlo e.val))) e.property⟩
  apply Nat.eq_zero_of_le_zero
  simpa [thresholdRank] using Matrix.rank_le_card_height
    (fun (i : {e // Real.log (w e) ≤ t})
      (j : {l // t ≤ Real.log (a l)}) => (M i.val j.val : ℚ))

theorem thresholdRank_eq_zero_above (M : Matrix E L ℤ) (w : E → ℝ) (a : L → ℝ)
    (hi t : ℝ) (hhi : ∀ l, Real.log (a l) ≤ hi) (ht : hi < t) :
    thresholdRank M w a t = 0 := by
  classical
  let : IsEmpty {l // t ≤ Real.log (a l)} :=
    ⟨fun l => (not_le_of_gt ((hhi l.val).trans_lt ht)) l.property⟩
  apply Nat.eq_zero_of_le_zero
  simpa [thresholdRank] using Matrix.rank_le_card_width
    (fun (i : {e // Real.log (w e) ≤ t})
      (j : {l // t ≤ Real.log (a l)}) => (M i.val j.val : ℚ))

/-- The rank integral is an ordinary finite Lebesgue integral; no use is made
of the convention assigning zero to nonintegrable functions. -/
theorem integrable_thresholdRank (M : Matrix E L ℤ) (w : E → ℝ) (a : L → ℝ) :
    Integrable (fun t : ℝ => (thresholdRank M w a t : ℝ)) := by
  classical
  obtain ⟨lo, hlo⟩ := (Set.finite_range (fun e => Real.log (w e))).bddBelow
  obtain ⟨hi, hhi⟩ := (Set.finite_range (fun l => Real.log (a l))).bddAbove
  have hz (t : ℝ) (ht : t ∉ Icc lo hi) : thresholdRank M w a t = 0 := by
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · exact thresholdRank_eq_zero_below M w a lo t (fun e => hlo ⟨e, rfl⟩) ht
    · exact thresholdRank_eq_zero_above M w a hi t (fun l => hhi ⟨l, rfl⟩) ht
  have hconst : Integrable ((Icc lo hi).indicator (fun _ : ℝ => (Fintype.card E : ℝ))) := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  apply hconst.mono' (measurable_thresholdRank M w a).aestronglyMeasurable
  filter_upwards [] with t
  by_cases ht : t ∈ Icc lo hi
  · simp only [Set.indicator_of_mem ht, Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast thresholdRank_le M w a t
  · simp [Set.indicator_of_notMem ht, hz t ht]

/-- Integration of disjoint scale bands, using the independently proved
colored-forest rank estimate. -/
theorem forest_bands_le_rankIntegral (M : Matrix E L ℤ) (w : E → ℝ) (a : L → ℝ)
    (g : ℝ) (hg : 0 ≤ g) {J : Type*} [Fintype J]
    (bands : J → ForestBand M w a) (lost : J → ℕ)
    (hwidth : ∀ j, g ≤ (bands j).upper - (bands j).lower)
    (hdisjoint : Pairwise fun i j => Disjoint
      (Ioc (bands i).lower (bands i).upper) (Ioc (bands j).lower (bands j).upper))
    (hlost : ∀ j, (bands j).forest.size - lost j ≤ (bands j).precise.card) :
    g * ∑ j, ((bands j).forest.size - lost j : ℕ) ≤ rankIntegral M w a := by
  classical
  let f (j : J) : ℝ → ℝ := (Ioc (bands j).lower (bands j).upper).indicator
    (fun _ => ((bands j).forest.size - lost j : ℕ))
  have hf (j : J) : Integrable (f j) := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hmono (t : ℝ) : (∑ j, f j t) ≤ (thresholdRank M w a t : ℝ) := by
    by_cases h : ∃ j, t ∈ Ioc (bands j).lower (bands j).upper
    · obtain ⟨j, hj⟩ := h
      rw [Finset.sum_eq_single j]
      · change (Ioc (bands j).lower (bands j).upper).indicator
          (fun _ : ℝ => (((bands j).forest.size - lost j : ℕ) : ℝ)) t ≤ _
        rw [Set.indicator_of_mem hj]
        exact_mod_cast (hlost j).trans
          (forest_threshold_rank M w a (bands j) t ⟨hj.1.le, hj.2⟩)
      · intro i _ hij
        have hi : t ∉ Ioc (bands i).lower (bands i).upper := fun hi =>
          Set.disjoint_left.mp (hdisjoint hij) hi hj
        exact Set.indicator_of_notMem hi _
      · simp
    · have hz : ∀ j, f j t = 0 := fun j =>
        Set.indicator_of_notMem (fun hj => h ⟨j, hj⟩) _
      simp only [hz, Finset.sum_const_zero]
      positivity
  have hband (j : J) : g * ((bands j).forest.size - lost j : ℕ) ≤ ∫ t, f j t := by
    have hle : (bands j).lower ≤ (bands j).upper := by linarith [hwidth j]
    dsimp only [f]
    rw [integral_indicator_const _ measurableSet_Ioc]
    simp only [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle),
      smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hwidth j) (Nat.cast_nonneg _)
  calc g * ∑ j, ((bands j).forest.size - lost j : ℕ)
      = ∑ j, g * ((bands j).forest.size - lost j : ℕ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ ∑ j, ∫ t, f j t := Finset.sum_le_sum (fun j _ => hband j)
    _ = ∫ t, ∑ j, f j t := (integral_finsetSum _ (fun j _ => hf j)).symm
    _ ≤ rankIntegral M w a := integral_mono (integrable_finsetSum _ (fun j _ => hf j))
        (integrable_thresholdRank M w a) hmono

#print axioms integrable_thresholdRank
#print axioms forest_bands_le_rankIntegral
end CriticalFK.F09
