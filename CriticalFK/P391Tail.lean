import CriticalFK.P390ManyToOne
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P391
open S19

lemma visits_measurable (P : ℝ) (k : ℕ) : Measurable (spineVisits P k) := by
  exact Measurable.tsum fun j =>
    (measurable_of_countable fun q : ℕ =>
      if InPerimeterBand P k q then (1 : ℝ≥0∞) else 0).comp (measurable_pi_apply j)

lemma visits_le_tail_sum (P : ℝ) (k : ℕ) (x : ℕ → ℕ) :
    spineVisits P k x ≤ ∑' m : ℕ, if (m + 1 : ℕ) ≤ spineVisits P k x then 1 else 0 := by
  unfold spineVisits
  conv_lhs => rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  refine (Finset.sum_le_sum_of_subset (Finset.range_mono n.le_succ)).trans ?_
  rw [← P390.cnt_pre]
  set c := P390.cnt (InPerimeterBand P k) (P390.pre n x)
  calc
    (c : ℝ≥0∞) = ∑ m ∈ Finset.range c, (1 : ℝ≥0∞) := by simp
    _ = ∑ m ∈ Finset.range c,
        if (m + 1 : ℕ) ≤ (∑' j, if InPerimeterBand P k (x j) then (1 : ℝ≥0∞) else 0)
        then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [ite_eq_left]
      apply (P390.visits_iff _ _ (by omega : 0 < m + 1)).mpr
      exact ⟨n, by simpa [c] using (Finset.mem_range.mp hm)⟩
    _ ≤ _ := ENNReal.sum_le_tsum _

lemma mean_visits_le_tails (μ : Measure (ℕ → ℕ)) (P : ℝ) (k : ℕ) :
    (∫⁻ x, spineVisits P k x ∂μ) ≤
      ∑' m : ℕ, μ {x | (m + 1 : ℕ) ≤ spineVisits P k x} := by
  calc
    _ ≤ ∫⁻ x, ∑' m : ℕ, if (m + 1 : ℕ) ≤ spineVisits P k x then 1 else 0 ∂μ :=
      lintegral_mono (visits_le_tail_sum P k)
    _ = _ := by
      rw [lintegral_tsum]
      · apply tsum_congr
        intro m
        have hm : MeasurableSet {x | (m + 1 : ℕ) ≤ spineVisits P k x} :=
          measurableSet_le measurable_const (visits_measurable P k)
        simpa only [Set.indicator, Pi.one_apply, Set.mem_setOf] using
          lintegral_indicator_one (μ := μ) (s := {x | (m + 1 : ℕ) ≤ spineVisits P k x}) hm
      · intro m
        exact (measurable_const.ite (measurableSet_le measurable_const (visits_measurable P k))
          measurable_const).aemeasurable

lemma tsum_block_geometric (r : ℝ≥0∞) {L : ℕ} (hL : 0 < L) :
    (∑' m : ℕ, r ^ (m / L)) = (L : ℝ≥0∞) * (1 - r)⁻¹ := by
  let : NeZero L := ⟨hL.ne'⟩
  rw [← (Nat.divModEquiv L).symm.tsum_eq]
  simp only [Nat.divModEquiv_symm_apply]
  have he (m : ℕ) (j : Fin L) : (m * L + j.val) / L = m := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt j.isLt, zero_add]
  simp only [he, ENNReal.tsum_prod', tsum_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.tsum_mul_left,
    ENNReal.tsum_geometric]

lemma mean_visits_bound (μ : Measure (ℕ → ℕ)) (P : ℝ) (k : ℕ)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {L : ℕ} (hL : 0 < L)
    (ht : ∀ m : ℕ, μ {x | (m : ℝ≥0∞) ≤ spineVisits P k x} ≤
      ENNReal.ofReal ((1 - q) ^ ((m - 1) / L))) :
    (∫⁻ x, spineVisits P k x ∂μ) ≤ ENNReal.ofReal ((L : ℝ) / q) := by
  calc
    _ ≤ ∑' m : ℕ, ENNReal.ofReal ((1 - q) ^ (m / L)) :=
      (mean_visits_le_tails μ P k).trans (ENNReal.tsum_le_tsum fun m => by simpa using ht (m + 1))
    _ = ENNReal.ofReal ((L : ℝ) / q) := by
      simp only [ENNReal.ofReal_pow (sub_nonneg.mpr hq1)]
      rw [tsum_block_geometric _ hL, ENNReal.ofReal_sub _ hq.le, ENNReal.ofReal_one,
        ENNReal.sub_sub_cancel ENNReal.one_ne_top (show ENNReal.ofReal q ≤ 1 by simpa using ENNReal.ofReal_le_ofReal hq1)]
      rw [ENNReal.ofReal_div_of_pos hq, ENNReal.ofReal_natCast, div_eq_mul_inv]

end CriticalFK.P391
