import CriticalFK.P162SampledLaw
import CriticalFK.F04PairMarkov
import Mathlib.Probability.Independence.InfinitePi
import MoT.Pf.S19_N7b

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

lemma raw_pair_independent_increments :
    HasIndepIncrements (fun t (w : S07.RawPath) => w.val t) S07.rawCauchyLaw := by
  let _ := rawCauchy_spec.1
  intro n t ht
  apply MoT.Pf.S19_N7.iIndepFun_of_prefix
  intro k
  let s := t k.castSucc
  have hp (j : {j : Fin n // j < k}) : t j.val.succ ≤ s :=
    ht (Fin.succ_le_castSucc_iff.mpr j.property)
  have hp' (j : {j : Fin n // j < k}) : t j.val.castSucc ≤ s :=
    (ht (Fin.castSucc_le_succ _)).trans (hp j)
  have hnext : s ≤ t k.succ := ht (Fin.castSucc_le_succ _)
  have H := (F04.Markov.raw_past_future rawCauchy_spec s).comp
    (φ := fun (p : Iic s → ℝ × ℝ) (j : {j : Fin n // j < k}) =>
      p ⟨t j.val.succ, hp j⟩ - p ⟨t j.val.castSucc, hp' j⟩)
    (ψ := fun (p : ℝ≥0 → ℝ × ℝ) => p (t k.succ - s))
    (show Measurable (fun (p : Iic s → ℝ × ℝ)
        (j : {j : Fin n // j < k}) =>
        p ⟨t j.val.succ, hp j⟩ - p ⟨t j.val.castSucc, hp' j⟩) from
      measurable_pi_iff.mpr fun j =>
        (measurable_pi_apply _).sub (measurable_pi_apply _))
    (show Measurable (fun (p : ℝ≥0 → ℝ × ℝ) => p (t k.succ - s)) from
      measurable_pi_apply _)
  simpa only [Function.comp_def, add_tsub_cancel_of_le hnext] using H

def cauchyStepLaw (h : ℝ≥0) : Measure (ℝ × ℝ) :=
  (cauchyMeasure 0 (F04.cauchyTimeScale h)).prod
    (cauchyMeasure 0 (F04.cauchyTimeScale h))

instance cauchyStepLaw_probability (h : ℝ≥0) : IsProbabilityMeasure (cauchyStepLaw h) := by
  unfold cauchyStepLaw
  infer_instance

def gridIncrements (h : ℝ≥0) (w : S07.RawPath) : ℕ → ℝ × ℝ :=
  fun j => w.val (((j + 1 : ℕ) : ℝ≥0) * h) - w.val ((j : ℝ≥0) * h)

lemma measurable_gridIncrements (h : ℝ≥0) : Measurable (gridIncrements h) := by
  apply measurable_pi_iff.mpr
  intro j
  exact ((measurable_pi_apply _).comp measurable_subtype_coe).sub
    ((measurable_pi_apply _).comp measurable_subtype_coe)

lemma cauchy_grid_hasLaw (h : ℝ≥0) :
    HasLaw (gridIncrements h) (Measure.infinitePi (fun _ : ℕ => cauchyStepLaw h))
      S07.rawCauchyLaw := by
  have ht : Monotone (fun j : ℕ => (j : ℝ≥0) * h) :=
    fun i j hij => mul_le_mul_of_nonneg_right (by exact_mod_cast hij) h.property
  have hi := raw_pair_independent_increments.nat ht
  apply hi.hasLaw_infinitePi _ (measurable_gridIncrements h).aemeasurable
  intro j
  have hs : ((j + 1 : ℕ) : ℝ≥0) * h - (j : ℝ≥0) * h = h := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_tsub_cancel_left]
  simpa only [hs, cauchyStepLaw, Nat.succ_eq_add_one] using F04.raw_pair_increment rawCauchy_spec (ht (Nat.le_succ j))

/-- Cumulative sums on the same deterministic mesh as the reference walk. -/
def sumPath (h : ℝ≥0) (z : ℝ × ℝ) (w : ℕ → ℝ × ℝ) : VectorPath :=
  GMCTilings.stepPath h (fun j => pairVector (z + ∑ i ∈ Finset.range j, w i))

lemma measurable_sumPath (h : ℝ≥0) (z : ℝ × ℝ) : Measurable (sumPath h z) := by
  apply (GMCTilings.CadlagPath.measurable_stepPath h).comp
  apply measurable_pi_iff.mpr
  intro j
  exact continuous_pairVector.measurable.comp (measurable_const.add
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i))

lemma gridIncrements_sum (h : ℝ≥0) (w : S07.RawPath) (j : ℕ) :
    (∑ i ∈ Finset.range j, gridIncrements h w i) =
      w.val ((j : ℝ≥0) * h) - w.val 0 := by
  simpa only [gridIncrements, Nat.cast_zero, zero_mul] using
    Finset.sum_range_sub (fun i : ℕ => w.val ((i : ℝ≥0) * h)) j

lemma sumPath_gridIncrements {h : ℝ≥0} (hh : 0 < h) (z : ℝ × ℝ)
    (w : S07.RawPath) (hw : w.val 0 = 0) :
    sumPath h z (gridIncrements h w) = translateVector z (gridSample h (vectorVersion w)) := by
  apply GMCTilings.CadlagPath.ext
  funext t
  rw [translateVector_apply, gridSample_apply hh]
  simp only [sumPath, GMCTilings.stepPath, dite_eq_left hh, GMCTilings.stepFun,
    gridIncrements_sum, hw, sub_zero]
  rw [vector_eq_pair, vectorVersion_eval]
  ext i
  fin_cases i <;> rfl

theorem cauchy_sumPath_law {h : ℝ≥0} (hh : 0 < h) (z : ℝ × ℝ) :
    (Measure.infinitePi (fun _ : ℕ => cauchyStepLaw h)).map (sumPath h z) =
      rawVectorLaw.map (fun x => translateVector z (gridSample h x)) := by
  rw [← (cauchy_grid_hasLaw h).map_eq,
    Measure.map_map (measurable_sumPath h z) (measurable_gridIncrements h), rawVectorLaw,
    Measure.map_map (show Measurable (fun x => translateVector z (gridSample h x)) from
      (measurable_translateVector z).comp (measurable_gridSample h))
      measurable_vectorVersion]
  apply Measure.map_congr
  filter_upwards [rawCauchy_spec.2.1.zero, rawCauchy_spec.2.2.1.zero] with w h1 h2
  exact sumPath_gridIncrements hh z w (Prod.ext h1 h2)

end CriticalFK.P162
