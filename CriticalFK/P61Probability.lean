import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P61

variable {Ω ι J : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsFiniteMeasure P] [Fintype J]

lemma markov_bound {X : Ω → ℝ} (hX : Integrable X P)
    (hX0 : 0 ≤ᵐ[P] X) {a b : ℝ} (ha : 0 < a) (hb : ∫ ω, X ω ∂P ≤ b) :
    P {ω | a ≤ X ω} ≤ ENNReal.ofReal (b / a) := by
  have hb0 : 0 ≤ b := (integral_nonneg_of_ae hX0).trans hb
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (div_nonneg hb0 ha.le)]
  exact (le_div_iff₀ ha).mpr (by
    simpa only [mul_comm, measureReal_def] using
      (mul_meas_ge_le_integral_of_nonneg hX0 hX a).trans hb)

/-- Passing a finite union of strict upper tails to a probability limit. -/
lemma finite_limit_tail {l : Filter ι} [NeBot l]
    {X : J → ι → Ω → ℝ} {Y : J → Ω → ℝ}
    (hconv : ∀ j, TendstoInMeasure P (X j) l (Y j))
    (A : Set Ω) {η : ℝ} (hη : 0 < η) {B : ℝ≥0∞}
    (hbound : ∀ᶠ i in l, P {ω | ω ∈ A ∧ ∃ j, η < X j i ω} ≤ B) :
    P {ω | ω ∈ A ∧ ∃ j, 2 * η < Y j ω} ≤ B := by
  have hc : Tendsto (fun i => ∑ j, P {ω | η ≤ ‖X j i ω - Y j ω‖}) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum Finset.univ
        (fun j _ => (tendstoInMeasure_iff_norm.mp (hconv j)) η hη)
  have hcB : Tendsto (fun i => (∑ j, P {ω | η ≤ ‖X j i ω - Y j ω‖}) + B)
      l (𝓝 B) := by simpa only [zero_add] using hc.add_const B
  apply ge_of_tendsto hcB
  filter_upwards [hbound] with i hi
  calc
    P {ω | ω ∈ A ∧ ∃ j, 2 * η < Y j ω} ≤
        P ((⋃ j, {ω | η ≤ ‖X j i ω - Y j ω‖}) ∪
          {ω | ω ∈ A ∧ ∃ j, η < X j i ω}) := by
      apply measure_mono
      rintro ω ⟨hA, j, hj⟩
      by_cases hx : η < X j i ω
      · exact Or.inr ⟨hA, j, hx⟩
      · apply Or.inl
        apply mem_iUnion.mpr
        refine ⟨j, ?_⟩
        change η ≤ ‖X j i ω - Y j ω‖
        rw [Real.norm_eq_abs]
        have hab := neg_le_abs (X j i ω - Y j ω)
        linarith
    _ ≤ (∑ j, P {ω | η ≤ ‖X j i ω - Y j ω‖}) + B :=
      (measure_union_le _ _).trans
        (add_le_add (measure_iUnion_fintype_le _ _) hi)

/-- Sum the bad terms before applying Markov; sum the squares of the good terms. -/
lemma finite_split_tail {X G D : J → Ω → ℝ} {A : Set Ω} {η a b : ℝ}
    (hη : 0 < η)
    (hD0 : ∀ᵐ ω ∂P, ∀ j, 0 ≤ D j ω)
    (hcomp : ∀ᵐ ω ∂P, ω ∈ A → ∀ j, 2 * X j ω ≤ G j ω + D j ω)
    (hGi : Integrable (fun ω => ∑ j, (G j ω) ^ 2) P)
    (hDi : Integrable (fun ω => ∑ j, D j ω) P)
    (hGa : (∫ ω, ∑ j, (G j ω) ^ 2 ∂P) ≤ a)
    (hDb : (∫ ω, ∑ j, D j ω ∂P) ≤ b) :
    P {ω | ω ∈ A ∧ ∃ j, η < X j ω} ≤ ENNReal.ofReal (a / η ^ 2 + b / η) := by
  have ha0 : 0 ≤ a := (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hGa
  have hb0 : 0 ≤ b := (integral_nonneg_of_ae (hD0.mono fun _ h =>
    Finset.sum_nonneg fun j _ => h j)).trans hDb
  calc
    P {ω | ω ∈ A ∧ ∃ j, η < X j ω} ≤
        P ({ω | η ^ 2 ≤ ∑ j, (G j ω) ^ 2} ∪ {ω | η ≤ ∑ j, D j ω}) := by
      apply measure_mono_ae
      filter_upwards [hD0, hcomp] with ω hD hc
      rintro ⟨hA, j, hj⟩
      by_cases hg : η < G j ω
      · left
        have hsq : η ^ 2 ≤ (G j ω) ^ 2 := by nlinarith
        exact hsq.trans (Finset.single_le_sum (fun k _ => sq_nonneg (G k ω))
          (Finset.mem_univ j))
      · right
        have hd : η ≤ D j ω := by have := hc hA j; linarith
        exact hd.trans (Finset.single_le_sum (fun k _ => hD k) (Finset.mem_univ j))
    _ ≤ ENNReal.ofReal (a / η ^ 2) + ENNReal.ofReal (b / η) :=
      (measure_union_le _ _).trans (add_le_add
        (markov_bound hGi (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (sq_pos_of_pos hη) hGa)
        (markov_bound hDi (hD0.mono fun _ h => Finset.sum_nonneg fun j _ => h j) hη hDb))
    _ = _ := (ENNReal.ofReal_add (div_nonneg ha0 (sq_nonneg η))
      (div_nonneg hb0 hη.le)).symm

end CriticalFK.P61
