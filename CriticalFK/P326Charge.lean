import CriticalFK.S15StatementsBudgets
import Mathlib.Algebra.Order.Chebyshev

/-! P326: U8.5-charge, without hypotheses. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P326

/-! ### Charge -/

/-- Cauchy–Schwarz in `ℝ≥0∞`, only the nonzero terms counted. -/
theorem sq_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ i ∈ s, f i)^2 ≤ ((s.filter (fun i => f i ≠ 0)).card : ℝ≥0∞) * ∑ i ∈ s, (f i)^2 := by
  by_cases htop : ∃ i ∈ s, f i = ∞
  · obtain ⟨i, hi, hfi⟩ := htop
    have h1 : ∑ i ∈ s, (f i)^2 = ∞ := ENNReal.sum_eq_top.mpr ⟨i, hi, by simp [hfi]⟩
    have h2 : ((s.filter (fun i => f i ≠ 0)).card : ℝ≥0∞) ≠ 0 := by
      have : (s.filter (fun i => f i ≠ 0)).Nonempty :=
        ⟨i, Finset.mem_filter.mpr ⟨hi, by simp [hfi]⟩⟩
      exact_mod_cast this.card_pos.ne'
    rw [h1, ENNReal.mul_top h2]
    exact le_top
  · push Not at htop
    have e1 : ∑ i ∈ s, f i = ∑ i ∈ s.filter (fun i => f i ≠ 0), f i :=
      (Finset.sum_filter_ne_zero s).symm
    have hf : ∀ i ∈ s.filter (fun i => f i ≠ 0), f i = ((f i).toNNReal : ℝ≥0∞) := fun i hi =>
      (ENNReal.coe_toNNReal (htop i (Finset.mem_filter.mp hi).1)).symm
    have key := sq_sum_le_card_mul_sum_sq (s := s.filter (fun i => f i ≠ 0))
      (f := fun i => (f i).toNNReal)
    calc (∑ i ∈ s, f i)^2
        = (∑ i ∈ s.filter (fun i => f i ≠ 0), ((f i).toNNReal : ℝ≥0∞))^2 := by
          rw [e1, Finset.sum_congr rfl hf]
      _ ≤ ((s.filter (fun i => f i ≠ 0)).card : ℝ≥0∞) *
            ∑ i ∈ s.filter (fun i => f i ≠ 0), ((f i).toNNReal : ℝ≥0∞)^2 := by
          exact_mod_cast key
      _ = ((s.filter (fun i => f i ≠ 0)).card : ℝ≥0∞) *
            ∑ i ∈ s.filter (fun i => f i ≠ 0), (f i)^2 := by
          congr 1
          exact Finset.sum_congr rfl fun i hi => by rw [← hf i hi]
      _ ≤ _ := by
          gcongr
          exact Finset.filter_subset _ _

/-- Pointwise bound: first over the `N+1` labels, then inside one label. -/
theorem sq_sum_labels {m : ℕ} (N M : ℕ) (label : Fin m → ℤ) (v : Fin m → ℝ≥0∞)
    (hl : ∀ s, (N : ℤ) ≤ label s ∧ label s ≤ 2*N)
    (hM : ∀ i, (Finset.univ.filter (fun s => label s = i ∧ v s ≠ 0)).card ≤ M) :
    (∑ s, v s)^2 ≤ ((N : ℝ≥0∞) + 1) * (M * ∑ s, (v s)^2) := by
  have hmap : ∀ s ∈ (Finset.univ : Finset (Fin m)), label s ∈ Finset.Icc (N : ℤ) (2*N) :=
    fun s _ => Finset.mem_Icc.mpr (hl s)
  have hcard : ((Finset.Icc (N : ℤ) (2*N)).card : ℝ≥0∞) = (N : ℝ≥0∞) + 1 := by
    have : (Finset.Icc (N : ℤ) (2*N)).card = N + 1 := by rw [Int.card_Icc]; omega
    rw [this]; push_cast; rfl
  rw [← Finset.sum_fiberwise_of_maps_to hmap v,
    ← Finset.sum_fiberwise_of_maps_to hmap (fun s => (v s)^2)]
  refine (sq_sum_le _ _).trans ?_
  rw [← hcard]
  refine mul_le_mul' (by exact_mod_cast Finset.card_filter_le _ _) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (sq_sum_le _ _).trans ?_
  refine mul_le_mul' ?_ le_rfl
  rw [Finset.filter_filter]
  exact_mod_cast hM i

theorem U8_5_charge_of : CriticalFK.S15.U8_5_charge := by
  intro X _ _ _ A m N M label r f b C V hN _ hC hV hl hf hM hr hE
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  -- energy of the sum
  have h1 : S15.energy A (S15.chargeDensity N f) ≤
      ((N : ℝ≥0∞)⁻¹)^2 * (((N : ℝ≥0∞) + 1) * (M * ∑ s, S15.energy A (f s))) := by
    have hm : ∀ s, Measurable (fun x => (f s x)^2) := fun s => (hf s).pow_const 2
    unfold S15.energy S15.chargeDensity
    rw [← lintegral_finsetSum _ (fun s _ => hm s),
      ← lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun s _ => hm s)),
      ← lintegral_const_mul _ ((Finset.measurable_fun_sum _ (fun s _ => hm s)).const_mul _),
      ← lintegral_const_mul _
        (((Finset.measurable_fun_sum _ (fun s _ => hm s)).const_mul _).const_mul _)]
    refine lintegral_mono fun x => ?_
    simp only [mul_pow]
    gcongr
    exact sq_sum_labels N M label (fun s => f s x) hl (fun i => hM i x)
  -- sum of the squared radii over all labels
  have h2 : ∑ s, (r s)^2 ≤ ((N : ℝ) + 1) * V := by
    have hmap : ∀ s ∈ (Finset.univ : Finset (Fin m)), label s ∈ Finset.Icc (N : ℤ) (2*N) :=
      fun s _ => Finset.mem_Icc.mpr (hl s)
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun s => (r s)^2)]
    refine (Finset.sum_le_card_nsmul _ _ V (fun i _ => hr i)).trans (le_of_eq ?_)
    have : (Finset.Icc (N : ℤ) (2*N)).card = N + 1 := by rw [Int.card_Icc]; omega
    rw [this, nsmul_eq_mul]; push_cast; rfl
  have h3 : ENNReal.ofReal b * ∑ s, S15.energy A (f s) ≤
      ENNReal.ofReal (C * (((N : ℝ) + 1) * V)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun s _ => hE s).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => by positivity), ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc ENNReal.ofReal b * S15.energy A (S15.chargeDensity N f)
      ≤ ENNReal.ofReal b *
          (((N : ℝ≥0∞)⁻¹)^2 * (((N : ℝ≥0∞) + 1) * (M * ∑ s, S15.energy A (f s)))) := by gcongr
    _ = ((N : ℝ≥0∞)⁻¹)^2 * (((N : ℝ≥0∞) + 1) *
          (M * (ENNReal.ofReal b * ∑ s, S15.energy A (f s)))) := by ring
    _ ≤ ((N : ℝ≥0∞)⁻¹)^2 * (((N : ℝ≥0∞) + 1) *
          (M * ENNReal.ofReal (C * (((N : ℝ) + 1) * V)))) := by gcongr
    _ = ENNReal.ofReal (((N : ℝ)⁻¹)^2 * (((N : ℝ) + 1) * (M * (C * (((N : ℝ) + 1) * V))))) := by
        rw [ENNReal.ofReal_mul (p := ((N : ℝ)⁻¹)^2) (by positivity),
          ENNReal.ofReal_mul (p := (N : ℝ) + 1) (q := M * (C * (((N : ℝ) + 1) * V)))
            (by positivity),
          ENNReal.ofReal_mul (p := (M : ℝ)) (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hNpos,
          ENNReal.ofReal_add hNpos.le zero_le_one]
        simp
    _ ≤ ENNReal.ofReal (4 * M * C * V) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : ((N : ℝ)⁻¹)^2 * (((N : ℝ) + 1) * (M * (C * (((N : ℝ) + 1) * V)))) =
            (((N : ℝ) + 1) / N)^2 * (M * C * V) := by field_simp
        have h4 : ((N : ℝ) + 1) / N ≤ 2 := by rw [div_le_iff₀ hNpos]; linarith
        have h5 : (((N : ℝ) + 1) / N)^2 ≤ 4 := by
          have : 0 ≤ ((N : ℝ) + 1) / N := by positivity
          nlinarith
        have h6 : 0 ≤ (M : ℝ) * C * V := by positivity
        rw [e]
        nlinarith

end CriticalFK.P326
