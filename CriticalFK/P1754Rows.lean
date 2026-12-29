import CriticalFK.P1429Algebra
import CriticalFK.P1428Algebra
import CriticalFK.P1402Defs
import CriticalFK.P1431Total

/-! P1754: what a raw key of positive reference mass satisfies, and its block rows read from the scales. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1754
open I01 P1298 P1429 P1428

variable (c : FiniteChartCode)

def headOf (s : ChartScales) : Fin c.firsts → ℝ := fun i => s.1 i.val

theorem headOf_continuous : Continuous (headOf c) :=
  continuous_pi fun i => (continuous_apply i.val).comp continuous_fst

/-- Rows of given scaled first integers; discrepancies and constants are dropped. -/
def rowsAt (x : Fin c.firsts → ℝ) : RowNumbers c :=
  fun b i => (compiledRow c c.rows[b][i]).compile.macroscopic x

theorem rowsAt_continuous : Continuous (rowsAt c) := by
  refine continuous_pi fun b => continuous_pi fun i => ?_
  unfold rowsAt S12.IntegerRow.macroscopic
  fun_prop

theorem head_key (P : ℝ) (k : RawChartKey c) :
    headOf c (keyScales c P k) = fun i => (k.2.2.1 i : ℝ) / P := by
  funext i
  simp only [headOf, keyScales, i.isLt, dite_true, Fin.eta]

theorem rows_exact (P : ℝ) (Y : Fin c.firsts → ℤ) :
    flatReal c (rowsAt c fun i => (Y i : ℝ) / P) = P⁻¹ • ic (rowMap c Y) := by
  funext i
  have h := linear_sum (compiledRow c c.rows[(slot c i).1][(slot c i).2]).compile.first Y
  have e : rowMap c Y i = (compiledRow c c.rows[(slot c i).1][(slot c i).2]).compile.first Y := rfl
  simp only [flatReal, rowsAt, S12.IntegerRow.macroscopic, Pi.smul_apply, smul_eq_mul, ic]
  rw [e, h]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [div_eq_inv_mul]; ring

/-- Keys of positive reference mass. -/
theorem key_facts (hc : c.Separable) (P : ℝ) (hP : 1 < P) (k : RawChartKey c)
    (hk : completedReferenceLaw c P {k} ≠ 0) :
    k.1 ∈ supported c ∧ nuisanceMass c P k.1 k.2 ≠ 0 := by
  have := fun b => blockLaw_probability c b P
  have := P562.nuisanceKernel_markov c P
  have h : ∀ᵐ k ∂completedReferenceLaw c P, k.1 ∈ supported c ∧ nuisanceMass c P k.1 k.2 ≠ 0 := by
    rw [completedReferenceLaw]
    refine Measure.ae_compProd_of_ae_ae (Set.to_countable _).measurableSet ?_
    have h1 : ∀ᵐ a ∂(Measure.pi fun b => referenceBlockLaw c b P), a ∈ supported c :=
      blocks_supported c hc P hP
    filter_upwards [h1] with a ha
    rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
    filter_upwards [nuisance_ae c hc P hP a ha] with n hn using ⟨ha, hn⟩
  by_contra hn
  exact hk (measure_mono_null (fun x hx => by rw [mem_singleton_iff.1 hx]; exact hn) (ae_iff.1 h))

variable {c}

theorem mass_fibre {P : ℝ} {a : BlockAtoms c} {n : NuisanceStage c} (h : nuisanceMass c P a n ≠ 0) :
    n.2.1 ∈ completionFiber c a n.1 := by
  by_contra hn
  exact h (by simp [nuisanceMass, S13.fiberMass, hn])

theorem mass_retained {P : ℝ} {a : BlockAtoms c} {n : NuisanceStage c} (h : nuisanceMass c P a n ≠ 0)
    (j) (hj : c.chunkRetained j) : n.1 j = 0 := by
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have h2 := Finset.prod_ne_zero_iff.1 h1 j (Finset.mem_univ _)
  rw [ite_eq_left hj] at h2
  by_contra hn
  exact h2 (ite_eq_right hn)

theorem mass_extend {P : ℝ} {a : BlockAtoms c} {n : NuisanceStage c} (h : nuisanceMass c P a n ≠ 0) :
    n.1 = extend c fun j => n.1 j.1 := by
  funext j
  by_cases hj : c.chunkRetained j
  · rw [mass_retained h j hj, extend_retained c _ j hj]
  · exact (extend_free c (fun j => n.1 j.1) ⟨j, hj⟩).symm

theorem pair_second (P : ℝ) (k : RawChartKey c) (i : P1299.Nuis c) :
    (P1299.keyPair c P k).2 i = (k.2.1 i.1 : ℝ) / Real.sqrt P := by
  simp only [P1299.keyPair, keyNuisance, i.1.2, ↓reduceDIte]

theorem size_le {P K : ℝ} (hP : 1 < P) (hK : 0 ≤ K) {k : RawChartKey c}
    (h : nuisanceMass c P k.1 k.2 ≠ 0) (hZ : ∀ i, |(P1299.keyPair c P k).2 i| ≤ K) :
    nuisanceSize c P k.2 ≤ c.key.schema.chunks * (K / Real.sqrt P) := by
  have hP0 : 0 < P := by linarith
  have hS := Real.sqrt_pos.2 hP0
  unfold nuisanceSize
  refine (Finset.sum_le_card_nsmul _ _ (K / Real.sqrt P) fun j _ => ?_).trans (by simp)
  by_cases hj : c.chunkRetained j
  · rw [mass_retained h j hj]; simp; positivity
  · have h1 := hZ ⟨j, hj⟩
    rw [pair_second, abs_div, abs_of_pos hS, div_le_iff₀ hS] at h1
    rw [div_le_div_iff₀ hP0 hS]
    calc _ ≤ K * Real.sqrt P * Real.sqrt P := mul_le_mul_of_nonneg_right h1 hS.le
      _ = K * P := by rw [mul_assoc, Real.mul_self_sqrt hP0.le]

theorem rows_close {P K : ℝ} (hP : 1 < P) (hK : 0 ≤ K) {k : RawChartKey c}
    (h : nuisanceMass c P k.1 k.2 ≠ 0) (hZ : ∀ i, |(P1299.keyPair c P k).2 i| ≤ K) (b) (i) :
    |rowsOf c P k.1 b i - rowsAt c (headOf c (keyScales c P k)) b i| ≤
      rowConst c * (c.key.schema.chunks * (K / Real.sqrt P) + discrepancySize c P k.1 + 1 / P) := by
  refine (row_close c P (by linarith) k (mass_fibre h) b i).trans ?_
  have := rowConst_nonneg c
  have := size_le hP hK h hZ
  gcongr

end CriticalFK.P1754
