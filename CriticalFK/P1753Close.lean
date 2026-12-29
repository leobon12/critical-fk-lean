import CriticalFK.P1753Atom
import CriticalFK.P1402Main
import CriticalFK.P883

/-! P1753: for the keys which the reference produces and whose discrepancies are typical, the scaled
numbers of a block are its macroscopic readings up to an error of order P^(-1/4). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1753
open I01

/-- A property of almost every key holds at each key of positive mass. -/
theorem at_atom {A : Type*} [MeasurableSpace A] {μ : Measure A} {p : A → Prop} (h : ∀ᵐ a ∂μ, p a)
    {a : A} (ha : μ {a} ≠ 0) : p a := by
  by_contra hn
  exact ha (measure_mono_null (fun x hx => by rw [mem_singleton_iff.1 hx]; exact hn) (ae_iff.1 h))

theorem key_nuisance (c : FiniteChartCode) (hc : c.Separable) {P : ℝ} (hP : 1 < P) :
    ∀ᵐ k ∂completedReferenceLaw c P, nuisanceMass c P k.1 k.2 ≠ 0 := by
  have := P1402.block_probability c
  have := P562.nuisanceKernel_markov c P
  rw [completedReferenceLaw]
  refine Measure.ae_compProd_of_ae_ae (Set.to_countable _).measurableSet ?_
  have h1 : ∀ᵐ a ∂(Measure.pi fun b => referenceBlockLaw c b P), a ∈ P1298.supported c :=
    P1298.blocks_supported c hc P hP
  filter_upwards [h1] with a ha
  rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
  exact P1298.nuisance_ae c hc P hP a ha

variable {c : FiniteChartCode} {P : ℝ} {k : RawChartKey c}

theorem free_small (hn : nuisanceMass c P k.1 k.2 ≠ 0) (hk : KeyTypical c P k)
    (j : Fin c.key.schema.chunks) : |(k.2.1 j : ℝ)| ≤ P ^ (3/4 : ℝ) := by
  have h0 := (abs_nonneg _).trans (hk.1 j)
  by_cases hj : c.chunkRetained j
  · have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
    have h2 := Finset.prod_ne_zero_iff.1 h1 j (Finset.mem_univ j)
    rw [ite_eq_left hj] at h2
    have h3 : k.2.1 j = 0 := by
      by_contra hne
      exact h2 (ite_eq_right hne)
    rw [h3]; simpa using h0
  · have h1 : keyDiscrepancy c k j = k.2.1 j := by
      unfold keyDiscrepancy
      rw [Finset.sum_eq_zero, add_zero]
      exact fun b _ => P1298.localDiscrepancy_off c b (k.1 b) j fun h =>
        hj ⟨b, (P1117.mem_chunks b j).2 h⟩
    rw [← h1]; exact hk.1 j

theorem retained_small (hc : c.Separable) (hn : nuisanceMass c P k.1 k.2 ≠ 0) (hk : KeyTypical c P k)
    (b : Fin c.blocks) (i : Fin (compiledLayout c b).chunks.length) :
    |(rawDiscrepancy (k.1 b).1.1 i : ℝ)| ≤ P ^ (3/4 : ℝ) := by
  set j := (compiledLayout c b).chunks[i] with hj
  have hm : j ∈ (compiledLayout c b).chunks := List.getElem_mem i.isLt
  have hnd : (compiledLayout c b).chunks.Nodup := (List.nodup_finRange _).filter _
  have h0 : k.2.1 j = 0 := by
    have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
    have h2 := Finset.prod_ne_zero_iff.1 h1 j (Finset.mem_univ j)
    rw [ite_eq_left (show c.chunkRetained j from ⟨b, hm⟩)] at h2
    by_contra hne
    exact h2 (ite_eq_right hne)
  have h1 : keyDiscrepancy c k j = rawDiscrepancy (k.1 b).1.1 i := by
    unfold keyDiscrepancy
    rw [h0, zero_add, Finset.sum_eq_single b]
    · unfold localDiscrepancy
      rw [Finset.sum_eq_single i]
      · exact ite_eq_left hj.symm
      · intro i' _ hne
        exact ite_eq_right fun h => hne (List.nodup_iff_injective_getElem.mp hnd (h.trans hj))
      · simp
    · intro b' _ hne
      exact P1298.localDiscrepancy_off c b' (k.1 b') j fun h =>
        hne (P1117.chunk_owner hc h ((P1117.mem_chunks b j).1 hm))
    · simp
  rw [← h1]; exact hk.1 j

/-- Number of all discrepancies, with one unit for the constants. -/
def errorConst (c : FiniteChartCode) : ℝ := P1298.rowConst c *
  (c.key.schema.chunks + (∑ b : Fin c.blocks, ((compiledLayout c b).chunks.length : ℝ)) + 1)

theorem coord_close (hc : c.Separable) (hP : 1 < P) (hk : P1402.KeyFine c P k) (b : Fin c.blocks) :
    ‖P883.coord c b (blockParameter (k.1 b) P) - P883.coord c b (scaleParameter c b (keyScales c P k))‖ ≤
      errorConst c * P ^ (-(1/4) : ℝ) := by
  have hP0 : 0 < P := by linarith
  have hn := at_atom (key_nuisance c hc hP) hk.1
  obtain ⟨h1, h2⟩ := at_atom (P1298.key_ae c hc (P1298.blocks_supported c hc) P hP) hk.1
  set q := P ^ (-(1/4) : ℝ) with hq
  have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos hP0 _).le
  have e1 : P ^ (3/4 : ℝ) / P = q := by
    rw [hq, div_eq_mul_inv, ← Real.rpow_neg_one P, ← Real.rpow_add hP0]; norm_num
  have e2 : 1 / P ≤ q := by
    rw [one_div, ← Real.rpow_neg_one P]
    exact Real.rpow_le_rpow_of_exponent_le hP.le (by norm_num)
  have b1 : P1298.nuisanceSize c P k.2 ≤ c.key.schema.chunks * q := by
    unfold P1298.nuisanceSize
    calc _ ≤ ∑ _j : Fin c.key.schema.chunks, q := Finset.sum_le_sum fun j _ => by
          rw [← e1]; exact div_le_div_of_nonneg_right (free_small hn hk.2 j) hP0.le
      _ = _ := by simp
  have b2 : P1298.discrepancySize c P k.1 ≤
      (∑ b : Fin c.blocks, ((compiledLayout c b).chunks.length : ℝ)) * q := by
    unfold P1298.discrepancySize
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    calc _ ≤ ∑ _i : Fin (compiledLayout c b).chunks.length, q := Finset.sum_le_sum fun i _ => by
          rw [abs_of_pos hP0, ← e1]
          exact div_le_div_of_nonneg_right (retained_small hc hn hk.2 b i) hP0.le
      _ = _ := by simp
  have hr := P1298.rowConst_nonneg c
  have key : P1298.rowConst c * (P1298.nuisanceSize c P k.2 + P1298.discrepancySize c P k.1 + 1 / P) ≤
      errorConst c * q := by
    rw [errorConst, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hr
  have hE : 0 ≤ errorConst c * q := by unfold errorConst; positivity
  have hi := fun i => (P1298.parameter_close c hc P hP0 k h1 h2 b i).trans key
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le ?_ (max_le ?_ ?_) <;>
  · rw [pi_norm_le_iff_of_nonneg hE]
    intro i
    rw [Real.norm_eq_abs]
    exact hi _

end CriticalFK.P1753
