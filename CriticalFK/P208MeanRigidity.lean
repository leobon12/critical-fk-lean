import CriticalFK.P208Mean
import CriticalFK.P202Fibre
import CriticalFK.P202CarpetMeas
import CriticalFK.P209Bumps

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
namespace CriticalFK.P208
open S10

/-- A uniform bound on the harmonic labels makes every tested mean integrable
over the layer law. No conditional Gaussian assertion is used here. -/
theorem integrable_layer_mean {V : Window} {P : Measure Layer} [IsFiniteMeasure P]
    {B : ℝ} (hB : ∀ᵐ A ∂P, ∀ z, |layerMean V A z| ≤ B) (φ : Test V) :
    Integrable (fun A => ∫ z, layerMean V A z * φ z) P := by
  have hi : Integrable fun z => φ z :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  refine Integrable.of_bound (P202.measurable_mean φ).aestronglyMeasurable
    (B * ∫ z, |φ z|) ?_
  filter_upwards [hB] with A hA
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.abs.const_mul B) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hA z) (abs_nonneg _)

/-- A nonnegative test cannot see a mean on the wrong side of all cell labels.
The null-carpet assumption removes the zero default value on the carpet. -/
theorem layer_test_bounds {V : Window} {A : Layer} {c B : ℝ}
    (hn : volume (A.trace ∩ points V) = 0)
    (hB : ∀ z, |layerMean V A z| ≤ B) (φ : Test V) (hφ : ∀ z, 0 ≤ φ z) :
    ((∀ n, CellIndex V A n → c ≤ A.label n) →
      c * (∫ z, φ z) ≤ ∫ z, layerMean V A z * φ z) ∧
    ((∀ n, CellIndex V A n → A.label n ≤ c) →
      (∫ z, layerMean V A z * φ z) ≤ c * ∫ z, φ z) := by
  have hi : Integrable fun z => φ z :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hm : Integrable fun z => layerMean V A z * φ z :=
    hi.bdd_mul (c := B) (P202.measurable_layerMean_z V A).aestronglyMeasurable
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hB z)
  have hp : ∀ᵐ z, (∀ n, CellIndex V A n → c ≤ A.label n) →
      c * φ z ≤ layerMean V A z * φ z := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hn] with z hz h
    by_cases hzV : z ∈ points V
    · obtain ⟨n, hn⟩ := P202.exists_cell (A := A) ⟨hzV, fun ht => hz ⟨ht, hzV⟩⟩
      rw [P202.layerMean_of_mem hn]
      exact mul_le_mul_of_nonneg_right (h n (P202.index_of_mem hn)) (hφ z)
    · have he : φ z = 0 := image_eq_zero_of_notMem_tsupport fun ht => hzV (φ.tsupport_subset ht)
      simp only [he, mul_zero, le_refl]
  have hq : ∀ᵐ z, (∀ n, CellIndex V A n → A.label n ≤ c) →
      layerMean V A z * φ z ≤ c * φ z := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hn] with z hz h
    by_cases hzV : z ∈ points V
    · obtain ⟨n, hn⟩ := P202.exists_cell (A := A) ⟨hzV, fun ht => hz ⟨ht, hzV⟩⟩
      rw [P202.layerMean_of_mem hn]
      exact mul_le_mul_of_nonneg_right (h n (P202.index_of_mem hn)) (hφ z)
    · have he : φ z = 0 := image_eq_zero_of_notMem_tsupport fun ht => hzV (φ.tsupport_subset ht)
      simp only [he, mul_zero, le_refl]
  constructor
  · intro h
    rw [← integral_const_mul]
    exact integral_mono_ae (hi.const_mul c) hm (hp.mono fun _ hz => hz h)
  · intro h
    rw [← integral_const_mul]
    exact integral_mono_ae hm (hi.const_mul c) (hq.mono fun _ hz => hz h)

/-- Under the original, unconditioned law, a one-sided label bound and the
correct mean force each fixed nonnegative tested mean to equal the base mean. -/
theorem layer_test_mean_eq {V : Window} {P : Measure Layer} [IsProbabilityMeasure P]
    {c B : ℝ} (hn : ∀ᵐ A ∂P, volume (A.trace ∩ points V) = 0)
    (hB : ∀ᵐ A ∂P, ∀ z, |layerMean V A z| ≤ B)
    (hs : (∀ᵐ A ∂P, ∀ n, CellIndex V A n → c ≤ A.label n) ∨
      (∀ᵐ A ∂P, ∀ n, CellIndex V A n → A.label n ≤ c))
    (φ : Test V) (hφ : ∀ z, 0 ≤ φ z)
    (hm : (∫ A, (∫ z, layerMean V A z * φ z) ∂P) = c * ∫ z, φ z) :
    ∀ᵐ A ∂P, (∫ z, layerMean V A z * φ z) = c * ∫ z, φ z := by
  rcases hs with hs | hs
  · refine no_strict_increase_of_mean (integrable_layer_mean hB φ) hm ?_
    filter_upwards [hn, hB, hs] with A hn hB hs
    exact (layer_test_bounds hn hB φ hφ).1 hs
  · refine no_strict_decrease_of_mean (integrable_layer_mean hB φ) hm ?_
    filter_upwards [hn, hB, hs] with A hn hB hs
    exact (layer_test_bounds hn hB φ hφ).2 hs

/-- Countably many fixed positive bumps suffice to test every random open cell. -/
def cellProbe (i : ℕ × ℕ) : PlaneTest :=
  P209.bt (rationalPoint i.1) ((1 / ((i.2 : ℝ) + 1)) / 2)

theorem cellProbe_support (i : ℕ × ℕ) :
    tsupport (cellProbe i : ℂ → ℝ) ⊆ P202.qBall i := by
  rw [cellProbe, P209.tsupport_bt (by positivity)]
  apply closedBall_subset_ball
  have hpos : (0 : ℝ) < 1 / ((i.2 : ℝ) + 1) := by positivity
  linarith

theorem cellProbe_mass (i : ℕ × ℕ) : 0 < ∫ z, cellProbe i z :=
  lt_of_lt_of_le (by positivity) (P209.mass_bt (w := rationalPoint i.1) (by positivity))

/-- Mean rigidity for a random layer. Empty domains and inactive cell indices
are harmless; the conclusion concerns precisely the nonempty cells. -/
theorem layer_mean_rigidity {V : Window} {P : Measure Layer} [IsProbabilityMeasure P]
    {c B : ℝ} (hn : ∀ᵐ A ∂P, volume (A.trace ∩ points V) = 0)
    (hB : ∀ᵐ A ∂P, ∀ z, |layerMean V A z| ≤ B)
    (hs : (∀ᵐ A ∂P, ∀ n, CellIndex V A n → c ≤ A.label n) ∨
      (∀ᵐ A ∂P, ∀ n, CellIndex V A n → A.label n ≤ c))
    (hm : ∀ φ : Test V, (∫ A, (∫ z, layerMean V A z * φ z) ∂P) = c * ∫ z, φ z) :
    ∀ᵐ A ∂P, ∀ n, CellIndex V A n → A.label n = c := by
  let I := {i : ℕ × ℕ // tsupport (cellProbe i : ℂ → ℝ) ⊆ points V}
  let φ : I → Test V := fun i =>
    ⟨cellProbe i.1, (cellProbe i.1).contDiff, (cellProbe i.1).hasCompactSupport, i.2⟩
  have ht : ∀ᵐ A ∂P, ∀ i : I, (∫ z, layerMean V A z * φ i z) = c * ∫ z, φ i z :=
    ae_all_iff.2 fun i => layer_test_mean_eq hn hB hs (φ i)
      (P209.bt_nonneg _ _) (hm (φ i))
  filter_upwards [ht] with A hA n hn
  have hne : (points (cell V A n)).Nonempty := by
    rw [P202.points_cell hn]
    exact ⟨rationalPoint n, mem_connectedComponentIn hn.1⟩
  obtain ⟨z, hz⟩ := hne
  obtain ⟨i, -, hi⟩ := P202.exists_qBall (cell V A n).isOpen hz
  have his : tsupport (cellProbe i : ℂ → ℝ) ⊆ points (cell V A n) :=
    (cellProbe_support i).trans hi
  let j : I := ⟨i, his.trans (P202.cell_le' V A n)⟩
  have he : (∫ z, layerMean V A z * φ j z) = A.label n * ∫ z, φ j z := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      by_cases hz : z ∈ tsupport (cellProbe i : ℂ → ℝ)
      · change layerMean V A z * φ j z = A.label n * φ j z
        rw [P202.layerMean_of_mem (his hz)]
      · have he : φ j z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp only [he, mul_zero]
  exact mul_right_cancel₀ (cellProbe_mass i).ne' (he.symm.trans (hA j))

end CriticalFK.P208
