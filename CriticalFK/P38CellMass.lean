import CriticalFK.P38MassEnergy
import CriticalFK.P38ConditionalCells
import CriticalFK.P201Stage

/-! The mass of each component against a nonnegative test. The layer
mean is its signed mass sum; the deterministic signed-mass inequality
therefore applies to the actual two-valued layer. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P38
open S10

def testMass {U : Window} (φ : Test U) (W : Window) : ℝ :=
  ∫ z in points W, φ z

theorem testMass_nonneg {U : Window} {φ : Test U} (hφ : ∀ z, 0 ≤ φ z) (W : Window) :
    0 ≤ testMass φ W := integral_nonneg hφ

theorem measurable_testMass {U : Window} (φ : Test U) : Measurable (testMass φ) := by
  have hm : MeasurableSet {q : Window × ℂ | q.2 ∈ points q.1} :=
    P201.meas_mem3 measurable_fst measurable_snd
  have hf : Measurable fun q : Window × ℂ =>
      {p : Window × ℂ | p.2 ∈ points p.1}.indicator (fun p => φ p.2) q :=
    (φ.continuous.measurable.comp measurable_snd).indicator hm
  have hi := (hf.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℂ))).measurable
  convert hi using 1
  funext W
  exact (integral_indicator W.isOpen.measurableSet).symm

theorem iUnion_cell (U : Window) (A : Layer) :
    (⋃ i, points (cell U A i)) = points U \ A.trace := by
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    have hz : z ∈ points (P202.offL U A) := P202.cell_le U A i hi
    rwa [P202.points_offL] at hz
  · intro hz
    obtain ⟨i, hi⟩ := P202.exists_cell hz
    exact mem_iUnion.2 ⟨i, hi⟩

theorem hasSum_cellMass {U : Window} (φ : Test U) (A : Layer) :
    HasSum (fun i => testMass φ (cell U A i))
      (∫ z in points U \ A.trace, φ z) := by
  rw [← iUnion_cell U A]
  exact hasSum_integral_iUnion (fun i => (cell U A i).isOpen.measurableSet)
    (fun _ _ h => cells_disjoint U A h) (P201.test_int φ).integrableOn

theorem tsum_cellMass {U : Window} (φ : Test U) {A : Layer}
    (hA : volume (A.trace ∩ points U) = 0) :
    (∑' i, testMass φ (cell U A i)) = ∫ z, φ z := by
  rw [(hasSum_cellMass φ A).tsum_eq]
  have he : points U \ A.trace =ᵐ[volume] points U := by
    have hn := measure_eq_zero_iff_ae_notMem.1 hA
    filter_upwards [hn] with z hz
    apply propext
    simp only [Set.mem_sdiff, mem_inter_iff, not_and] at *
    tauto
  rw [setIntegral_congr_set he]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => φ.zero_on_compl hz

theorem hasSum_labelMass {U : Window} {A : Layer} {c a b : ℝ}
    (hA : ∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b)
    (φ : Test U) :
    HasSum (fun i => A.label i * testMass φ (cell U A i))
      (∫ z, layerMean U A z * φ z) := by
  have hi : Integrable fun z => layerMean U A z * φ z :=
    P201.mul_int (P202.measurable_layerMean_z U A)
      (fun z => P202.abs_layerMean_le hA z) φ
  have hs : HasSum (fun i => ∫ z in points (cell U A i), layerMean U A z * φ z)
      (∫ z in ⋃ i, points (cell U A i), layerMean U A z * φ z) :=
    hasSum_integral_iUnion (fun i => (cell U A i).isOpen.measurableSet)
      (fun _ _ h => cells_disjoint U A h) hi.integrableOn
  have he : (∫ z in ⋃ i, points (cell U A i), layerMean U A z * φ z) =
      ∫ z, layerMean U A z * φ z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [P202.layerMean_of_notMem (by simpa only [mem_iUnion, not_exists] using hz), zero_mul]
  rw [he] at hs
  convert hs using 1
  funext i
  rw [testMass, ← integral_const_mul]
  exact setIntegral_congr_fun (cell U A i).isOpen.measurableSet fun z hz => by
    rw [P202.layerMean_of_mem hz]

/-- The squared component masses are controlled by the actual harmonic
mean and the original test mass, regardless of the dependence of signs. -/
theorem layer_mass_bound {U : Window} {A : Layer} {a : ℝ} (ha : 0 < a)
    (hA : ∀ n, CellIndex U A n → A.label n = -a ∨ A.label n = a)
    (hnull : volume (A.trace ∩ points U) = 0)
    {φ : Test U} (hφ : ∀ z, 0 ≤ φ z) :
    2 * a ^ 2 * (∑' i, testMass φ (cell U A i) ^ 2) ≤
      (∫ z, layerMean U A z * φ z) ^ 2 + a ^ 2 * (∫ z, φ z) ^ 2 := by
  have hx (i : ℕ) : |A.label i * testMass φ (cell U A i)| =
      a * testMass φ (cell U A i) := by
    by_cases hi : CellIndex U A i
    · rw [abs_mul, abs_of_nonneg (testMass_nonneg hφ _)]
      rcases hA i hi with he | he <;> rw [he] <;> simp [ha.le]
    · rw [P202.cell_of_not hi]
      simp [testMass, points]
  have hb := signed_partition_mass_bound ha (fun i => testMass_nonneg hφ (cell U A i))
    (hasSum_cellMass φ A).summable hx
  have hl : ∀ n, CellIndex U A n → A.label n = 0 - a ∨ A.label n = 0 + a := by
    simpa only [zero_sub, zero_add] using hA
  rw [(hasSum_labelMass hl φ).tsum_eq, tsum_cellMass φ hnull] at hb
  exact hb

#print axioms layer_mass_bound

end CriticalFK.P38
