import CriticalFK.P38NodeDrift
import CriticalFK.P38TreeEnergy

/-! The squared test masses of the actual nested cells have a finite
expected sum over all generations. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P38
open S10

theorem windowEnergy_bot {B : Window} (hB : Bornology.IsBounded (points B))
    (a : ℝ) (φ : Test B) : windowEnergy a φ ⊥ = 0 := by
  simp only [windowEnergy, bot_inf_eq, green_bot hB φ]
  simp [testMass, points]

theorem node_cost_eq_children {B U : Window} (hB : Bornology.IsBounded (points B))
    (hUB : U ≤ B) (a c : ℝ) {φ : Test B} (hφ : ∀ z, 0 ≤ φ z)
    (k : Fld U) (s : List ℕ) :
    nodeFunction (layerEnergyFunction a φ) s U c k =
      ∑' i, (nodeFunction (windowEnergyFunction a φ) (i :: s) U c k +
        nodeFunction (windowMassFunction a φ) (i :: s) U c k) := by
  by_cases hs : ActiveNode U c k s
  · have hV := (node_domain_subset_root U c k s).trans hUB
    calc
      _ = ENNReal.ofReal (ambientLayerCost a φ (nodeState U c k s).1
          (nodeLayer U c k s)) := by
        simp only [nodeFunction, ite_eq_left hs, layerEnergyFunction, nodeLayer]
      _ = ∑' i, (ENNReal.ofReal (windowEnergy a φ
            (cell (nodeState U c k s).1 (nodeLayer U c k s) i)) +
          ENNReal.ofReal (a ^ 2 * testMass φ
            (cell (nodeState U c k s).1 (nodeLayer U c k s) i) ^ 2)) :=
        ambientLayerCost_eq_child_energy hB hV a hφ (nodeLayer U c k s)
      _ = _ := by
        apply tsum_congr
        intro i
        by_cases hi : CellIndex (nodeState U c k s).1 (nodeLayer U c k s) i
        · have ha : ActiveNode U c k (i :: s) := ⟨hs, hi⟩
          simp only [nodeFunction, ite_eq_left ha, windowEnergyFunction, windowMassFunction]
          rfl
        · have ha : ¬ ActiveNode U c k (i :: s) := fun h => hi h.2
          rw [P202.cell_of_not hi, windowEnergy_bot hB]
          simp [nodeFunction, ha, testMass, points]
  · have ha (i : ℕ) : ¬ ActiveNode U c k (i :: s) := fun h => hs h.1
    simp only [nodeFunction, ite_eq_right hs, ite_eq_right (ha _), zero_add, tsum_zero]

def expectedNodeEnergy {B : Window} (φ : Test B)
    (U : Window) (c : ℝ) (s : List ℕ) : ℝ≥0∞ :=
  ∫⁻ k, nodeFunction (windowEnergyFunction (2 * heightGap) φ) s U c k
    ∂gffLaw U (fun _ => c)

def expectedNodeMass {B : Window} (φ : Test B)
    (U : Window) (c : ℝ) (s : List ℕ) : ℝ≥0∞ :=
  ∫⁻ k, nodeFunction (windowMassFunction (2 * heightGap) φ) s U c k
    ∂gffLaw U (fun _ => c)

theorem expected_node_drift (hF : TwoValuedFamilySpec twoValuedFamily)
    {B U : Window} (hB : Bornology.IsBounded (points B)) (hU : P25.BoundedDisk U)
    (hUB : U ≤ B) (c : ℝ) {φ : Test B} (hφ : ∀ z, 0 ≤ φ z) (s : List ℕ) :
    (∑' i, (expectedNodeEnergy φ U c (i :: s) + expectedNodeMass φ U c (i :: s))) ≤
      expectedNodeEnergy φ U c s := by
  have he (i : ℕ) := measurable_localFunction_at
    (measurable_nodeFunction hF (measurableLocal_windowEnergyFunction hB (2 * heightGap) φ)
      (i :: s)) U c
  have hm (i : ℕ) := measurable_localFunction_at
    (measurable_nodeFunction hF (measurableLocal_windowMassFunction (2 * heightGap) φ)
      (i :: s)) U c
  calc
    _ = ∫⁻ k, ∑' i, (nodeFunction (windowEnergyFunction (2 * heightGap) φ) (i :: s) U c k +
          nodeFunction (windowMassFunction (2 * heightGap) φ) (i :: s) U c k)
        ∂gffLaw U (fun _ => c) := by
      have ht : (∫⁻ k, ∑' i, (nodeFunction (windowEnergyFunction (2 * heightGap) φ)
          (i :: s) U c k + nodeFunction (windowMassFunction (2 * heightGap) φ)
          (i :: s) U c k) ∂gffLaw U (fun _ => c)) =
          ∑' i, ∫⁻ k, (nodeFunction (windowEnergyFunction (2 * heightGap) φ)
          (i :: s) U c k + nodeFunction (windowMassFunction (2 * heightGap) φ)
          (i :: s) U c k) ∂gffLaw U (fun _ => c) :=
        lintegral_tsum (fun i => ((he i).add (hm i)).aemeasurable)
      rw [ht]
      apply tsum_congr
      intro i
      exact (lintegral_add_left (he i) _).symm
    _ = ∫⁻ k, nodeFunction (layerEnergyFunction (2 * heightGap) φ) s U c k
        ∂gffLaw U (fun _ => c) :=
      lintegral_congr fun k => (node_cost_eq_children hB hUB _ c hφ k s).symm
    _ ≤ _ := node_layer_drift hF hB hU hUB c hφ s

theorem expected_root_energy {B U : Window} (hU : P25.BoundedDisk U)
    (φ : Test B) (c : ℝ) :
    expectedNodeEnergy φ U c [] = ENNReal.ofReal (windowEnergy (2 * heightGap) φ U) := by
  have : IsProbabilityMeasure (gffLaw U (fun _ => c)) :=
    P202.isProbability_gff (P201.adm hU.2) c
  simp [expectedNodeEnergy, nodeFunction, ActiveNode, nodeState, windowEnergyFunction]

theorem expected_generation_mass_summable (hF : TwoValuedFamilySpec twoValuedFamily)
    {B U : Window} (hB : Bornology.IsBounded (points B)) (hU : P25.BoundedDisk U)
    (hUB : U ≤ B) (c : ℝ) {φ : Test B} (hφ : ∀ z, 0 ≤ φ z) :
    (∑' n, levelSum (expectedNodeMass φ U c) (n + 1)) ≤
      ENNReal.ofReal (windowEnergy (2 * heightGap) φ U) := by
  rw [← expected_root_energy hU φ c]
  exact tsum_level_mass_le_root_energy (expected_node_drift hF hB hU hUB c hφ)

theorem tendsto_expected_generation_mass (hF : TwoValuedFamilySpec twoValuedFamily)
    {B U : Window} (hB : Bornology.IsBounded (points B)) (hU : P25.BoundedDisk U)
    (hUB : U ≤ B) (c : ℝ) {φ : Test B} (hφ : ∀ z, 0 ≤ φ z) :
    Tendsto (fun n => levelSum (expectedNodeMass φ U c) (n + 1)) atTop (𝓝 0) := by
  apply tendsto_level_mass_zero (expected_node_drift hF hB hU hUB c hφ)
  rw [expected_root_energy hU φ c]
  exact ENNReal.ofReal_ne_top

#print axioms expected_generation_mass_summable
#print axioms tendsto_expected_generation_mass

end CriticalFK.P38
