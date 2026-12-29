import CriticalFK.P38AmbientDrift
import CriticalFK.P38ExpectedNode

/-! The energy decrease for the actual recursive two-valued-set tree.
All expectations are under its original Gaussian free field law. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P38
open S10

def layerEnergyFunction {B : Window} (a : ℝ) (φ : Test B)
    (V : Window) (c : ℝ) (k : Fld V) : ℝ≥0∞ :=
  ENNReal.ofReal (ambientLayerCost a φ V (rootLayer V c k))

def windowEnergyFunction {B : Window} (a : ℝ) (φ : Test B)
    (V : Window) (_c : ℝ) (_k : Fld V) : ℝ≥0∞ := ENNReal.ofReal (windowEnergy a φ V)

def windowMassFunction {B : Window} (a : ℝ) (φ : Test B)
    (V : Window) (_c : ℝ) (_k : Fld V) : ℝ≥0∞ :=
  ENNReal.ofReal (a ^ 2 * testMass φ V ^ 2)

theorem measurableLocal_layerEnergyFunction (hF : TwoValuedFamilySpec twoValuedFamily)
    {B : Window} (hB : Bornology.IsBounded (points B)) (a : ℝ) (φ : Test B) :
    MeasurableLocalFunction (layerEnergyFunction a φ) := by
  intro W
  have hm := ((measurable_ambientLayerCost hB a φ).comp
    (measurable_fst.prodMk (P202.measurable_firstLayer hF W))).ennreal_ofReal
  have hle : MeasurableSet {p : Window × ℝ × Fld W | p.1 ≤ W} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window W)
  have he : Measurable fun p : Window × ℝ × Fld W =>
      if p.1 ≤ W then ENNReal.ofReal (ambientLayerCost a φ p.1 (P202.firstLayer W p))
      else 0 := hm.ite hle measurable_const
  convert he using 1
  funext p
  by_cases hp : p.1 ≤ W
  · simp only [ite_eq_left hp, layerEnergyFunction, Function.comp_apply,
      P202.firstLayer_of_le hp]
  · simp only [ite_eq_right hp]

theorem measurableLocal_windowEnergyFunction {B : Window}
    (hB : Bornology.IsBounded (points B)) (a : ℝ) (φ : Test B) :
    MeasurableLocalFunction (windowEnergyFunction a φ) := by
  intro W
  exact ((measurable_windowEnergy hB a φ).comp measurable_fst).ennreal_ofReal.ite
    (measurable_fst (Lib.N25_1.measurableSet_le_window W)) measurable_const

theorem measurableLocal_windowMassFunction {B : Window} (a : ℝ) (φ : Test B) :
    MeasurableLocalFunction (windowMassFunction a φ) := by
  intro W
  exact ((((measurable_testMass φ).comp measurable_fst).pow_const 2).const_mul _).ennreal_ofReal.ite
    (measurable_fst (Lib.N25_1.measurableSet_le_window W)) measurable_const

theorem root_layer_drift (hF : TwoValuedFamilySpec twoValuedFamily)
    {B V : Window} (hB : Bornology.IsBounded (points B)) (hV : P25.BoundedDisk V)
    (hVB : V ≤ B) (c : ℝ) {φ : Test B} (hφ : ∀ z, 0 ≤ φ z) :
    (∫⁻ k, layerEnergyFunction (2 * heightGap) φ V c k ∂gffLaw V (fun _ => c)) ≤
      ∫⁻ k, windowEnergyFunction (2 * heightGap) φ V c k ∂gffLaw V (fun _ => c) := by
  have : IsProbabilityMeasure (gffLaw V (fun _ => c)) :=
    P202.isProbability_gff (P201.adm hV.2) c
  have hb := ambient_layer_drift hB hVB
    (by unfold heightGap; positivity : 0 < 2 * heightGap) (rootLayer_map hF hV c).2 hφ
  have hm : Measurable fun x : Fld V × Layer =>
      ENNReal.ofReal (ambientLayerCost (2 * heightGap) φ V x.2) :=
    ((measurable_ambientLayerCost hB _ φ).comp
      (measurable_const.prodMk measurable_snd)).ennreal_ofReal
  have he := lintegral_map hm (measurable_id.prodMk (measurable_rootLayer hF V c))
    (μ := gffLaw V (fun _ => c))
  dsimp only [id_eq] at he
  rw [he] at hb
  simpa only [windowEnergyFunction, layerEnergyFunction, lintegral_const,
    measure_univ, mul_one] using hb

theorem node_layer_drift (hF : TwoValuedFamilySpec twoValuedFamily)
    {B U : Window} (hB : Bornology.IsBounded (points B)) (hU : P25.BoundedDisk U)
    (hUB : U ≤ B) (c : ℝ) {φ : Test B} (hφ : ∀ z, 0 ≤ φ z) (s : List ℕ) :
    (∫⁻ k, nodeFunction (layerEnergyFunction (2 * heightGap) φ) s U c k
      ∂gffLaw U (fun _ => c)) ≤
    ∫⁻ k, nodeFunction (windowEnergyFunction (2 * heightGap) φ) s U c k
      ∂gffLaw U (fun _ => c) :=
  nodeFunction_expectation_le hF (measurableLocal_layerEnergyFunction hF hB _ φ)
    (measurableLocal_windowEnergyFunction hB _ φ)
    (fun V hV hVB c => root_layer_drift hF hB hV hVB c hφ) s U hU hUB c

#print axioms node_layer_drift

end CriticalFK.P38
