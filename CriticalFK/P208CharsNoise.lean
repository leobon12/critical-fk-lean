import CriticalFK.P208NoiseReader
import CriticalFK.P208OutsideCount
import CriticalFK.P201Splice
import IGBlueprint.Lib.N22_1AmbientGaussian

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  InteractingSLE.GFF
namespace CriticalFK.P208
open Lib.N22_1

/-- The full characteristic prescription identifies the ambient field
law as a translated killed Gaussian law, including tests across the trace. -/
theorem chars_eq_ambient_shift {U W : Window} (hU : ZBAdmissible U) (hWU : W ≤ U)
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U)) (hκ : P201.Chars κ m W) :
    ∃ ν : Measure (Fld U), IsProbabilityMeasure ν ∧ IsZBGFFExtOn W U id ν ∧
      κ = ν.map (fun T => T + regular U m) := by
  obtain ⟨ν, hν, hZ, hchar⟩ := exists_ambient_zb_law hU hWU
  letI := hν
  refine ⟨ν, hν, hZ, fld_measure_eq_of_char fun φ => ?_⟩
  rw [ambient_shift_char hchar, Lib.N25_2.regular_apply hm]
  exact hκ φ

/-- Harmonic means do not affect the universal energy readout. -/
theorem regular_cmTest_zero {U B : Window} (hBU : B ≤ U)
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U))
    (hH : InnerProductSpace.HarmonicOnNhd m (points B)) (f : zsSub B) :
    regular U m (testIncl B U (cmTestOn f)) = 0 := by
  rw [Lib.N25_2.regular_apply hm, coe_testIncl hBU]
  exact HarmLoc.integral_mul_cmTest_of_harmonic B.isOpen hH (zsTest f.2) f.2.2.2

/-- The same Borel noise and remaining-field readout under an arbitrary
law with the full conditional characters. -/
theorem chars_energyReader_product {U W B C : Window}
    (hU : ZBAdmissible U) (hWU : W ≤ U) (hBW : B ≤ W)
    (hBne : (points B).Nonempty) (hCU : C ≤ U)
    (hBC : Disjoint (points C) (points B))
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U))
    (hH : InnerProductSpace.HarmonicOnNhd m (points B))
    (hκ : P201.Chars κ m W) (φ : Test U) :
    let E := energyReader (U := U) B (ambientVector B φ)
    let R := fun T : Fld U => (T φ - E T, restrictField C T)
    κ.map (fun T => (E T, R T)) =
      (gaussianReal 0 (greenCov (points B) φ φ).toNNReal).prod (κ.map R) := by
  let E := energyReader (U := U) B (ambientVector B φ)
  let R := fun T : Fld U => (T φ - E T, restrictField C T)
  have hE : Measurable E := measurable_energyReader _ _
  have hR : Measurable R := ((measurable_distOn_apply φ).sub hE).prodMk
    (Lib.N25_2.measurable_restrictField hCU)
  obtain ⟨ν, hν, hZ, he⟩ := chars_eq_ambient_shift hU hWU hm hκ
  letI := hν
  obtain ⟨hL, hI⟩ := energyReader_collar hU hWU hBW hBne hCU hBC hZ
    (regular U m) (regular_cmTest_zero (hBW.trans hWU) hm hH) φ
  have hp := hI.map_prod_eq_prod_map_map
    (hE.comp (Lib.N25_2.measurable_add_fld _)).aemeasurable
    (hR.comp (Lib.N25_2.measurable_add_fld _)).aemeasurable
  change ν.map (E ∘ fun T => T + regular U m) = _ at hL
  rw [hL] at hp
  change κ.map (fun T => (E T, R T)) =
    (gaussianReal 0 (greenCov (points B) φ φ).toNNReal).prod (κ.map R)
  rw [he, Measure.map_map (hE.prodMk hR) (Lib.N25_2.measurable_add_fld _),
    Measure.map_map hR (Lib.N25_2.measurable_add_fld _)]
  exact hp

/-- Counting a mark from a disjoint collar preserves the universal
noise jointly with both the remaining tested field and the collar mark.
The count is left unnormalized. -/
theorem chars_energyReader_count_product {U W B C : Window}
    (hU : ZBAdmissible U) (hWU : W ≤ U) (hBW : B ≤ W)
    (hBne : (points B).Nonempty) (hCU : C ≤ U)
    (hBC : Disjoint (points C) (points B))
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U))
    (hH : InnerProductSpace.HarmonicOnNhd m (points B))
    (hκ : P201.Chars κ m W) (φ : Test U)
    {Z : Type*} [MeasurableSpace Z] (K : Kernel (Fld C) Z) [IsSFiniteKernel K] :
    let E := energyReader (U := U) B (ambientVector B φ)
    let R := fun T : Fld U => (T φ - E T, restrictField C T)
    (κ.compProd (K.comap (restrictField C) (Lib.N25_2.measurable_restrictField hCU))).map
      (fun x => (E x.1, (R x.1, x.2))) =
      (gaussianReal 0 (greenCov (points B) φ φ).toNNReal).prod
        ((κ.map R).compProd (K.comap Prod.snd measurable_snd)) := by
  let E := energyReader (U := U) B (ambientVector B φ)
  let R := fun T : Fld U => (T φ - E T, restrictField C T)
  have hE : Measurable E := measurable_energyReader _ _
  have hR : Measurable R := ((measurable_distOn_apply φ).sub hE).prodMk
    (Lib.N25_2.measurable_restrictField hCU)
  exact map_compProd_local_product κ _ _ hE hR
    (chars_energyReader_product hU hWU hBW hBne hCU hBC hm hH hκ φ)
    _ (K.comap Prod.snd measurable_snd) (ae_of_all _ fun _ => rfl)

end CriticalFK.P208
