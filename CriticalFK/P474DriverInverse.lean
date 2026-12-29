import CriticalFK.P474TameComponents
import QuantumZipper.Proofs.Thm18.ASepGCFwd

/-! Joint inverse Loewner maps without a normalization at time zero. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT QuantumZipper
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474

theorem driverInverse_meas {X : Type} [MeasurableSpace X]
    {B : ℝ≥0 → X → ℝ} (hm : ∀ t, Measurable (B t))
    (hc : ∀ x, Continuous fun t => B t x)
    {T : X → ℝ≥0} (hT : Measurable T)
    {Z : X → ℂ} (hZ : Measurable Z) (hz : ∀ x, Z x ∈ H) :
    Measurable fun x => fwdMapInv (fun t => B t.toNNReal x) (T x) (Z x) := by
  let C : ℝ≥0 → X → ℝ := fun t x => B t x - B 0 x
  have hC : ∀ t, Measurable (C t) := fun t => (hm t).sub (hm 0)
  have hCc : ∀ x, Continuous fun t => C t x := fun x => (hc x).sub continuous_const
  have hC0 : ∀ x, C 0 x = 0 := fun x => sub_self _
  have hF (t : ℝ≥0) : Measurable fun x =>
      fwdMapInv (fun r => C r.toNNReal x) t (Z x) :=
    InteractingSLE.Theorem14.GW2Later.measurable_fwdMapInv_of_continuous
      hC hCc hC0 t.coe_nonneg hZ hz
  have hFc (x : X) : Continuous fun t : ℝ≥0 =>
      fwdMapInv (fun r => C r.toNNReal x) t (Z x) :=
    InteractingSLE.Zhan.HeightLaw.continuous_fwdMapInv_time
      ((hCc x).comp continuous_real_toNNReal) (by simpa using hC0 x) (hz x)
  have hM := (measurable_uncurry_of_continuous_of_measurable hFc hF).comp
    (hT.prodMk measurable_id)
  have h := hM.add (Complex.measurable_ofReal.comp (hm 0))
  convert h using 1
  funext x
  simpa only [C, Function.comp_def, Pi.add_apply, Function.uncurry_apply_pair, id_eq] using
    ASep.GC.fwdMapInv_eq_add_const (W := fun r => B r.toNNReal x) (c := B 0 x)
      ((hc x).comp continuous_real_toNNReal) (by simp) (T x).coe_nonneg (hz x)

theorem driverInverse_mem {B : ℝ≥0 → ℝ} (hc : Continuous B)
    (t : ℝ≥0) {z : ℂ} (hz : z ∈ H) :
    fwdMapInv (fun r => B r.toNNReal) t z ∈ H := by
  rw [ASep.GC.fwdMapInv_eq_add_const (W := fun r => B r.toNNReal)
    (hc.comp continuous_real_toNNReal) (c := B 0) (by simp) t.coe_nonneg hz]
  have h := RS.fwdMapInv_mem_H (W := fun r => B r.toNNReal - B 0)
    ((hc.comp continuous_real_toNNReal).sub continuous_const)
    (by simp) t.coe_nonneg hz
  simpa only [H, mem_setOf_eq, Complex.add_im, Complex.ofReal_im, add_zero] using h

end CriticalFK.P474
