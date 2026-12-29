import CriticalFK.P48FamilyBounds
import CriticalFK.P48RegularConvergence
import CriticalFK.P48RegularDense
import Mathlib.Topology.MetricSpace.UniformConvergence

noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical OnePoint
namespace CriticalFK.P48
open ST2 S01 P10

local instance : NormedAddCommGroup HMinusOne := inferInstance
local instance : NormedSpace ℝ HMinusOne := inferInstance

def scalarPullbackCLM (f : Sphere ≃ₜ Sphere) : HMinusOne →L[ℝ] HMinusOne :=
  (ContinuousLinearMap.compL ℝ HOne HOne ℝ).flip (testTransport f)

theorem scalarPullbackCLM_apply (f : Sphere ≃ₜ Sphere) (H : HMinusOne) :
    scalarPullbackCLM f H = scalarPullback f H := rfl

theorem scalarPullbackCLM_norm (f : Sphere ≃ₜ Sphere) :
    ‖scalarPullbackCLM f‖ ≤ ‖testTransport f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (scalarPullbackCLM f) (norm_nonneg (testTransport f))
  intro H
  exact (ContinuousLinearMap.opNorm_comp_le H (testTransport f)).trans_eq (mul_comm _ _)

def sequenceHomeo (f : ℕ → Sphere ≃ₜ Sphere) (g : Sphere ≃ₜ Sphere)
    (a : OnePoint ℕ) : Sphere ≃ₜ Sphere := a.elim g f

theorem sequenceHomeo_map (f : ℕ → Sphere ≃ₜ Sphere) (g : Sphere ≃ₜ Sphere) :
    (fun a => (sequenceHomeo f g a : Sphere → Sphere)) = sequenceMap (fun n => f n) g := by
  funext a
  induction a using OnePoint.rec <;> rfl

theorem sequenceHomeo_inverse (f : ℕ → Sphere ≃ₜ Sphere) (g : Sphere ≃ₜ Sphere) :
    (fun a => ((sequenceHomeo f g a).symm : Sphere → Sphere)) =
      sequenceMap (fun n => (f n).symm) g.symm := by
  funext a
  induction a using OnePoint.rec <;> rfl

theorem testTransport_sequence_bound (f : ℕ → Sphere ≃ₜ Sphere) (g : Sphere ≃ₜ Sphere)
    (hf : ∀ n, SmoothPositiveDiffeomorphism (f n)) (hg : SmoothPositiveDiffeomorphism g)
    (hfg : SmoothDiffeomorphismConvergence f g) :
    ∃ C ≥ 0, ∀ n, ‖testTransport (f n)‖ ≤ C := by
  have hs : ∀ a, SmoothPositiveDiffeomorphism (sequenceHomeo f g a) := by
    intro a
    induction a using OnePoint.rec with
    | infty => exact hg
    | coe n => exact hf n
  have hfor : SmoothMapFamily (fun a => sequenceHomeo f g a) := by
    rw [sequenceHomeo_map]
    exact sequenceMap_family (fun n => (hf n).1) hg.1 hfg.1
  have hinv : SmoothMapFamily (fun a => (sequenceHomeo f g a).symm) := by
    rw [sequenceHomeo_inverse]
    exact sequenceMap_family (fun n => (hf n).2.1) hg.2.1 hfg.2
  obtain ⟨C, hC0, hC⟩ := testTransport_family_bound _ hs hfor hinv
  exact ⟨C, hC0, fun n => hC (n : OnePoint ℕ)⟩

theorem scalarPullback_tendsto_fixed (f : ℕ → Sphere ≃ₜ Sphere) (g : Sphere ≃ₜ Sphere)
    (hf : ∀ n, SmoothPositiveDiffeomorphism (f n)) (hg : SmoothPositiveDiffeomorphism g)
    (hfg : SmoothDiffeomorphismConvergence f g) (K : HMinusOne) :
    Tendsto (fun n => scalarPullback (f n) K) atTop (𝓝 (scalarPullback g K)) := by
  obtain ⟨C, hC0, hC⟩ := testTransport_sequence_bound f g hf hg hfg
  have hl (n : ℕ) : LipschitzWith ⟨C, hC0⟩ (scalarPullbackCLM (f n)) :=
    (scalarPullbackCLM (f n)).lipschitzWith.weaken
      (show ‖scalarPullbackCLM (f n)‖₊ ≤ ⟨C, hC0⟩ from (scalarPullbackCLM_norm _).trans (hC n))
  have he := (LipschitzWith.uniformEquicontinuous (fun n => scalarPullbackCLM (f n)) ⟨C, hC0⟩ hl).equicontinuous
  apply closure_minimal (s := sphereRegular '' {r | SmoothSphereFunction r}) _
    (he.isClosed_setOfPred_tendsto (scalarPullbackCLM g).continuous) (smoothRegular_dense K)
  rintro _ ⟨r, hr, rfl⟩
  change Tendsto (fun n => scalarPullback (f n) (sphereRegular r)) atTop
    (𝓝 (scalarPullback g (sphereRegular r)))
  simp_rw [scalarPullback_regular _ (hf _) hr.1, scalarPullback_regular _ hg hr.1]
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hr.1.continuousOn
  apply sphereRegular_tendsto (fun n => hr.1.comp (f n).continuous) (hr.1.comp g.continuous)
    (fun x => hr.1.tendsto (g x) |>.comp (smoothMapConvergence_pointwise
      (fun n => (hf n).1) hg.1 hfg.1 x)) A
    ((norm_nonneg (r pole)).trans (hA pole (mem_univ _)))
    (fun n x => hA (f n x) (mem_univ _)) (fun x => hA (g x) (mem_univ _))

theorem scalarPullback_tendsto (f : ℕ → Sphere ≃ₜ Sphere) (g : Sphere ≃ₜ Sphere)
    (hf : ∀ n, SmoothPositiveDiffeomorphism (f n)) (hg : SmoothPositiveDiffeomorphism g)
    (hfg : SmoothDiffeomorphismConvergence f g) (H : ℕ → HMinusOne) (K : HMinusOne)
    (hHK : Tendsto H atTop (𝓝 K)) :
    Tendsto (fun n => scalarPullback (f n) (H n)) atTop (𝓝 (scalarPullback g K)) := by
  obtain ⟨C, hC0, hC⟩ := testTransport_sequence_bound f g hf hg hfg
  have hz : Tendsto (fun n => scalarPullbackCLM (f n) (H n - K)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n =>
      ((scalarPullbackCLM (f n)).le_opNorm (H n - K)).trans
        (mul_le_mul_of_nonneg_right ((scalarPullbackCLM_norm _).trans (hC n)) (norm_nonneg _)))
    simpa using (tendsto_const_nhds (x := C)).mul
      ((hHK.sub (tendsto_const_nhds (x := K))).norm)
  have ha := hz.add (scalarPullback_tendsto_fixed f g hf hg hfg K)
  simpa only [map_sub, scalarPullbackCLM_apply, sub_add_cancel, zero_add] using ha

end CriticalFK.P48
