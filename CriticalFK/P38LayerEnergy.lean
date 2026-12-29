import CriticalFK.P201Moment
import CriticalFK.P201Cut
import CriticalFK.P202Fibre
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! The exact second-moment budget of a two-valued layer. It follows
from the conditional Gaussian prescription, without assumptions about
the signs of different components. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal

namespace CriticalFK.P38
open S10

theorem prescribed_second_moment {U W : Window}
    (hU : Bornology.IsBounded (points U)) (hW : W ≤ U)
    {Q : Measure (Fld U)} [IsProbabilityMeasure Q] {m : ℂ → ℝ}
    (h : ∀ φ : Test U, ∫ T, cis (T φ) ∂Q =
      charGaussian (∫ z, m z * φ z) (P201.gv (points W) φ)) (φ : Test U) :
    MemLp (fun T : Fld U => T φ) 2 Q ∧
      ∫ T, (T φ) ^ 2 ∂Q = P201.gv (points W) φ + (∫ z, m z * φ z) ^ 2 := by
  refine P201.second_moment (P201.meas_ev φ) (P201.gv_nonneg hU hW φ) fun t => ?_
  have h1 := h (t • φ)
  rw [P201.gv_smul] at h1
  have he : ∫ z, m z * (t • φ : Test U) z = t * ∫ z, m z * φ z := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by
      show m z * (t * φ z) = _
      ring)
  rw [he] at h1
  rw [← h1]
  exact integral_congr_ae (ae_of_all _ fun T => by simp)

theorem gff_second_moment {U : Window} (hU : Bornology.IsBounded (points U))
    (c : ℝ) (φ : Test U) :
    MemLp (fun T : Fld U => T φ) 2 (gffLaw U fun _ => c) ∧
      ∫ T, (T φ) ^ 2 ∂gffLaw U (fun _ => c) =
        P201.gv (points U) φ + (c * ∫ z, φ z) ^ 2 := by
  have hG := Lib.N25_2.gff_gffLaw (P201.adm hU) (m := fun _ => c)
    (locallyIntegrableOn_const _)
  have : IsProbabilityMeasure (gffLaw U fun _ => c) := hG.1
  simpa only [integral_const_mul] using prescribed_second_moment hU le_rfl
    (fun ψ => Lib.N26_1Fin.gff_char (P201.adm hU) hG ψ) φ

theorem fibre_second_moment {U : Window} (hU : Bornology.IsBounded (points U))
    {c a b : ℝ} {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P) :
    ∀ᵐ x ∂P, ∀ φ : Test U,
      MemLp (fun T : Fld U => T φ) 2 (P202.fibre U P x.2) ∧
      ∫ T, (T φ) ^ 2 ∂P202.fibre U P x.2 =
        P201.gv (points U \ x.2.trace) φ + (∫ z, layerMean U x.2 z * φ z) ^ 2 := by
  filter_upwards [P202.fibre_char (P201.adm hU) hP] with x hx φ
  have he : ∀ ψ : Test U, ∫ T, cis (T ψ) ∂P202.fibre U P x.2 =
      charGaussian (∫ z, layerMean U x.2 z * ψ z)
        (P201.gv (points (P202.offL U x.2)) ψ) := by
    simpa only [P201.gv, P202.points_offL] using hx
  simpa only [P201.gv, P202.points_offL] using
    prescribed_second_moment hU (P202.offL_le U x.2) he φ

/-- The unrevealed variance and the square of the revealed mean exhaust
the original second moment. The extended integral avoids any unproved
integrability assumption on the random domains. -/
theorem layer_energy_identity {U : Window} (hU : Bornology.IsBounded (points U))
    {c a b : ℝ} {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P) (φ : Test U) :
    ∫⁻ x, ENNReal.ofReal (P201.gv (points U \ x.2.trace) φ +
      (∫ z, layerMean U x.2 z * φ z) ^ 2) ∂P =
        ENNReal.ofReal (P201.gv (points U) φ + (c * ∫ z, φ z) ^ 2) := by
  let f : Fld U → ℝ≥0∞ := fun T => ENNReal.ofReal ((T φ) ^ 2)
  have hf : Measurable f := ((P201.meas_ev φ).pow_const 2).ennreal_ofReal
  have hm : Measurable fun A : Layer => ∫⁻ T, f T ∂P202.fibre U P A :=
    (hf.comp measurable_snd).lintegral_kernel_prod_right'
  calc
    _ = ∫⁻ x, ∫⁻ T, f T ∂P202.fibre U P x.2 ∂P := by
      apply lintegral_congr_ae
      filter_upwards [fibre_second_moment hU hP] with x hx
      rw [← (hx φ).2, ofReal_integral_eq_lintegral_ofReal (hx φ).1.integrable_sq
        (ae_of_all _ fun T => sq_nonneg (T φ))]
    _ = ∫⁻ A, ∫⁻ T, f T ∂P202.fibre U P A ∂P.map Prod.snd :=
      (lintegral_map hm measurable_snd).symm
    _ = ∫⁻ q : Layer × Fld U, f q.2 ∂(P.map Prod.snd) ⊗ₘ P202.fibre U P :=
      (Measure.lintegral_compProd (hf.comp measurable_snd)).symm
    _ = ∫⁻ x, f x.1 ∂P := by
      rw [P202.fibre_joint]
      exact lintegral_map (hf.comp measurable_snd) measurable_swap
    _ = ∫⁻ T, f T ∂gffLaw U (fun _ => c) := by
      rw [← hP.2.1, lintegral_map hf measurable_fst]
    _ = _ := by
      have h := gff_second_moment hU c φ
      rw [← h.2, ofReal_integral_eq_lintegral_ofReal h.1.integrable_sq
        (ae_of_all _ fun T => sq_nonneg (T φ))]

#print axioms layer_energy_identity

end CriticalFK.P38
