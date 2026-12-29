import CriticalFK.S33StatementsEnds
import MoT.S03A12B
import MoT.S03F1
import MoT.S03S2A
import MoT.S03F3M
import IGBlueprint.Lib.N25_2Pin

/-! The plane involution exchanging the two finite marks, and its symmetric pin. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace CriticalFK.P64
open MoT MoT.S03F1 MoT.S03A12

def rho (z : ℂ) : ℂ := 1 - z

theorem rho_rho (z : ℂ) : rho (rho z) = z := by simp [rho]

theorem norm_rho (z : ℂ) : ‖rho z‖ = ‖z - 1‖ := norm_sub_rev _ _

theorem norm_rho_sub (z : ℂ) : ‖rho z - 1‖ = ‖z‖ := by simp [rho]

theorem integral_rho (u : ℂ → ℝ) : ∫ z, u (rho z) = ∫ z, u z :=
  integral_sub_left_eq_self u volume 1

theorem conf_rho : Conf rho ⊤ ⊤ :=
  ⟨(differentiable_id.const_sub 1).differentiableOn,
    sub_right_injective.injOn, fun _ _ => trivial⟩

theorem deriv_rho (z : ℂ) : deriv rho z = -1 := by
  exact (hasDerivAt_id z).const_sub 1 |>.deriv

def turn (γ : ℝ) (h : PlaneField) : PlaneField := chg γ ⊤ rho h

theorem turn_eval (γ : ℝ) (φ : Test (⊤ : Window)) :
    ∃ ψ : Test (⊤ : Window), (∀ z, ψ z = φ (rho z)) ∧ ∀ h, turn γ h φ = h ψ := by
  obtain ⟨P, -, h2, -, h4⟩ := Lib.N4_6FieldCompose.pullAdd_rule
    conf_rho.diff conf_rho.inj conf_rho.maps (conf_rho.corr_cont γ)
  refine ⟨P φ, fun z => ?_, fun h => ?_⟩
  · have := h4 φ (rho z) (show rho z ∈ points (⊤ : Window) from trivial)
    simpa only [rho_rho, deriv_rho, norm_neg, norm_one, one_pow, mul_one] using this
  · unfold turn chg
    rw [h2]
    simp [corr, deriv_rho]

theorem measurable_turn (γ : ℝ) : Measurable (turn γ) := measurable_chg γ conf_rho

theorem turn_shift (γ : ℝ) {n : ℂ → ℝ}
    (hn : LocallyIntegrableOn n (points (⊤ : Window))) (hs : ∀ z, n (rho z) = n z)
    (g : PlaneField) (v : ℝ) :
    turn γ (shift (g + regular ⊤ n) v) = shift (turn γ g + regular ⊤ n) v := by
  refine S03S2.fext fun φ => ?_
  obtain ⟨ψ, h1, h2⟩ := turn_eval γ φ
  rw [h2, shift_eval, shift_eval, S03S2.add_app, S03S2.add_app, h2,
    S03F4.regular_eval hn, S03F4.regular_eval hn]
  congr 1
  · congr 1
    rw [← integral_rho fun z => n z * φ z]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [h1, hs])
  · congr 1
    rw [← integral_rho φ]
    exact integral_congr_ae (ae_of_all _ h1)

theorem exists_test : ∃ φ : Test (⊤ : Window),
    ∫ z, φ z = 1 ∧ ∀ z, φ (rho z) = φ z := by
  let χ : Test (⊤ : Window) := unitTest ⊤
  have hχ : ∫ z, χ z = 1 := Lib.N25_2Pin.mass_unitTest ⟨0, trivial⟩
  obtain ⟨ψ, hψ, -⟩ := turn_eval 0 χ
  have hψ1 : ∫ z, ψ z = 1 := by
    simp_rw [hψ]
    rw [integral_rho, hχ]
  refine ⟨(1 / 2 : ℝ) • (χ + ψ), ?_, fun z => ?_⟩
  · change (∫ z, (1 / 2 : ℝ) * (χ z + ψ z)) = 1
    rw [integral_const_mul, integral_add (integrable_test χ) (integrable_test ψ), hχ, hψ1]
    norm_num
  · change (1 / 2 : ℝ) * (χ (rho z) + ψ (rho z)) = (1 / 2 : ℝ) * (χ z + ψ z)
    rw [hψ, hψ, rho_rho, add_comm]

theorem kerC_rho (z w : ℂ) : kerC (rho z) (rho w) = kerC z w := by
  unfold kerC
  rw [show rho z - rho w = -(z - w) by unfold rho; ring, norm_neg]

theorem potL_rho {φ : Test (⊤ : Window)} (hφ : ∀ z, φ (rho z) = φ z) (z : ℂ) :
    potL kerC φ (rho z) = potL kerC φ z := by
  unfold potL
  rw [← integral_rho fun w => kerC w (rho z) * φ w]
  exact integral_congr_ae (ae_of_all _ fun w => by simp only [kerC_rho, hφ])

theorem law_turn (γ : ℝ) {φ : Test (⊤ : Window)} (hφ : ∀ z, φ (rho z) = φ z)
    (hG : IsGaussField ⊤ (pinT kerC φ) (gaussField ⊤ (pinT kerC φ))) :
    (gaussField ⊤ (pinT kerC φ)).map (turn γ) = gaussField ⊤ (pinT kerC φ) := by
  refine IsGauss.map_eq (P := gaussField ⊤ (pinT kerC φ))
    ⟨inferInstance, (measurable_turn γ).aemeasurable, fun χ => ?_⟩
  obtain ⟨ψ, h1, h2⟩ := turn_eval γ χ
  simp only [h2]
  refine ((isGauss_id.2 hG).char ψ).trans ?_
  congr 1
  refine (S03F3.pair_change (f := rho) (φ := ψ) (ψ := χ)
    (K := pinT kerC φ) (K' := pinT kerC φ) (fun u => ?_)
    fun z w _ _ _ _ _ => ?_).symm
  · rw [← integral_rho fun y => u y * χ y]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [h1])
  · have e : ∀ z, potT kerC φ (rho z) = potT kerC φ z := fun z => by
      simpa only [potT, potL, (ker_kerC ⊤).symm] using potL_rho hφ z
    simp only [pinT, kerC_rho, e]

end CriticalFK.P64
