import CriticalFK.P64Pin

/-! The three-insertion measure on the plane is unchanged by exchanging 0 and 1. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P64
open MoT MoT.S03F1 MoT.S03A12 MoT.S03A5

theorem loc_mean (γ : ℝ) : LocallyIntegrableOn (S33.tagMean γ) (points (⊤ : Window)) := by
  have h0 : LocallyIntegrableOn (fun z : ℂ => -γ * Real.log ‖z‖) (points (⊤ : Window)) :=
    (QuantumZipper.K3.locallyIntegrable_log_norm.smul (-γ)).locallyIntegrableOn _
  have h1 : LocallyIntegrableOn (fun z : ℂ => γ * kerC z 1) (points (⊤ : Window)) :=
    ((loc_kerC 1).smul γ).locallyIntegrableOn _
  have hp : LocallyIntegrableOn (fun z : ℂ => (2 * γ - 4 / γ) * Real.posLog ‖z‖)
      (points (⊤ : Window)) :=
    (continuous_const.mul cont_pos).continuousOn.locallyIntegrableOn
      (⊤ : Window).isOpen.measurableSet
  refine ((h0.add h1).add hp).congr (ae_of_all _ fun z => ?_)
  simp only [S33.tagMean, Pi.add_apply, kerC]
  ring

def J (γ : ℝ) (F : PlaneField → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ u : ℝ, ex ((2 * γ - 4 / γ) * u) *
    ∫⁻ G, F (S33.tagField γ G u) ∂S01.wholePlaneLaw

/-- The symmetry holds for every real parameter; the range restriction enters only `Rooted`. -/
theorem J_turn (γ : ℝ) {F : PlaneField → ℝ≥0∞} (hF : Measurable F) :
    J γ (fun h => F (turn γ h)) = J γ F := by
  obtain ⟨φ, h1, h2⟩ := exists_test
  obtain ⟨C, hC⟩ := repin (2 * γ - 4 / γ) (loc_mean γ) h1
  set n : ℂ → ℝ := fun z =>
    potL kerS ((-(2 * γ - 4 / γ)) • φ : Test (⊤ : Window)) z + S33.tagMean γ z with hn
  have en : ∀ z, n z = -(2 * γ - 4 / γ) * potL kerC φ z -
      γ * Real.log ‖z‖ - γ * Real.log ‖z - 1‖ +
      -(2 * γ - 4 / γ) * (∫ w, Real.posLog ‖w‖ * φ w) := fun z => by
    simp only [hn, potS_eq h1, S33.tagMean]
    ring
  have hl : LocallyIntegrableOn n (points (⊤ : Window)) :=
    ((cont_potS h1 _).locallyIntegrableOn (⊤ : Window).isOpen.measurableSet).add (loc_mean γ)
  have hs : ∀ z, n (rho z) = n z := fun z => by
    rw [en, en, potL_rho h2, norm_rho, norm_rho_sub]
    ring
  refine (hC _ (hF.comp (measurable_turn γ))).trans (Eq.trans ?_ (hC _ hF).symm)
  congr 1
  refine lintegral_congr fun v => ?_
  congr 1
  have mν : Measurable fun g : PlaneField => F (shift (g + regular ⊤ n) v) :=
    hF.comp (meas_sh (meas_add_reg measurable_id _) measurable_const)
  have ht := law_turn γ h2 (isGaussField_of_exists (gauss_pin h1))
  calc
    ∫⁻ g, F (turn γ (shift (g + regular ⊤ n) v)) ∂gaussField ⊤ (pinT kerC φ)
      = ∫⁻ g, F (shift (turn γ g + regular ⊤ n) v) ∂gaussField ⊤ (pinT kerC φ) := by
          simp only [turn_shift γ hl hs]
    _ = ∫⁻ g, F (shift (g + regular ⊤ n) v)
        ∂(gaussField ⊤ (pinT kerC φ)).map (turn γ) :=
          (lintegral_map mν (measurable_turn γ)).symm
    _ = _ := by rw [ht]

#print axioms J_turn
end CriticalFK.P64
