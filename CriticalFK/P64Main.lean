import CriticalFK.P64Symmetry
import MoT.Pf.S17_N7a

/-! Rerooting at an area sample, from the named rooted-sphere identity. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P64
open MoT

theorem conf_translate (x : ℂ) : Conf (fun z => z + x) ⊤ ⊤ :=
  ⟨(differentiable_id.add_const x).differentiableOn,
    (add_left_injective x).injOn, fun _ _ => trivial⟩

theorem measurable_translate (γ : ℝ) :
    Measurable fun q : PlaneField × ℂ => chg γ ⊤ (fun z => z + q.2) q.1 :=
  (MoT.Pf.S17_N7.measurable_translate γ).comp measurable_swap

theorem translate_mul (γ : ℝ) (h : PlaneField) (x : ℂ) {a : ℂ} (ha : a ≠ 0) :
    chg γ ⊤ (fun z => z + x / a) (chg γ ⊤ (mulChart a) h) =
      chg γ ⊤ (mulChart a) (chg γ ⊤ (fun z => z + x) h) := by
  rw [chg_comp γ (conf_mul_plane ha) (conf_translate _),
    chg_comp γ (conf_translate _) (conf_mul_plane ha)]
  congr 1
  funext z
  dsimp [mulChart]
  field_simp

theorem chartFree_translate (γ : ℝ) {F : PlaneField → ℝ≥0∞}
    (hF : ∀ (h : PlaneField) (a : ℂ), a ≠ 0 → F (chg γ ⊤ (mulChart a) h) = F h) :
    S33.ChartFree γ (fun q => F (chg γ ⊤ (fun z => z + q.2) q.1)) := by
  intro h x a ha
  change F (chg γ ⊤ (fun z => z + x / a) (chg γ ⊤ (mulChart a) h)) = _
  rw [translate_mul γ h x ha, hF _ _ ha]

theorem translate_one_eq_turn (γ : ℝ) {F : PlaneField → ℝ≥0∞}
    (hF : ∀ (h : PlaneField) (a : ℂ), a ≠ 0 → F (chg γ ⊤ (mulChart a) h) = F h)
    (h : PlaneField) : F (chg γ ⊤ (fun z => z + 1) h) = F (turn γ h) := by
  have hn : (-1 : ℂ) ≠ 0 := by norm_num
  have H := hF (chg γ ⊤ (fun z => z + 1) h) (-1) hn
  rw [chg_comp γ (conf_translate _) (conf_mul_plane hn)] at H
  have e : (fun z : ℂ => z + 1) ∘ mulChart (-1) = rho := by
    funext z
    dsimp [mulChart, rho]
    ring
  rw [e] at H
  exact H.symm

/-- The sole named input is the rooted-sphere formula. -/
theorem Reroot_of (hRooted : CriticalFK.S33.Rooted) : CriticalFK.S33.Reroot := by
  intro γ hγ F hF hInv
  obtain ⟨C, -, -, hC⟩ := hRooted γ hγ
  have m1 : Measurable fun q : PlaneField × ℂ => F q.1 := hF.comp measurable_fst
  have f1 : S33.ChartFree γ (fun q => F q.1) := fun h _ a ha => hInv h a ha
  have m2 : Measurable fun q : PlaneField × ℂ => F (chg γ ⊤ (fun z => z + q.2) q.1) :=
    hF.comp (measurable_translate γ)
  calc
    ∫⁻ h, planeArea γ h univ * F h ∂sphereField γ (4 - γ ^ 2)
      = ∫⁻ h, ∫⁻ x, F h ∂planeArea γ h ∂sphereField γ (4 - γ ^ 2) := by
          refine lintegral_congr fun h => ?_
          rw [lintegral_const, mul_comm]
    _ = C * J γ F := hC _ m1 f1
    _ = C * J γ (fun h => F (turn γ h)) := by rw [J_turn γ hF]
    _ = C * J γ (fun h => F (chg γ ⊤ (fun z => z + 1) h)) := by
          simp only [translate_one_eq_turn γ hInv]
    _ = ∫⁻ h, ∫⁻ x, F (chg γ ⊤ (fun z => z + x) h)
        ∂planeArea γ h ∂sphereField γ (4 - γ ^ 2) :=
          (hC _ m2 (chartFree_translate γ hInv)).symm

#print axioms Reroot_of
end CriticalFK.P64
