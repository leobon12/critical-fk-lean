import CriticalFK.S45StatementsCurve
import IGBlueprint.Lib.N10_7FinLow

/-! The total annulus cutoff energy, with no boundary extension of the map. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric IGBlueprint
open scoped ENNReal

namespace CriticalFK.P301
open IGBlueprint.Lib.N9_3Fin IGBlueprint.Lib.N10_7Fin

theorem conformal_cutoff_energy {G : ℂ → ℂ}
    (hd : DifferentiableOn ℂ G Sopen) (hi : InjOn G Sopen)
    {u : ℂ → ℝ} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hs : HasCompactSupport u) {E : ℝ}
    (hE : ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤ E) :
    ContDiffOn ℝ 1 (u ∘ G) Sopen ∧
    (∫⁻ z in Sopen, ENNReal.ofReal (‖fderiv ℝ (u ∘ G) z‖ ^ 2)) ≤
      ENNReal.ofReal E ∧ CutoffEnergy SWin (u ∘ G) E := by
  have hconf : QuantumZipper.K3.IsConformalOnto G Sopen (G '' Sopen) :=
    ⟨isOpen_Sopen, hd, hi, rfl, fun z hz =>
      QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_Sopen hd hi hz⟩
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast le_top)
  have hint : Integrable fun z => ‖fderiv ℝ u z‖ ^ 2 :=
    ((hu1.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
      (Lib.PlaneCover.hasCompactSupport_of_le (hs.fderiv (𝕜 := ℝ))
        fun z hz => by simp [hz])
  refine ⟨(hu.comp_contDiffOn hconf.contDiffOn).of_le (by exact_mod_cast le_top),
    ?_, cut_energy hd hi hu hs (fun _ _ => rfl) hE⟩
  calc
    _ = ∫⁻ z in G '' Sopen, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) :=
      QuantumZipper.K3.lintegral_norm_fderiv_sq_comp hconf hu
    _ ≤ ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ z, ‖fderiv ℝ u z‖ ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ => sq_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hE

/-- One cutoff accounts for the energy of all strands at once. -/
theorem annulus_potential {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F H)
    (hi : InjOn F H) (z : ℂ) {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    ∃ f : ℂ → ℝ, ContDiffOn ℝ 1 f Sopen ∧
      (∀ w, 0 ≤ f w ∧ f w ≤ 1) ∧
      (∀ w, dist (F (Complex.exp w)) z ≤ Real.exp (-L) * R → f w = 1) ∧
      (∀ w, R ≤ dist (F (Complex.exp w)) z → f w = 0) ∧
      (∫⁻ w in Sopen, ENNReal.ofReal (‖fderiv ℝ f w‖ ^ 2)) ≤
        ENNReal.ofReal (eA / L) ∧ CutoffEnergy SWin f (eA / L) := by
  obtain ⟨u, hu, hus, hu01, hu1, hu0, hue⟩ := exists_cutL hL hR
  let G : ℂ → ℂ := fun w => F (Complex.exp w) - z
  have hmap : MapsTo Complex.exp Sopen H := fun w hw => logPoint_half hw
  have hGd : DifferentiableOn ℂ G Sopen :=
    (hd.comp Complex.differentiable_exp.differentiableOn hmap).sub_const z
  have hGi : InjOn G Sopen := by
    intro a ha b hb hab
    apply exp_inj ha hb
    apply hi (hmap ha) (hmap hb)
    simpa only [G, sub_add_cancel] using congrArg (fun t : ℂ => t + z) hab
  obtain ⟨hsmooth, henergy, hweak⟩ := conformal_cutoff_energy hGd hGi hu hus hue
  refine ⟨u ∘ G, hsmooth, fun w => hu01 (G w), ?_, ?_, henergy, hweak⟩
  · intro w hw
    exact hu1 (G w) (by simpa only [G, dist_eq_norm] using hw)
  · intro w hw
    exact hu0 (G w) (by simpa only [G, dist_eq_norm] using hw)

/-- The cutoff for the two endpoint levels in `crossesUnforced`. -/
theorem strand_potential {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F H)
    (hi : InjOn F H) (z : ℂ) {s R : ℝ} (hs : 0 < s) (hsR : 4 * s < R) :
    ∃ f : ℂ → ℝ, ContDiffOn ℝ 1 f Sopen ∧
      (∀ w, 0 ≤ f w ∧ f w ≤ 1) ∧
      (∀ w, dist (F (Complex.exp w)) z ≤ 2 * s → f w = 1) ∧
      (∀ w, R / 2 ≤ dist (F (Complex.exp w)) z → f w = 0) ∧
      (∫⁻ w in Sopen, ENNReal.ofReal (‖fderiv ℝ f w‖ ^ 2)) ≤
        ENNReal.ofReal (eA / Real.log (R / (4 * s))) ∧
      CutoffEnergy SWin f (eA / Real.log (R / (4 * s))) := by
  have hR : 0 < R := lt_trans (by positivity) hsR
  have hratio : 1 < R / (4 * s) := (one_lt_div (by positivity)).2 hsR
  have hscale : Real.exp (-Real.log (R / (4 * s))) * (R / 2) = 2 * s := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
    <;> ring
  obtain ⟨f, hf, hf01, hf1, hf0, he, hw⟩ :=
    annulus_potential hd hi z (Real.log_pos hratio) (show 0 < R / 2 by positivity)
  rw [hscale] at hf1
  exact ⟨f, hf, hf01, hf1, hf0, he, hw⟩

end CriticalFK.P301
