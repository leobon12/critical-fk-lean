import CriticalFK.P129Mass
import CriticalFK.P130Field
import CriticalFK.P98Radial
import MoT.S08LA

/-! P129. The boundary masses of the lateral field of the strip after a function of the height has been added. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P129
open CriticalFK.S04

theorem snd_law : stripNoiseLaw.map (Prod.snd : StripNoise → HField) = gaussField hWin latH := by
  unfold stripNoiseLaw fieldSample
  rw [Measure.map_snd_prod, measure_univ, one_smul]

/-- The two boundary measures are images of the initial measure on the punctured line. -/
theorem length_eq (γ : ℝ) (h : StripField) :
    stripLengthInitial γ h = (boundaryInitial γ {0}ᶜ (chg γ hWin Complex.log h)).map stripBoundary := by
  unfold stripLengthInitial boundaryInitial
  by_cases hγ : γ = 2
  · subst hγ
    rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
  · rw [ite_eq_right hγ, ite_eq_right hγ, boundaryBelow, S33P1.edgeLen_zero,
      Measure.map_smul _ P90.measurable_stripBoundary.aemeasurable]
    rfl

/-- The half plane field of a radial field. -/
theorem chg_lat (γ : ℝ) {X : ℝ → ℝ} (hX : Continuous X) (ω : StripNoise) :
    chg γ hWin Complex.log (P130.lat ω + regular quantumStrip fun z => X z.re) =
      ω.2 + regular hWin fun z => X (Real.log ‖z‖) - Q γ * Real.log ‖z‖ := by
  have h := S06P9.ofStrip_toStrip γ (radField γ X ω.2)
  unfold Anc6.toStrip at h
  rw [S06O2.chg_radField hX γ ω.2] at h
  exact h

theorem logn_cont : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin ∪ onLine {0}ᶜ) :=
  ContinuousOn.log continuous_norm.continuousOn fun z hz h0 => S03A6B.half_ne0 (norm_eq_zero.1 h0 ▸ hz)

theorem regular_zero {U : Window} : regular U (fun _ => (0 : ℝ)) = 0 :=
  S03S2.fext fun φ => by
    rw [S03S2.reg_apply (continuousOn_const.locallyIntegrableOn U.isOpen.measurableSet)]; simp

theorem lat_law (γ : ℝ) : LocGFFEdge hWin {0}ᶜ
    (stripNoiseLaw.map fun ω : StripNoise => chg γ hWin Complex.log (P130.lat ω)) := by
  have e : (fun ω : StripNoise => chg γ hWin Complex.log (P130.lat ω)) =
      fun ω => ω.2 + regular hWin fun z => 0 - Q γ * Real.log ‖z‖ := by
    funext ω
    have := chg_lat γ (X := fun _ => 0) continuous_const ω
    rwa [regular_zero, add_zero] at this
  rw [e]
  refine S03S2.locGFFEdge_add (J := {0}ᶜ) (u := fun _ z => 0 - Q γ * Real.log ‖z‖) isOpen_compl_singleton
    measurable_snd.aemeasurable (fun _ => measurable_const)
    (ae_of_all _ fun _ => continuousOn_const.sub (continuousOn_const.mul logn_cont)) ?_
  rw [snd_law]; exact S03S2.edge_latH

/-- **Lower bound for the masses of the strip.** -/
theorem strip_ge {γ : ℝ} (hγ : γ ∈ Ioc 0 2) : ∀ᵐ ω ∂stripNoiseLaw, ∀ X : ℝ → ℝ, Continuous X →
    ∀ (c : ℝ) (S : Set ℂ), MeasurableSet S → (∀ z ∈ S, c ≤ X z.re) →
      ENNReal.ofReal (Real.exp (γ / 2 * c)) * stripLengthInitial γ (P130.lat ω) S ≤
        stripLengthInitial γ (P130.lat ω + regular quantumStrip fun z => X z.re) S := by
  have hm : Measurable fun ω : StripNoise => chg γ hWin Complex.log (P130.lat ω) :=
    (measurable_chg γ S06P9.conf_log).comp P130.measurable_lat
  filter_upwards [ae_of_ae_map hm.aemeasurable (initial_ge hγ S08L.flat_zero (lat_law γ))] with ω H X hX c S hS hc
  rw [length_eq, length_eq, Measure.map_apply P90.measurable_stripBoundary hS,
    Measure.map_apply P90.measurable_stripBoundary hS]
  have hF : ContinuousOn (fun z : ℂ => X (Real.log ‖z‖)) (points hWin ∪ onLine {0}ᶜ) := hX.comp_continuousOn logn_cont
  have e : chg γ hWin Complex.log (P130.lat ω + regular quantumStrip fun z => X z.re) =
      chg γ hWin Complex.log (P130.lat ω) + regular hWin fun z => X (Real.log ‖z‖) := by
    have h0 := chg_lat γ (X := fun _ => 0) continuous_const ω
    rw [regular_zero, add_zero] at h0
    rw [chg_lat γ hX, h0, add_assoc]
    congr 1
    have c1 : ContinuousOn (fun z : ℂ => X (Real.log ‖z‖)) (points hWin) := hF.mono subset_union_left
    have c2 : ContinuousOn (fun z : ℂ => 0 - Q γ * Real.log ‖z‖) (points hWin) :=
      continuousOn_const.sub (continuousOn_const.mul (logn_cont.mono subset_union_left))
    rw [← S03S2.reg_add (c2.locallyIntegrableOn hWin.isOpen.measurableSet)
      (c1.locallyIntegrableOn hWin.isOpen.measurableSet)]
    congr 1
    funext z; ring
  rw [e]
  refine H _ hF c _ (P90.measurable_stripBoundary hS) fun x hx _ => ?_
  have h1 := hc _ hx
  have h2 : (stripBoundary x).re = Real.log ‖(x : ℂ)‖ := by
    unfold stripBoundary
    split_ifs <;> simp
  rwa [h2] at h1

end CriticalFK.P129
