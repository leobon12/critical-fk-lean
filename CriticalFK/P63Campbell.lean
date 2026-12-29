import CriticalFK.P63FreeField

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P63
open MoT MoT.Anc

theorem reg_congr_ae {f g : ℂ → ℝ} (he : f =ᵐ[volume] g) :
    regular ⊤ f = regular ⊤ g := by
  unfold regular
  congr 1
  funext k
  refine propext (forall_congr' fun φ => ?_)
  rw [integral_congr_ae (he.mono fun z hz => congrArg (· * φ z) hz)]

theorem area_add_mean {γ : ℝ} {G : PlaneField} (H : MoT.S03A2.AreaWeyl γ G)
    {m : ℂ → ℝ} (hm : ContinuousOn m (points deletedPlane)) (hmi : LocallyIntegrable m) :
    planeArea γ (G + regular ⊤ m) =
      ((qArea γ G).restrict (points deletedPlane)).withDensity
        (fun z => ENNReal.ofReal (Real.exp (γ * m z))) := by
  obtain ⟨HG, he⟩ := MoT.S03A2.area_local (V := deletedPlane) le_top H.self
  unfold planeArea
  rw [MoT.S03S2.rest_add le_top, MoT.S03S2.rest_reg le_top (hmi.locallyIntegrableOn _),
    (MoT.S03A2.area_weyl HG hm).2, he]

theorem camp_plane {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {m : ℂ → ℝ}
    (hm : ContinuousOn m (points deletedPlane)) (hmi : LocallyIntegrable m)
    (hmm : Measurable m) {F : PlaneField × ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ G, J γ F (G + regular ⊤ m) ∂fr =
      ∫⁻ x in band, ENNReal.ofReal (Real.exp (γ * m x + γ ^ 2 * gp x x / 2)) *
        ∫⁻ G, F (G + regular ⊤ (fun z => m z + γ * bulkKer gp z x), x) ∂fr := by
  let K : PlaneField × ℂ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (γ * m p.2)) * mark F (p.1 + regular ⊤ m, p.2)
  have hK : Measurable K := by
    exact ((measurable_const.mul (hmm.comp measurable_snd)).exp.ennreal_ofReal).mul
      ((measurable_mark hF).comp
        (((Lib.N25_2.measurable_add_fld _).comp measurable_fst).prodMk measurable_snd))
  have H := (MoT.S03A12.campbell hγ).1 ⊤ gp (fun _ => 0) fr cont_gp
    (fun z _ w _ => by unfold gp; ring) continuousOn_const gauss_fr (loc_fr hγ) K hK
  simp only [Pi.zero_apply, regular_zero, add_zero, mul_zero, zero_add, show points (⊤ : Window) = univ from rfl,
    Measure.restrict_univ] at H
  have hleft : (∫⁻ G, J γ F (G + regular ⊤ m) ∂fr) =
      ∫⁻ G, ∫⁻ x, K (G, x) ∂qArea γ G ∂fr := by
    refine lintegral_congr_ae ?_
    filter_upwards [MoT.S03A2.area_class hγ ⊤ fr (loc_fr hγ)] with G hG
    unfold J
    rw [area_add_mean hG hm hmi,
      lintegral_withDensity_eq_lintegral_mul (f := fun z => ENNReal.ofReal (Real.exp (γ * m z)))
        (g := fun x => mark F (G + regular ⊤ m, x)) _
        ((measurable_const.mul hmm).exp.ennreal_ofReal)
        ((measurable_mark hF).comp measurable_prodMk_left),
      ← lintegral_indicator (s := points deletedPlane) (MoT.S03A6B.points_del ▸ (measurableSet_singleton 0).compl)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ points deletedPlane
    · rw [indicator_of_mem hx]; rfl
    · rw [indicator_of_notMem hx]
      have hxB : x ∉ band := fun hb => hx ((MoT.S03F3.mem_deleted x).2 (band_ne_zero hb))
      simp only [K, mark, indicator_of_notMem hxB, mul_zero]
  rw [hleft, H, ← lintegral_indicator measurableSet_band]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ band
  · rw [indicator_of_mem hx]
    have hins : LocallyIntegrableOn (fun z => γ * bulkKer gp z x) (points (⊤ : Window)) :=
      (MoT.S03A12.loc_bulk cont_gp (z := x) (mem_univ x)).smul γ
    have ereg : regular ⊤ (fun z => m z + γ * bulkKer gp z x) =
        regular ⊤ (fun z => γ * bulkKer gp z x) + regular ⊤ m := by
      rw [MoT.S03S2.reg_add (hmi.locallyIntegrableOn _) hins, add_comm]
    simp only [K, mark, indicator_of_mem hx, ereg, add_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  · rw [indicator_of_notMem hx]
    simp only [K, mark, indicator_of_notMem hx, mul_zero, lintegral_zero]

end CriticalFK.P63
