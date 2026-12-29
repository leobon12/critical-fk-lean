import CriticalFK.P65NormalizedArea
import CriticalFK.P65InvariantVersion

/-! The normalized, measurable form of the named rerooting identity. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P65
open ST2

def translate (γ : ℝ) (h : PlaneField) (x : ℂ) : PlaneField :=
  MoT.chg γ ⊤ (fun z => z + x) h

theorem translate_eq (γ : ℝ) (h : PlaneField) (x : ℂ) :
    translate γ h x = MoT.chg γ ⊤ (MoT.Sk03.simil 1 x) h := by
  unfold translate
  congr 1
  funext z
  simp [MoT.Sk03.simil]

theorem measurable_translate (γ : ℝ) :
    Measurable (fun q : PlaneField × ℂ => translate γ q.1 q.2) := by
  unfold translate
  apply MoT.S05M6.measurable_chg_family γ (F := fun x z : ℂ => z + x)
  · intro x
    convert MoT.S03J1.conf_top (a := 1) one_ne_zero x using 1
    funext z
    simp [MoT.Sk03.simil]
  · intro z _
    exact measurable_const.add measurable_id

theorem sphereField_ae_eq {γ : ℝ} (hγ : Subcritical γ)
    {F G : PlaneField → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (he : ∀ h : PlaneField, (∃ H : HMinusOne, localField (QGamma γ) H = h) →
      MoT.Anc.AreaRule γ ⊤ h → total γ h ≠ 0 → total γ h ≠ ⊤ → F h = G h) :
    F =ᵐ[MoT.sphereField γ (4 - γ ^ 2)] G := by
  apply sphereField_ae_of_sizes hγ (measurableSet_eq_fun hF hG)
  intro A hA
  obtain ⟨hg, hw, hw'⟩ := subcritical_parameters hγ
  filter_upwards [P11.sphere_round_regular γ (4 - γ ^ 2) A,
    P11.sphere_area_rule hg A, (MoT.GEN.sphereAt_spec hg hw hw' hA).2]
    with h hr ha hm
  apply he h hr ha
  · intro h0
    have hh : (total γ h).toReal = A := hm
    rw [h0, ENNReal.toReal_zero] at hh
    exact hA.ne' hh.symm
  · intro ht
    have hh : (total γ h).toReal = A := hm
    rw [ht, ENNReal.toReal_top] at hh
    exact hA.ne' hh.symm

theorem measurable_translate_integral (γ : ℝ) {F : PlaneField → ℝ≥0∞}
    (hF : Measurable F) :
    Measurable (fun h => ∫⁻ x, F (translate γ h x) ∂MoT.planeArea γ h) :=
  (hF.comp (measurable_translate γ)).lintegral_kernel_prod_right' (κ := P11.planeAreaKernel γ)

/-- Rerooting after dividing out the total area. The test only needs to be
invariant on fields with the proved regularity and area-coordinate rules. -/
theorem reroot_normalized (hR : S33.Reroot) {γ : ℝ} (hγ : Subcritical γ)
    (F : PlaneField → ℝ≥0∞) (hF : Measurable F)
    (hi : ∀ h : PlaneField, (∃ H : HMinusOne, localField (QGamma γ) H = h) →
      MoT.Anc.AreaRule γ ⊤ h → ∀ a : ℂ, a ≠ 0 →
        F (MoT.chg γ ⊤ (MoT.mulChart a) h) = F h) :
    ∫⁻ h, F h ∂MoT.sphereField γ (4 - γ ^ 2) =
      ∫⁻ h, (total γ h)⁻¹ * ∫⁻ x, F (translate γ h x) ∂MoT.planeArea γ h
        ∂MoT.sphereField γ (4 - γ ^ 2) := by
  let G : PlaneField → ℝ≥0∞ := fun h => (total γ h)⁻¹ * F h
  have hG : Measurable G := (measurable_total γ).inv.mul hF
  let J := invariantVersion γ G
  have hJ : Measurable J := measurable_invariantVersion γ hG
  have hgood (h : PlaneField) (hr : ∃ H : HMinusOne, localField (QGamma γ) H = h)
      (ha : MoT.Anc.AreaRule γ ⊤ h) : J h = G h := by
    apply invariantVersion_eq
    intro a ha0
    have hem : MoT.Sk03.simil a 0 = MoT.mulChart a := by
      funext z
      simp [MoT.Sk03.simil, MoT.mulChart]
    have ht : total γ (MoT.chg γ ⊤ (MoT.mulChart a) h) = total γ h := by
      rw [← hem]
      exact area_total_affine ha a 0 ha0
    simp only [G, ht, hi h hr ha a ha0]
  have hl : (fun h => total γ h * J h) =ᵐ[MoT.sphereField γ (4 - γ ^ 2)] F := by
    apply sphereField_ae_eq hγ ((measurable_total γ).mul hJ) hF
    intro h hr ha h0 ht
    change total γ h * J h = F h
    rw [hgood h hr ha]
    dsimp only [G]
    rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]
  have hr : (fun h => ∫⁻ x, J (translate γ h x) ∂MoT.planeArea γ h) =ᵐ[
      MoT.sphereField γ (4 - γ ^ 2)]
      fun h => (total γ h)⁻¹ * ∫⁻ x, F (translate γ h x) ∂MoT.planeArea γ h := by
    apply sphereField_ae_eq hγ (measurable_translate_integral γ hJ)
      ((measurable_total γ).inv.mul (measurable_translate_integral γ hF))
    intro h hreg ha h0 ht
    change (∫⁻ x, J (translate γ h x) ∂MoT.planeArea γ h) =
      (total γ h)⁻¹ * ∫⁻ x, F (translate γ h x) ∂MoT.planeArea γ h
    have hm : Measurable (fun x => F (translate γ h x)) :=
      (hF.comp (measurable_translate γ)).comp measurable_prodMk_left
    rw [← lintegral_const_mul _ hm]
    apply lintegral_congr
    intro x
    rw [hgood _ (by rw [translate_eq]; exact affine_regular hreg 1 x one_ne_zero)
      (by rw [translate_eq]; exact affine_rule ha 1 x one_ne_zero)]
    dsimp only [G]
    congr 2
    rw [translate_eq]
    exact area_total_affine ha 1 x one_ne_zero
  have he := hR γ (subcritical_parameters hγ).1 J hJ
    (fun h a ha => invariantVersion_dilation γ G h ha)
  exact (lintegral_congr_ae hl).symm.trans (he.trans (lintegral_congr_ae hr))

end CriticalFK.P65
