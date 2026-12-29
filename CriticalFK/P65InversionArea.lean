import CriticalFK.P65Inversion
import CriticalFK.P65TwoReroots

/-! Transporting area marks through inversion. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P65
open ST2

theorem originalArea_inverse {γ : ℝ} {h k : PlaneField}
    (hr : ∃ H : HMinusOne, localField (QGamma γ) H = h)
    (hh : MoT.Anc.AreaRule γ ⊤ h) (hk : MoT.Anc.AreaRule γ ⊤ k)
    (hn : NegSobolev (1 / 8) k)
    (hI : MoT.chg γ deletedPlane (fun z => 1 / z) (restrictField deletedPlane h) =
      restrictField deletedPlane k) :
    originalArea γ (inverseField γ h) = (originalArea γ h).map inversion.symm := by
  obtain ⟨H, rfl⟩ := hr
  simp only [inverseField, scalarize_localField]
  exact P11.pole_area_transport (recoordinate_spec (QGamma γ) H inversion inversion_mobius) hh hk hn hI

theorem normalizedArea_inverse {γ : ℝ} {h : PlaneField}
    (he : originalArea γ (inverseField γ h) = (originalArea γ h).map inversion.symm) :
    normalizedArea γ (inverseField γ h) = (normalizedArea γ h).map inversion.symm := by
  have ht : total γ (inverseField γ h) = total γ h := by
    rw [← originalArea_univ, he, Measure.map_apply inversion.symm.continuous.measurable
      MeasurableSet.univ, preimage_univ, originalArea_univ]
  change (total γ (inverseField γ h))⁻¹ • originalArea γ (inverseField γ h) =
    ((total γ h)⁻¹ • originalArea γ h).map inversion.symm
  rw [ht, he, Measure.map_smul _ inversion.symm.continuous.measurable.aemeasurable]

theorem markedObservable_inverse {γ : ℝ} (Φ : State → ℝ≥0∞) {h : PlaneField}
    (hr : ∃ H : HMinusOne, localField (QGamma γ) H = h)
    (ht : total γ (inverseField γ h) = total γ h) (p : Fin 3 → Sphere) :
    markedObservable γ Φ (inverseField γ h) p =
      markedObservable γ Φ h (fun i => inversion (p i)) := by
  have he : areaNormalize γ (inverseField γ h) = inverseField γ (areaNormalize γ h) := by
    unfold areaNormalize MoT.sphereArea
    change shift (inverseField γ h) (-(γ⁻¹ * Real.log (total γ (inverseField γ h)).toReal)) = _
    rw [ht, inverseField_shift γ hr]
    rfl
  unfold markedObservable
  rw [distinctMarks_comp_iff]
  split_ifs with hp
  · rw [he]
    obtain ⟨H, hH⟩ := areaNormalize_regular hr
    rw [← hH]
    simp only [inverseField, scalarize_localField]
    rw [state_recoordinate γ H inversion inversion_mobius hp]
  · rfl

theorem firstObservable_inverse {γ : ℝ} {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ)
    {h : PlaneField} (hr : ∃ H : HMinusOne, localField (QGamma γ) H = h)
    (he : originalArea γ (inverseField γ h) = (originalArea γ h).map inversion.symm) :
    firstObservable γ Φ (inverseField γ h) = lastObservable γ Φ h := by
  have ht : total γ (inverseField γ h) = total γ h := by
    rw [← originalArea_univ, he, Measure.map_apply inversion.symm.continuous.measurable
      MeasurableSet.univ, preimage_univ, originalArea_univ]
  have hm : Measurable (fun x => ∫⁻ z, markedObservable γ Φ (inverseField γ h) ![x, z, pole]
      ∂normalizedArea γ (inverseField γ h)) :=
    (measurable_marked_pair γ hΦ _ pole).lintegral_prod_right'
  rw [normalizedArea_inverse he] at hm
  unfold firstObservable lastObservable
  rw [normalizedArea_inverse he, lintegral_map hm inversion.symm.continuous.measurable]
  apply lintegral_congr
  intro x
  rw [lintegral_map (measurable_marked_one γ hΦ _ _ _) inversion.symm.continuous.measurable]
  apply lintegral_congr
  intro z
  rw [markedObservable_inverse Φ hr ht]
  congr 1
  funext i
  fin_cases i <;> simp [inversion_pole]

theorem weighted_inversion {γ : ℝ} (hγ : Subcritical γ)
    {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ h, w (MoT.sphereArea γ h) * firstObservable γ Φ h ∂MoT.sphereField γ (4 - γ ^ 2) =
    ∫⁻ h, w (MoT.sphereArea γ h) * lastObservable γ Φ h ∂MoT.sphereField γ (4 - γ ^ 2) := by
  let F := fun h => w (MoT.sphereArea γ h) * firstObservable γ Φ h
  let G := fun h => w (MoT.sphereArea γ h) * lastObservable γ Φ h
  have hF : Measurable F := (hw.comp (MoT.S04C3.meas_sphere γ)).mul
    (measurable_firstObservable γ hΦ)
  have hG : Measurable G := (hw.comp (MoT.S04C3.meas_sphere γ)).mul
    (measurable_lastObservable γ hΦ)
  have he : (fun h => F (inverseField γ h)) =ᵐ[MoT.sphereField γ (4 - γ ^ 2)] G := by
    apply sphereField_ae_of_sizes hγ
      (measurableSet_eq_fun (hF.comp (measurable_inverseField γ)) hG)
    intro A _
    filter_upwards [P11.sphere_round_regular γ (4 - γ ^ 2) A,
      P11.sphere_two_area_charts (subcritical_parameters hγ).1 A] with h hr hh
    obtain ⟨ha, k, hk, hn, hi⟩ := hh
    have ht := originalArea_inverse hr ha hk hn hi
    change w (MoT.sphereArea γ (inverseField γ h)) * firstObservable γ Φ (inverseField γ h) =
      w (MoT.sphereArea γ h) * lastObservable γ Φ h
    rw [firstObservable_inverse hΦ hr ht]
    congr 2
    apply congrArg ENNReal.toReal
    change total γ (inverseField γ h) = total γ h
    rw [← originalArea_univ, ht, Measure.map_apply inversion.symm.continuous.measurable
      MeasurableSet.univ, preimage_univ, originalArea_univ]
  calc
    (∫⁻ h, F h ∂MoT.sphereField γ (4 - γ ^ 2)) =
        ∫⁻ h, F h ∂(MoT.sphereField γ (4 - γ ^ 2)).map (inverseField γ) := by
          rw [sphereField_inverse_law hγ]
    _ = ∫⁻ h, F (inverseField γ h) ∂MoT.sphereField γ (4 - γ ^ 2) :=
      lintegral_map hF (measurable_inverseField γ)
    _ = ∫⁻ h, G h ∂MoT.sphereField γ (4 - γ ^ 2) := lintegral_congr_ae he

theorem weighted_ends_to_samples (hR : S33.Reroot) {γ : ℝ} (hγ : Subcritical γ)
    {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ h, w (MoT.sphereArea γ h) * endObservable γ Φ h ∂MoT.sphereField γ (4 - γ ^ 2) =
    ∫⁻ h, w (MoT.sphereArea γ h) * allObservable γ Φ h ∂MoT.sphereField γ (4 - γ ^ 2) :=
  (weighted_end_reroot hR hγ hΦ hw).trans
    ((weighted_inversion hγ hΦ hw).trans (weighted_last_reroot hR hγ hΦ hw))

end CriticalFK.P65
