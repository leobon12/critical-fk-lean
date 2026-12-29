import CriticalFK.P65Observables
import CriticalFK.P65Reroot

/-! Integrating the affine coordinate rule over fresh area marks. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P65
open ST2

theorem measurable_marked_pair (γ : ℝ) {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ)
    (h : PlaneField) (r : Sphere) :
    Measurable (fun q : Sphere × Sphere => markedObservable γ Φ h ![q.1, q.2, r]) :=
  (measurable_markedObservable γ hΦ).comp
    (measurable_const.prodMk (measurable_triple_map measurable_fst measurable_snd measurable_const))

theorem measurable_marked_one (γ : ℝ) {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ)
    (h : PlaneField) (x r : Sphere) :
    Measurable (fun z : Sphere => markedObservable γ Φ h ![x, z, r]) :=
  (measurable_marked_pair γ hΦ h r).comp (measurable_const.prodMk measurable_id)

theorem endObservable_affine {γ : ℝ} {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ)
    {h : PlaneField} (hr : ∃ H : HMinusOne, localField (QGamma γ) H = h)
    (hh : MoT.Anc.AreaRule γ ⊤ h) (a b : ℂ) (ha : a ≠ 0) :
    endObservable γ Φ (MoT.chg γ ⊤ (MoT.Sk03.simil a b) h) =
      ∫⁻ z, markedObservable γ Φ h ![pt b, z, pole] ∂normalizedArea γ h := by
  unfold endObservable
  rw [normalizedArea_affine hh a b ha,
    lintegral_map (measurable_marked_one γ hΦ _ _ _)
      (affineMap a b ha).symm.continuous.measurable]
  apply lintegral_congr
  intro z
  rw [markedObservable_affine Φ hr hh a b ha]
  congr 1
  funext i
  fin_cases i <;> simp [affineMap_pt, affineMap_pole]

theorem twoObservable_affine {γ : ℝ} {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ)
    {h : PlaneField} (hr : ∃ H : HMinusOne, localField (QGamma γ) H = h)
    (hh : MoT.Anc.AreaRule γ ⊤ h) (a b : ℂ) (ha : a ≠ 0) (r : Sphere) :
    (∫⁻ x, ∫⁻ z, markedObservable γ Φ (MoT.chg γ ⊤ (MoT.Sk03.simil a b) h) ![x, z, r]
      ∂normalizedArea γ (MoT.chg γ ⊤ (MoT.Sk03.simil a b) h)
      ∂normalizedArea γ (MoT.chg γ ⊤ (MoT.Sk03.simil a b) h)) =
      ∫⁻ x, ∫⁻ z, markedObservable γ Φ h ![x, z, affineMap a b ha r]
        ∂normalizedArea γ h ∂normalizedArea γ h := by
  let k := MoT.chg γ ⊤ (MoT.Sk03.simil a b) h
  have hm : Measurable (fun x => ∫⁻ z, markedObservable γ Φ k ![x, z, r]
      ∂normalizedArea γ k) := (measurable_marked_pair γ hΦ k r).lintegral_prod_right'
  rw [show normalizedArea γ k = (normalizedArea γ h).map (affineMap a b ha).symm from
    normalizedArea_affine hh a b ha] at hm
  rw [normalizedArea_affine hh a b ha,
    lintegral_map hm (affineMap a b ha).symm.continuous.measurable]
  apply lintegral_congr
  intro x
  rw [lintegral_map (measurable_marked_one γ hΦ _ _ _)
    (affineMap a b ha).symm.continuous.measurable]
  apply lintegral_congr
  intro z
  rw [markedObservable_affine Φ hr hh a b ha]
  congr 1
  funext i
  fin_cases i <;> simp

theorem endObservable_dilation {γ : ℝ} {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ)
    {h : PlaneField} (hr : ∃ H : HMinusOne, localField (QGamma γ) H = h)
    (hh : MoT.Anc.AreaRule γ ⊤ h) (a : ℂ) (ha : a ≠ 0) :
    endObservable γ Φ (MoT.chg γ ⊤ (MoT.mulChart a) h) = endObservable γ Φ h := by
  have he : MoT.Sk03.simil a 0 = MoT.mulChart a := by
    funext z
    simp [MoT.Sk03.simil, MoT.mulChart]
  rw [← he]
  exact endObservable_affine hΦ hr hh a 0 ha

theorem lastObservable_dilation {γ : ℝ} {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ)
    {h : PlaneField} (hr : ∃ H : HMinusOne, localField (QGamma γ) H = h)
    (hh : MoT.Anc.AreaRule γ ⊤ h) (a : ℂ) (ha : a ≠ 0) :
    lastObservable γ Φ (MoT.chg γ ⊤ (MoT.mulChart a) h) = lastObservable γ Φ h := by
  have he : MoT.Sk03.simil a 0 = MoT.mulChart a := by
    funext z
    simp [MoT.Sk03.simil, MoT.mulChart]
  rw [← he]
  change (∫⁻ x, ∫⁻ z, _ ∂_ ∂_) = _
  rw [twoObservable_affine hΦ hr hh a 0 ha (pt 0), affineMap_pt]
  simp only [mul_zero, add_zero]
  rfl

theorem normalizedArea_lintegral (γ : ℝ) (h : PlaneField)
    {f : Sphere → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂normalizedArea γ h =
      (total γ h)⁻¹ * ∫⁻ z, f (pt z) ∂MoT.planeArea γ h := by
  change ∫⁻ x, f x ∂(total γ h)⁻¹ • (MoT.planeArea γ h).map pt = _
  rw [lintegral_smul_measure, lintegral_map hf P11.measurable_pt]
  rfl

end CriticalFK.P65
