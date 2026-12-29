import CriticalFK.P65InversionArea

/-! Removing the area normalization through disintegration. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P65
open ST2

def plainMarked (γ : ℝ) (Φ : State → ℝ≥0∞) (h : PlaneField) (p : Fin 3 → Sphere) : ℝ≥0∞ :=
  if DistinctMarks p then Φ (subcriticalState γ (h, p)) else 0

theorem measurable_plainMarked (γ : ℝ) {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable (fun s : SubcriticalSample => plainMarked γ Φ s.1 s.2) :=
  Measurable.ite (measurable_snd P11.measurableSet_distinct)
    (hΦ.comp (measurable_subcriticalState γ)) measurable_const

def plainEnd (γ : ℝ) (Φ : State → ℝ≥0∞) (h : PlaneField) : ℝ≥0∞ :=
  ∫⁻ z, plainMarked γ Φ h ![pt 0, z, pole] ∂normalizedArea γ h

def plainAll (γ : ℝ) (Φ : State → ℝ≥0∞) (h : PlaneField) : ℝ≥0∞ :=
  ∫⁻ r, ∫⁻ x, ∫⁻ z, plainMarked γ Φ h ![x, z, r]
    ∂normalizedArea γ h ∂normalizedArea γ h ∂normalizedArea γ h

theorem measurable_plainEnd (γ : ℝ) {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable (plainEnd γ Φ) := by
  have hm : Measurable (fun q : PlaneField × Sphere =>
      plainMarked γ Φ q.1 ![pt 0, q.2, pole]) :=
    (measurable_plainMarked γ hΦ).comp
      (measurable_fst.prodMk (measurable_triple_map measurable_const measurable_snd measurable_const))
  exact hm.lintegral_kernel_prod_right' (κ := normalizedArea γ)

theorem measurable_plainTwo (γ : ℝ) {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable (fun q : PlaneField × Sphere => ∫⁻ x, ∫⁻ z,
      plainMarked γ Φ q.1 ![x, z, q.2]
        ∂normalizedArea γ q.1 ∂normalizedArea γ q.1) := by
  have hm : Measurable (fun q : ((PlaneField × Sphere) × Sphere) × Sphere =>
      plainMarked γ Φ q.1.1.1 ![q.1.2, q.2, q.1.1.2]) :=
    (measurable_plainMarked γ hΦ).comp
      (measurable_fst.fst.fst.prodMk
        (measurable_triple_map measurable_fst.snd measurable_snd measurable_fst.fst.snd))
  have hm1 : Measurable (fun q : (PlaneField × Sphere) × Sphere =>
      ∫⁻ z, plainMarked γ Φ q.1.1 ![q.2, z, q.1.2] ∂normalizedArea γ q.1.1) := by
    simpa only [Kernel.comap_apply] using hm.lintegral_kernel_prod_right'
      (κ := (normalizedArea γ).comap (fun q : (PlaneField × Sphere) × Sphere => q.1.1)
        measurable_fst.fst)
  simpa only [Kernel.comap_apply] using hm1.lintegral_kernel_prod_right'
    (κ := (normalizedArea γ).comap Prod.fst measurable_fst)

theorem measurable_plainAll (γ : ℝ) {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable (plainAll γ Φ) :=
  (measurable_plainTwo γ hΦ).lintegral_kernel_prod_right' (κ := normalizedArea γ)

theorem plainEnd_areaNormalize (γ : ℝ) (Φ : State → ℝ≥0∞) (h : PlaneField) :
    plainEnd γ Φ (areaNormalize γ h) = endObservable γ Φ h := by
  unfold plainEnd endObservable
  rw [normalizedArea_areaNormalize]
  rfl

theorem plainAll_areaNormalize (γ : ℝ) (Φ : State → ℝ≥0∞) (h : PlaneField) :
    plainAll γ Φ (areaNormalize γ h) = allObservable γ Φ h := by
  unfold plainAll allObservable
  rw [normalizedArea_areaNormalize]
  rfl

theorem unit_ends_to_samples (hR : S33.Reroot) {γ : ℝ} (hγ : Subcritical γ)
    {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ h, plainEnd γ Φ h ∂ordinarySphere γ =
      ∫⁻ h, plainAll γ Φ h ∂ordinarySphere γ := by
  obtain ⟨w, hw, _, he⟩ := to_unit_area hγ
  rw [← he (plainEnd γ Φ) (measurable_plainEnd γ hΦ),
    ← he (plainAll γ Φ) (measurable_plainAll γ hΦ)]
  simp_rw [plainEnd_areaNormalize, plainAll_areaNormalize]
  exact weighted_ends_to_samples hR hγ hΦ hw

end CriticalFK.P65
