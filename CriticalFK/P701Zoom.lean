import CriticalFK.P701Defs
import CriticalFK.P203FieldCoordinates
import IGBlueprint.Lib.N79_2LiftRead
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N21_2FinModA

/-! P701: `zoomFields 0 1`, and restriction of fields which agree. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P701
open I01

theorem pullAdd_id (h : PlaneField) : pullAdd (U := (⊤ : Window)) ⊤ (fun w : ℂ => 0 + 1 * w) (fun _ => 0) h = h := by
  have hf : (fun w : ℂ => 0 + 1 * w) = id := by funext w; simp
  rw [hf]
  have hex : PullAdd (U := (⊤ : Window)) (V := (⊤ : Window)) id (fun _ => 0) h h := fun φ =>
    ⟨φ, by rw [image_id]; exact φ.tsupport_subset, fun z _ => by simp, by simp⟩
  have hs : PullAdd (U := (⊤ : Window)) (V := (⊤ : Window)) id (fun _ => 0) h
      (pullAdd (U := (⊤ : Window)) ⊤ id (fun _ => 0) h) := Classical.epsilon_spec ⟨h, hex⟩
  ext φ
  obtain ⟨ψ, -, h1, h2⟩ := hs φ
  have : ψ = φ := by
    ext z
    have := h1 z trivial
    simpa using this
  rw [h2, this]; simp

theorem restrict_apply {U : Window} (h : PlaneField) (φ : Test U) :
    restrictField U h φ = h (InteractingSLE.GFF.testIncl U ⊤ φ) := by
  rw [Lib.N25_2.restrictField_eq le_top]; rfl

/-- A smooth change which is constant on U is a shift there. -/
theorem restrict_change {U : Window} {f : ℂ → ℝ} {c : ℝ} (hf : IsWeylChange U c f) (h : PlaneField) :
    restrictField U (h + regular ⊤ f) = restrictField U (shift h c) := by
  ext φ
  rw [restrict_apply, restrict_apply]
  change h _ + regular ⊤ f _ = h _ + regular ⊤ (fun _ => c) _
  rw [Lib.N25_2.regular_apply (hf.1.continuous.locallyIntegrable.locallyIntegrableOn _),
    Lib.N25_2.regular_apply (locallyIntegrable_const c |>.locallyIntegrableOn _)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ (U : Set ℂ)
  · simp [hf.2.2 z hz]
  · have : InteractingSLE.GFF.testIncl U ⊤ φ z = 0 := by
      rw [InteractingSLE.GFF.coe_testIncl le_top]
      exact image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
    simp [this]

theorem restrict_top (h : PlaneField) : restrictField ⊤ h = h := by
  ext φ
  rw [restrict_apply]
  congr 1
  ext z
  rw [InteractingSLE.GFF.coe_testIncl le_top]

theorem comp_id (h : PlaneField) : MoT.S03F1.comp ⊤ (fun w : ℂ => 0 + 1 * w) h = h := pullAdd_id h

theorem zoom_id (F : Fields) (τ : ℝ) : zoomFields 0 1 τ F = (shift F.1 τ,F.2) := by
  have h1 : 2 * Real.log ‖(1 : ℂ)‖ + τ = τ := by simp
  have hp : (S10.localField ⊤ F.2) = F.2 := by
    change reduceField _ (restrictField ⊤ F.2.rep) = _
    rw [restrict_top]; exact Lib.N21_2Fin.reduce_rep S10.commonPeriod_pos _
  unfold zoomFields
  rw [comp_id, h1, hp]
  refine Prod.ext rfl ?_
  change reduceField _ (pullAdd (U := (⊤ : Window)) ⊤ (fun w : ℂ => 0 + 1 * w) (fun _ => 0) F.2.rep) = _
  rw [pullAdd_id]; exact Lib.N21_2Fin.reduce_rep S10.commonPeriod_pos _

theorem affine_id : affineSphere 0 1 = id := by
  have : (fun w : ℂ => 0 + 1 * w) = id := by funext w; simp
  rw [affineSphere, this]; exact OnePoint.map_id

end CriticalFK.P701
