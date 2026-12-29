import CriticalFK.P02PastedRestriction

/-! Pasting preserves the normalization on every whole-plane GFF plus a
continuous function, even when that law need not pass the disk certificates. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P02

variable {R : MetricRule} {C : PatchTests} (hC : PatchCertificates R C)

theorem pastedRule_germs_of_regularPatch {U : Window} {η : Fld U}
    (hc : HasCertifiedCover C U η) (hp : RegularPatch R U η) (x : U) :
    ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N,
      pastedRule hC U η (y, z) = R U η (y, z) := by
  obtain ⟨r, hr, hx⟩ := hc x
  obtain ⟨N, hN, hxN, heN⟩ := pastedRule_chart_germ hC hc hr ⟨x, hx⟩
  have hp' : RegularPatch R U (restrictField U η) := by
    simpa only [IGBlueprint.Lib.N21_2.restrictField_self] using hp
  obtain ⟨O, ho, hxO, hOU, hOr, heO⟩ := regularPatch_germs le_rfl
    (Metric.ball_subset_closedBall.trans hr.2.1) η hp'
    (hC.geometry _ _ hr.2.2) x hx
  simp only [IGBlueprint.Lib.N21_2.restrictField_self] at heO
  let L : Set U := Subtype.val ⁻¹' (O ∩ (Subtype.val '' N : Set ℂ))
  have hL : IsOpen L := (ho.inter
    ((diskWindow r).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hN)).preimage
      continuous_subtype_val
  refine ⟨L, hL.mem_nhds ⟨hxO, ⟨⟨x, hx⟩, hxN, rfl⟩⟩, ?_⟩
  intro y hy z hz
  obtain ⟨y', hy', ey⟩ := hy.2
  obtain ⟨z', hz', ez⟩ := hz.2
  have hyU : (⟨y', hr.2.1 (Metric.ball_subset_closedBall y'.2)⟩ : U) = y := Subtype.ext ey
  have hzU : (⟨z', hr.2.1 (Metric.ball_subset_closedBall z'.2)⟩ : U) = z := Subtype.ext ez
  have hyR : y' = (⟨y, hOr hy.1⟩ : diskWindow r) := Subtype.ext ey
  have hzR : z' = (⟨z, hOr hz.1⟩ : diskWindow r) := Subtype.ext ez
  have he := heN y' hy' z' hz'
  rw [hyU, hzU, hyR, hzR] at he
  exact he.trans (heO y hy.1 z hz.1).symm

theorem pastedRule_eq_of_regularPatch {U : Window} {η : Fld U}
    (hp : RegularPatch R U η) : pastedRule hC U η = R U η := by
  by_cases hc : HasCertifiedCover C U η
  · apply ContinuousMap.ext
    intro p
    exact distance_eq_of_local (R U η) (pastedRule hC U η) hp.local_length
      (pastedRule_geometry hC hc) (Homeomorph.refl U)
      (pastedRule_germs_of_regularPatch hC hc hp) p.1 p.2
  · simp only [pastedRule, dif_neg hc]

theorem pastedRule_reference (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (hR : ReferenceKernels ξ D R)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC) (hh : LQGMetric.IsGFFPlusCont h P) (U : Window) :
    ∀ᵐ ω ∂P, ∀ x y : U,
      pastedRule hC U (LQGMetric.restrictTo U (h ω)) (x, y) =
        (D (h ω)).internal U (x, y) := by
  filter_upwards [reference_regularPatch ξ D hD R hR P h hh U,
    hR.reference P h hh U] with ω hp he x y
  rw [pastedRule_eq_of_regularPatch hC hp, he]

end CriticalFK.P02
