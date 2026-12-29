import CriticalFK.P1625Defs
import CriticalFK.P556Moved

/-! P1625: truth tests of the new clause of `IsMovedReading`. Its two sides are places and profiles of the same block in the
chart followed by the inverse of w ↦ z + a w; for z = 0, a = 1 the clause is the old one. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1625
open I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- The moved profiles are the profiles in K in the moved chart. -/
theorem moved_chart_profiles (z : ℂ) {a : ℂ} (ha : a ≠ 0) {K : Set ℂ} (hK : IsCompact K) (g : ReadChart)
    (x : RawSurfaceData Ω) (T : CostUnits) (ω : Ω) : ∃ B : ST1.Sphere ≃ₜ ST1.Sphere, ⇑B = P701.affineSphere z a ∧
      restrictProfiles K (profilesOf (surfaceStage x ω)
        (fun j => (⟨B.symm,B.symm.continuous⟩ : C(ST1.Sphere,ST1.Sphere)).comp (surfaceMap g x ω j)) T) =
          movedProfiles z a K (surfaceProfiles g x T ω) := by
  obtain ⟨B, hB⟩ := affine_homeo z ha
  exact ⟨B, hB, P556.moved_eq B (fun w => by rw [hB]; rfl) hK _ _ _
    (fun j p => (B.apply_symm_apply (surfaceMap g x ω j p)).symm) T⟩

/-- The moved places are the places of the preimages, in every chart. -/
theorem moved_chart_places (z : ℂ) {a : ℂ} (ha : a ≠ 0) (g : ReadChart) (x : RawSurfaceData Ω) (c : FiniteChartCode)
    (b : Fin c.blocks) (s : Ω × MosaicMarks) : movedPlaces z a (blockPlaces g x c b s) = fun r i =>
      decide (P701.affineSphere z a ⁻¹' (spatialUpperLimit fun j => gaugePlacement g x s.1 j ''
        refinedCell c b (x.primary.finite j s.1) (x.primary.scale j) s.2 (refineCode r)) ∩ ballUnion i).Nonempty := by
  funext r i
  unfold movedPlaces blockPlaces
  simp only [meets_moved z ha, decide_eq_true_eq]

/-- For z = 0, a = 1 the clause follows from the old one. -/
theorem clause_identity {Φ : UnitReading} {g : ReadChart} {K : Set ℂ} (hK : IsCompact K)
    {R : LocalSignature × BlockPayload → SurfaceProfiles} (hR : ReadsProfiles Φ g K fun _ _ => R)
    (κ : SurfaceKind) (x : RawSurfaceData Ω) (T : CostUnits) (L : BlockLimits Ω)
    (hx : IsSurfaceBlocks κ x T (stageReaders Φ T) L) (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks) :
    ∀ᵐ s ∂allChartMeasure x.primary c, BlockProtects g x c b ((fun w : ℂ => 0 + 1 * w) '' K) s →
      R (movedSignature 0 1 (localSignature g x L c b s),(L.actual c b s).2) =
        movedProfiles 0 1 K (surfaceProfiles g x T s.1) := by
  have hi : (fun w : ℂ => 0 + 1 * w) = id := by funext w; simp
  have ha : P701.affineSphere 0 1 = id := by rw [P701.affineSphere, hi]; exact OnePoint.map_id
  filter_upwards [hR.2.2 κ Ω x T L hx c hc b] with s hs hp
  rw [hi, image_id] at hp
  have h1 : movedPlaces 0 1 (blockPlaces g x c b s) = blockPlaces g x c b s := by
    rw [moved_chart_places 0 one_ne_zero, ha]; rfl
  have h2 : movedProfiles 0 1 K (surfaceProfiles g x T s.1) = restrictProfiles K (surfaceProfiles g x T s.1) :=
    (P556.moved_eq (Homeomorph.refl _) (fun w => by simp) hK _ _ _ (fun _ _ => rfl) T).symm
  rw [h2, ← hs hp]
  exact congrArg (fun w => R ((localNumber ⟨c,b⟩,entryData c b (L.cut c s),w),(L.actual c b s).2)) h1

end CriticalFK.P1625
