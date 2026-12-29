import CriticalFK.P221OpenHistories
import CriticalFK.P221InternalHistories

/-! Open planar neighborhoods with finite whole wall histories. The shield
alternative is now genuinely open, even when the shield interiors are not.
The internal alternative uses the explicit raw/full-wall identification. -/
noncomputable section
open Set Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11 P220

def FiniteHistoryAt (d : DepthReader) (J : ExtensionArray) (roots : ℕ → ℕ)
    (U : Window) (z : ℂ) : Prop :=
  ∃ O : Window, z ∈ points O ∧ O ≤ U ∧
    ∃ origins : ℕ → ℤ, (∀ s, Even (origins s)) ∧
      (range (fun s n => (pt ⁻¹' wallSublevel d (J s) (roots s)
        (origins s) n) ∩ points O)).Finite

theorem finiteHistoryAt_shield {d : DepthReader} (hd : IsGraphDepth d)
    {J : ExtensionArray} {roots : ℕ → ℕ} {U V B : Window} {z : ℂ}
    {shields : List SharedShield} (hS : ShieldAt d J roots U z V B shields)
    (hfol : ∀ s t, Follows (onSphere U)
      (comparisonWalls (J s)) (comparisonWalls (J t))) :
    FiniteHistoryAt d J roots U z := by
  let I := {H : SharedShield // H ∈ shields}
  haveI : Finite I := Set.finite_coe_iff.mpr shields.finite_toSet
  have hgeom (i : I) : ShieldGeometry J i.val := (hS.2.2.2.2.2.1 i.val i.property).2.1
  have hVU : V ≤ U := subset_closure.trans (hS.2.2.1.trans
    (subset_closure.trans hS.2.2.2.1))
  have hU (i : I) : i.val.comparison ⊆ onSphere U :=
    (hS.2.2.2.2.2.1 i.val i.property).1.trans
      (image_mono (subset_closure.trans hS.2.2.2.1))
  have hproper : onSphere U ≠ univ := by
    intro h
    have : pole ∈ onSphere U := h.symm ▸ mem_univ _
    obtain ⟨x, _, hx⟩ := this
    exact OnePoint.coe_ne_infty x hx
  have hcover (s j) : wallTrace (comparisonWalls (J s)) j ∩ onSphere V ⊆
      ⋃ i : I, i.val.inside := by
    intro x hx
    obtain ⟨H, hH, hxH⟩ := mem_iUnion₂.mp (hS.2.2.2.2.2.2.1 s j hx)
    exact mem_iUnion.mpr ⟨⟨H, hH⟩, hxH⟩
  obtain ⟨O, hO, hzO, hOV, origins, heven, hf⟩ :=
    open_histories_of_finite_shields hd J roots (fun i : I => i.val) hgeom
      (P209.isOpen_onSphere V) hU hproper hfol
      (fun i => hS.2.2.2.2.2.2.2.1 i.val i.property)
      hS.2.2.2.2.2.2.2.2 hcover (mem_image_of_mem pt hS.1)
  let W : Window := ⟨pt ⁻¹' O, hO.preimage OnePoint.continuous_coe⟩
  refine ⟨W, hzO, ?_, origins, heven, ?_⟩
  · intro x hx
    obtain ⟨y, hy, he⟩ := hOV hx
    exact hVU (OnePoint.coe_injective he ▸ hy)
  · apply (hf.image (fun f : ℤ → Set Sph => fun n => pt ⁻¹' f n)).subset
    rintro _ ⟨s, rfl⟩
    exact ⟨_, mem_range_self s, rfl⟩

/-- This adapter records precisely the extra geometric premise of the
point-profile proof; it is not offered as a P6.11 theorem. -/
theorem shield_neighborhood_histories_of (hl : S10.P6_1_local)
    (hg : S10.P6_1_geometry) :
    ForComparisons fun d J roots _ U =>
      ∀ z V B shields, ShieldAt d J roots U z V B shields →
        FiniteHistoryAt d J roots U z := by
  intro d hd K U p q hb κ hκ
  filter_upwards [conditional_follows_of hl hg U κ hκ] with x hx
  filter_upwards [hx] with J hJ
  intro roots hr z V B shields hS
  exact finiteHistoryAt_shield hd hS hJ

/-- One actual common internal hierarchy suffices once its raw drawing is
identified with the global wall balls on its domain. -/
theorem finiteHistoryAt_internal {d : DepthReader} (hd : IsGraphDepth d)
    {J : ExtensionArray} {roots : ℕ → ℕ} {U : Window} {z : ℂ}
    (C : ℕ → UnroutedCaller)
    (hz : z ∈ points (C 0).node.domain)
    (hU : points (C 0).node.domain ⊆ points U)
    (hcommon : ∀ s, SameInternalHierarchy (C s) (C 0))
    (hR : ∀ s, RawDirichletReads (C s).node)
    (hdisj : ∀ s, Disjoint (points (C s).node.domain)
      (pt ⁻¹' fullWallBall (comparisonWalls (J s)) (roots s) (C s).depth))
    (hraw : ∀ s n, (pt ⁻¹' fullWallBall (comparisonWalls (J s)) (roots s)
        ((C s).depth + n)) ∩ points (C s).node.domain =
      rawDrawing (C s).node.domain (C s).node.mean (C s).node.field n ∩
        points (C s).node.domain) : FiniteHistoryAt d J roots U z := by
  exact ⟨(C 0).node.domain, hz, hU,
    finite_histories_of_shared_internal hd J roots C hcommon hR hdisj hraw _ Subset.rfl⟩

end CriticalFK.P221
