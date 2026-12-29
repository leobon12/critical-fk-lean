import CriticalFK.P204BoundaryReadout
import CriticalFK.P205Left

/-! Fixed changes of coordinates and Borel side windows for the global
boundary parametrization used in component enumeration. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P204
open S10

def wallImage (f : Sph ≃ₜ Sph) (W : Wall) : Wall :=
  ⟨W.loop.map f, f W.leftPoint, W.level⟩

theorem measurable_wallImage (f : Sph ≃ₜ Sph) : Measurable (wallImage f) := by
  let := P12.loop_secondCountable
  have hc : Continuous (fun L : ST3.Loop => L.map f) :=
    (P12.Curve.map_uniformContinuous f).continuous
  have hm := hc.measurable
  exact P206.measurable_wallDecode.comp
    ((hm.comp P206.measurable_wallCode.fst).prodMk
      ((f.continuous.measurable.comp P206.measurable_wallCode.snd.fst).prodMk
        P206.measurable_wallCode.snd.snd))

theorem wallImage_valid (f : Sph ≃ₜ Sph) {W : Wall} (hW : W.Valid) :
    (wallImage f W).Valid := by
  refine ⟨P38.loop_map_simple f hW.1, ?_⟩
  change f W.leftPoint ∉ (W.loop.map f).trace
  rw [P38.loop_map_trace, f.injective.mem_set_image]
  exact hW.2

theorem wallImage_left (f : Sph ≃ₜ Sph) {W : Wall} (hW : W.Valid) :
    (wallImage f W).left = f '' W.left := by
  unfold Wall.left wallImage
  rw [P38.loop_map_trace, ← image_compl_eq f.bijective]
  exact (f.image_connectedComponentIn hW.2).symm

theorem wallImage_right (f : Sph ≃ₜ Sph) {W : Wall} (hW : W.Valid) :
    (wallImage f W).right = f '' W.right := by
  unfold Wall.right
  rw [wallImage_left f hW]
  change (W.loop.map f).traceᶜ \ f '' W.left = _
  rw [P38.loop_map_trace, ← image_compl_eq f.bijective, image_sdiff f.injective]

theorem measurable_leftWindow : Measurable (fun W : Wall => sideWindow W .left) := by
  apply MoT.S05M2.measurable_window_iff.2
  intro q r _
  exact P205.measurableSet_left (isCompact_closedBall _ _)

theorem measurableSet_mem_left (z : Sph) : MeasurableSet {W : Wall | z ∈ W.left} := by
  let := P12.loop_secondCountable
  exact (P205.isOpen_component.measurableSet).preimage
    (P206.measurable_wallCode.fst.prodMk
      (P206.measurable_wallCode.snd.fst.prodMk measurable_const))

theorem left_right_twoSides {W : Wall} (hW : W.Valid) :
    P209.TwoSides W.loop.trace W.left W.right := by
  obtain ⟨A, hA⟩ := P205.side_twoSides hW .left
  change P209.TwoSides W.loop.trace W.left A at hA
  have he : W.right = A := by
    change W.loop.traceᶜ \ W.left = A
    rw [← hA.union, union_sdiff_left]
    exact hA.disj.symm.sdiff_eq_left
  exact he ▸ hA

theorem onSphere_leftWindow {W : Wall} (hp : pole ∉ W.left) :
    onSphere (sideWindow W .left) = W.left := by
  change pt '' points (sideWindow W .left) = _
  rw [P205.points_left]
  apply Subset.antisymm (image_preimage_subset _ _)
  intro z hz
  cases z using OnePoint.rec with
  | infty => exact (hp hz).elim
  | coe z => exact ⟨z, hz, rfl⟩

theorem leftWindow_bounded {W : Wall} (hW : W.Valid) (hp : pole ∈ W.right) :
    Bornology.IsBounded (points (sideWindow W .left)) := by
  have ht := left_right_twoSides hW
  have hc : pole ∉ closure W.left := fun hx =>
    (ht.disj.symm.closure_right ht.openB).le_bot ⟨hp, hx⟩
  rw [P205.points_left]
  exact (Lib.SphereRiemann.isCompact_preimage_pt isClosed_closure hc).isBounded.subset
    (preimage_mono subset_closure)

/-- Rational finite coordinates can be chosen on both sides of every valid
wall, even when one of the sides contains the old coordinate pole. -/
theorem exists_rational_sides {W : Wall} (hW : W.Valid) :
    ∃ r q : ℚ × ℚ, pt (⟨r.1, r.2⟩ : ℂ) ∈ W.left ∧
      pt (⟨q.1, q.2⟩ : ℂ) ∈ W.right := by
  obtain ⟨r, ε, hε, hr⟩ := P205.exists_ball_left hW
  have hr' : pt (⟨r.1, r.2⟩ : ℂ) ∈ W.left := by
    rw [P205.points_left] at hr
    apply hr
    exact mem_closedBall_self (by exact_mod_cast hε.le)
  have ht := left_right_twoSides hW
  obtain ⟨z, hz⟩ := ht.connB.nonempty
  let V : Wall := ⟨W.loop, z, W.level⟩
  have hV : V.Valid := ⟨hW.1, hz.1⟩
  have he : V.left = W.right := ht.symm.compA hz
  obtain ⟨q, δ, hδ, hq⟩ := P205.exists_ball_left hV
  have hq' : pt (⟨q.1, q.2⟩ : ℂ) ∈ V.left := by
    rw [P205.points_left] at hq
    apply hq
    exact mem_closedBall_self (by exact_mod_cast hδ.le)
  exact ⟨r, q, hr', he ▸ hq'⟩

end CriticalFK.P204
