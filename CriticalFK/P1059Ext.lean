import CriticalFK.P986Plan
import IGBlueprint.Lib.N30_1DiskEmbedding

/-! P1059: a chart of a cell, seen in the disk, extends to a homeomorphism of the sphere. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1059
open CriticalFK.P25 CriticalFK.P609

theorem closure_disc : closure disc = pt '' Metric.closedBall (0 : ℂ) 1 := by
  have hc : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  apply Subset.antisymm
  · refine closure_minimal (image_mono Metric.ball_subset_closedBall) ?_
    exact ((isCompact_closedBall (0 : ℂ) 1).image hc).isClosed
  · rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact image_closure_subset_closure_image hc

theorem TT_closure : TT' '' closure disc = closure half := by
  rw [TT'.image_closure, T_disc]

theorem TI_closure : TI '' closure half = closure disc := by
  rw [TI.image_closure, TI_half]

theorem TI_dsk {z : ℂ} (hz : z ∈ H) : TI (pt z) = pt (P460.dsk z) := by
  have h : TT' (pt (P460.dsk z)) = pt z := by
    rw [T_pt (P88.mem_disk.1 (P460.dsk_mem hz)), P460.toHalf_dsk hz]
  rw [← h]
  exact TI.apply_symm_apply _

/-- The chart `f` in the disk. -/
def cj (f : SphereMap) (x : Sph) : Sph := TI (f (TT' x))

theorem cj_pt {f : SphereMap} (hf : Gd f) {w : ℂ} (hw : ‖w‖ < 1) :
    cj f (pt w) = pt (P460.dsk (localCoord f (S44.toHalf w))) := by
  have h := hf.coe (toHalf_mem hw)
  rw [cj, T_pt hw, h.2, TI_dsk h.1]

theorem cj_disc {f : SphereMap} (hf : Gd f) {W : Window}
    (hW : points W = P460.dsk '' V f) : cj f '' disc = onSphere W := by
  show cj f '' disc = pt '' points W
  rw [hW]
  ext x
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    exact ⟨_, ⟨_, ⟨_, toHalf_mem hw', rfl⟩, rfl⟩, (cj_pt hf hw').symm⟩
  · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    have hw : ‖P460.dsk z‖ < 1 := P88.mem_disk.1 (P460.dsk_mem hz)
    refine ⟨_, ⟨_, mem_ball_zero_iff.2 hw, rfl⟩, ?_⟩
    rw [cj_pt hf hw, P460.toHalf_dsk hz]

/-- The conjugated chart is the restriction of a homeomorphism of the sphere. -/
theorem exists_ext {f : SphereMap} (hf : Gd f) {W : Window}
    (hW : points W = P460.dsk '' V f) :
    ∃ φ : Sph ≃ₜ Sph, EqOn φ (cj f) (closure disc) := by
  have hm : MapsTo f (closure half) (closure half) := hf.maps.closure_of_continuousOn hf.cont
  have hT : MapsTo TT' (closure disc) (closure half) := fun x hx => TT_closure ▸ mem_image_of_mem _ hx
  have hcm : MapsTo (cj f) (closure disc) (closure disc) := fun x hx =>
    TI_closure ▸ mem_image_of_mem _ (hm (hT hx))
  have hcc : ContinuousOn (cj f) (closure disc) :=
    TI.continuous.comp_continuousOn (hf.cont.comp TT'.continuous.continuousOn hT)
  have hci : InjOn (cj f) (closure disc) := fun x hx y hy h =>
    TT'.injective (hf.inj (hT hx) (hT hy) (TI.injective h))
  have hp : MapsTo pt (Metric.closedBall (0 : ℂ) 1) (closure disc) := fun z hz =>
    closure_disc ▸ mem_image_of_mem _ hz
  have hval (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
      cj f (pt z) = pt (localCoord (cj f) z) := by
    have h := hcm (hp hz)
    rw [closure_disc] at h
    obtain ⟨w, _, hw⟩ := h
    show _ = pt (value (cj f (pt z)))
    rw [← hw]; rfl
  have hvc : ContinuousOn (localCoord (cj f)) (Metric.closedBall 0 1) := by
    have hi : IsInducing (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isInducing
    rw [hi.continuousOn_iff]
    exact (hcc.comp OnePoint.continuous_coe.continuousOn hp).congr fun z hz => (hval z hz).symm
  have hvi : InjOn (localCoord (cj f)) (Metric.closedBall 0 1) := fun a ha b hb h =>
    OnePoint.coe_injective (hci (hp ha) (hp hb) ((hval a ha).trans ((congrArg pt h).trans (hval b hb).symm)))
  have him : localCoord (cj f) '' Metric.ball 0 1 = points W := by
    have h1 : pt '' (localCoord (cj f) '' Metric.ball 0 1) = pt '' points W := by
      rw [← show onSphere W = pt '' points W from rfl, ← cj_disc hf hW, image_image]
      show _ = cj f '' (pt '' Metric.ball 0 1)
      rw [image_image]
      exact image_congr fun z hz => (hval z (Metric.ball_subset_closedBall hz)).symm
    exact image_injective.2 OnePoint.coe_injective h1
  obtain ⟨E, hE⟩ := Lib.N30_1DiskEmbedding.exists_homeo_extending_disk hvc hvi
    (him ▸ W.isOpen)
  refine ⟨E.onePointCongr, ?_⟩
  rw [closure_disc]
  rintro _ ⟨z, hz, rfl⟩
  show pt (E z) = _
  rw [hE hz, hval z hz]

theorem ext_unif {f : SphereMap} (hf : Gd f) {W : Window}
    (hW : points W = P460.dsk '' V f) {φ : Sph ≃ₜ Sph} (hφ : EqOn φ (cj f) (closure disc)) :
    IsUniformization φ (onSphere dWin) (onSphere W) := by
  have hi : φ '' disc = onSphere W := (hφ.mono subset_closure).image_eq.trans (cj_disc hf hW)
  have hr : IsRegion disc := CriticalFK.S10.round_extended_identity.1.1
  rw [S10.onSphere_dWin]
  refine ⟨hr, hi ▸ ⟨φ.isOpenMap _ hr.1, hr.2.image _ φ.continuous.continuousOn⟩,
    ⟨fun x hx => hi ▸ mem_image_of_mem φ hx, φ.injective.injOn, hi.ge⟩, φ.continuous.continuousOn, ?_⟩
  rintro z ⟨z', hz', e⟩ -
  obtain rfl : z' = z := OnePoint.coe_injective e
  have hz : z' ∈ Metric.ball (0 : ℂ) 1 := hz'
  have hT : DifferentiableOn ℂ S44.toHalf (Metric.ball 0 1) :=
    P460.toHalf_onto.1.mono fun z hz => P88.mem_disk.2 (mem_ball_zero_iff.1 hz)
  have hTm : MapsTo S44.toHalf (Metric.ball 0 1) H := fun z hz => toHalf_mem (mem_ball_zero_iff.1 hz)
  have hg : DifferentiableOn ℂ (fun w => P460.dsk (localCoord f (S44.toHalf w))) (Metric.ball 0 1) :=
    P460.hdsk.1.comp (hf.diff.comp hT hTm) fun z hz => (hf.coe (hTm hz)).1
  refine ((hg z' hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
  show value (φ (pt y)) = _
  rw [hφ (subset_closure ⟨y, hy, rfl⟩), cj_pt hf (mem_ball_zero_iff.1 hy)]
  rfl

end CriticalFK.P1059
