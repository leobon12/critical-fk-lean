import CriticalFK.P1166Loops
import CriticalFK.P38CollectionAction
import IGBlueprint.Lib.N4_1NoiseTransport
import IGBlueprint.Lib.N21_2PointTestCov
import SupercriticalConformalCovariance.ZBConformal.Pullback

/-! The unsigned observable and the Green covariance under `z ↦ 1 / (z - q)`.
The point `q` is off the support of the test, so no distribution is pulled
through the pole. The image of the pole is a removable point. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open IGBlueprint.Lib.SphereTopology
open SupercriticalConformalCovariance
open scoped Classical ENNReal
namespace CriticalFK.P1166
open S10

theorem awayRegion_map (f : ST3.Sphere ≃ₜ ST3.Sphere) (V L : ST3.Loop) :
    awayRegion (V.map f) (L.map f) = f '' awayRegion V L := by
  ext y
  obtain ⟨z, rfl⟩ := f.surjective y
  have hc : (f '' V.trace)ᶜ = f '' V.traceᶜ := (image_compl_eq f.bijective).symm
  rw [f.injective.mem_set_image]
  simp only [awayRegion, mem_ofPred_eq, P38.loop_map_trace, f.injective.mem_set_image, hc]
  refine and_congr_right fun hz => ?_
  rw [← f.image_connectedComponentIn hz, disjoint_image_iff f.injective]

theorem map_injective (f : ST3.Sphere ≃ₜ ST3.Sphere) :
    Function.Injective fun L : ST3.Loop => L.map f := by
  intro a b h
  have h' := congrArg (fun L : ST3.Loop => L.map f.symm) h
  dsimp only at h'
  rwa [← P38.loop_map_trans, ← P38.loop_map_trans, Homeomorph.self_trans_symm,
    P38.loop_map_refl, P38.loop_map_refl] at h'

def cutPlane (q : ℂ) : Window := win ({q}ᶜ)

theorem points_cutPlane (q : ℂ) : points (cutPlane q) = {q}ᶜ :=
  isClosed_singleton.isOpen_compl.interior_eq

theorem inv_bijection (q : ℂ) :
    IsConformalBijection (fun z : ℂ => (z - q)⁻¹) (cutPlane q) (cutPlane 0) := by
  have h1 : ((cutPlane q : Window) : Set ℂ) = {q}ᶜ := points_cutPlane q
  have h2 : ((cutPlane 0 : Window) : Set ℂ) = {0}ᶜ := points_cutPlane 0
  rw [h1, h2]
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z _ w _ h => ?_, fun w hw => ?_⟩
  · exact ((differentiableAt_id.sub_const q).inv (sub_ne_zero.2 hz)).differentiableWithinAt
  · exact inv_ne_zero (sub_ne_zero.2 hz)
  · exact sub_left_injective (inv_injective h)
  · refine ⟨w⁻¹ + q, fun h => inv_ne_zero hw ?_, by simp⟩
    have h' : w⁻¹ + q = q := h
    simpa using h'

/-- The transported test, extended by zero to the plane. -/
def pushTest (q : ℂ) (χ : PlaneTest) : PlaneTest :=
  asTest ⊤ (confPushTest (inv_bijection q) (asTest (cutPlane q) χ))

theorem coe_pushTest (q : ℂ) (χ : PlaneTest) :
    (pushTest q χ : ℂ → ℝ) = confPushTest (inv_bijection q) (asTest (cutPlane q) χ) :=
  Lib.N2_3.coe_asTest _ (subset_univ _)

theorem coe_cut {q : ℂ} {χ : PlaneTest} (hq : q ∉ tsupport χ) :
    (asTest (cutPlane q) χ : ℂ → ℝ) = χ :=
  Lib.N2_3.coe_asTest χ (by rw [points_cutPlane]; exact fun z hz h => hq (h ▸ hz))

theorem tsupport_pushTest (q : ℂ) (χ : PlaneTest) : (0 : ℂ) ∉ tsupport (pushTest q χ) := by
  rw [coe_pushTest]
  intro h
  have h1 := (confPushTest (inv_bijection q) (asTest (cutPlane q) χ)).tsupport_subset h
  have h2 : (0 : ℂ) ∈ points (cutPlane 0) := h1
  rw [points_cutPlane] at h2
  exact h2 rfl

theorem integral_pushTest {q : ℂ} {χ : PlaneTest} (hq : q ∉ tsupport χ) (u : ℂ → ℝ) :
    ∫ z, u z * pushTest q χ z = ∫ z, u (z - q)⁻¹ * χ z := by
  rw [coe_pushTest, ZBConformal.integral_mul_confPushTest, coe_cut hq]

theorem setIntegral_pushTest {q : ℂ} {χ : PlaneTest} (hq : q ∉ tsupport χ)
    {A : Set ST3.Sphere} (hA : IsOpen A) :
    ∫ z in pt ⁻¹' (toPole q '' A), pushTest q χ z = ∫ z in pt ⁻¹' A, χ z := by
  have ho : IsOpen (toPole q '' A) := (toPole q).isOpenMap _ hA
  have hm1 : MeasurableSet (pt ⁻¹' (toPole q '' A) : Set ℂ) :=
    (ho.preimage OnePoint.continuous_coe).measurableSet
  have hm2 : MeasurableSet (pt ⁻¹' A : Set ℂ) :=
    (hA.preimage OnePoint.continuous_coe).measurableSet
  rw [← integral_indicator hm1, ← integral_indicator hm2]
  have h1 (B : Set ST3.Sphere) (g : ℂ → ℝ) (z : ℂ) :
      (pt ⁻¹' B).indicator g z = (pt ⁻¹' B).indicator (fun _ => (1 : ℝ)) z * g z := by
    by_cases h : z ∈ (pt ⁻¹' B : Set ℂ)
    · rw [indicator_of_mem h, indicator_of_mem h, one_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  simp_rw [h1 _ (pushTest q χ), h1 _ χ]
  rw [integral_pushTest hq]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ z : ℂ, z ≠ q := by
    simp [ae_iff]
  filter_upwards [hne] with z hz
  have he : (pt (z - q)⁻¹ : ST3.Sphere) = toPole q (pt z) := by
    rw [toPole_apply_pt, invert_pt_of_ne (sub_ne_zero.2 hz)]
  congr 1
  have hiff : (z - q)⁻¹ ∈ (pt ⁻¹' (toPole q '' A) : Set ℂ) ↔ z ∈ (pt ⁻¹' A : Set ℂ) := by
    rw [mem_preimage, he, (toPole q).injective.mem_set_image, mem_preimage]
  by_cases h : z ∈ (pt ⁻¹' A : Set ℂ)
  · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h)]
  · rw [indicator_of_notMem h, indicator_of_notMem fun hc => h (hiff.1 hc)]

theorem loopCos_map {q : ℂ} {χ : PlaneTest} (hq : q ∉ tsupport χ) (V L : ST3.Loop) :
    loopCos (pushTest q χ) (L.map (toPole q)) (V.map (toPole q)) = loopCos χ L V := by
  unfold loopCos awayMass
  rw [awayRegion_map, setIntegral_pushTest hq (isOpen_awayRegion V L)]
  congr 2
  exact if_congr (map_injective (toPole q)).eq_iff rfl rfl

theorem diameter_map_pos (f : ST3.Sphere ≃ₜ ST3.Sphere) (L : ST3.Loop) :
    0 < (L.map f).diameter ↔ 0 < L.diameter := by
  have h (M : ST3.Loop) : 0 < M.diameter ↔ M.trace.Nontrivial := by
    constructor
    · intro h0
      by_contra hn
      exact h0.ne' (Metric.diam_subsingleton (not_nontrivial_iff.1 hn))
    · rintro ⟨x, hx, y, hy, hxy⟩
      exact (dist_pos.2 hxy).trans_le
        (Metric.dist_le_diam_of_mem (P170.trace_isCompact M).isBounded hx hy)
  rw [h, h, P38.loop_map_trace]
  exact image_nontrivial f.injective

/-- The unsigned observable is covariant; no regularity of the collection is used. -/
theorem loopChar_map {q : ℂ} {χ : PlaneTest} (hq : q ∉ tsupport χ)
    (Γ : ST3.LoopCollection) (L : ST3.Loop) :
    loopChar (pushTest q χ) (ST3.mapCollection (toPole q) Γ) (L.map (toPole q)) =
      loopChar χ Γ L := by
  obtain ⟨e, he⟩ := ST3.mapCollection_spec (toPole q) Γ
  unfold loopChar
  refine if_congr (diameter_map_pos _ _) ?_ rfl
  rw [← e.tprod_eq]
  exact tprod_congr fun i => by rw [he, loopCos_map hq]

/-- Green covariance on a side whose complement contains `q`. -/
theorem green_map {q : ℂ} {χ : PlaneTest} (hq : q ∉ tsupport χ) {A : Set ST3.Sphere}
    (hA : IsOpen A) (hqA : pt q ∉ A) :
    greenCov (pt ⁻¹' (toPole q '' A)) (pushTest q χ) (pushTest q χ) =
      greenCov (pt ⁻¹' A) χ χ := by
  have ho : IsOpen (pt ⁻¹' (toPole q '' A) : Set ℂ) :=
    ((toPole q).isOpenMap _ hA).preimage OnePoint.continuous_coe
  have hsub : (pt ⁻¹' A : Set ℂ) ⊆ points (cutPlane q) := by
    rw [points_cutPlane]
    exact fun z hz h => hqA ((mem_singleton_iff.1 h) ▸ hz)
  have hE : IsOpen (pt ⁻¹' (toPole q '' A) \ {0} : Set ℂ) := ho.sdiff isClosed_singleton
  have himg : (fun z : ℂ => (z - q)⁻¹) '' (pt ⁻¹' A) = pt ⁻¹' (toPole q '' A) \ {0} := by
    have hp (z : ℂ) (hz : z ≠ q) : (pt (z - q)⁻¹ : ST3.Sphere) = toPole q (pt z) := by
      rw [toPole_apply_pt, invert_pt_of_ne (sub_ne_zero.2 hz)]
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzq : z ≠ q := fun h => hqA (h ▸ hz)
      exact ⟨⟨pt z, hz, (hp z hzq).symm⟩, inv_ne_zero (sub_ne_zero.2 hzq)⟩
    · rintro ⟨⟨y, hy, hyw⟩, hw⟩
      have hw0 : w ≠ 0 := hw
      have hzq : w⁻¹ + q ≠ q := fun h => inv_ne_zero hw0 (by simpa using h)
      have h2 : toPole q (pt (w⁻¹ + q)) = pt w := by
        rw [← hp _ hzq]
        simp
      have h3 : pt (w⁻¹ + q) = y := (toPole q).injective (h2.trans hyw.symm)
      exact ⟨w⁻¹ + q, by rw [mem_preimage, h3]; exact hy, by simp⟩
  rw [Lib.N21_2.greenCov_remove_point ho 0 (pushTest q χ) (pushTest q χ)
    (tsupport_pushTest q χ) (tsupport_pushTest q χ), coe_pushTest,
    Lib.N4_1.greenCov_subdomain_transport (inv_bijection q) hsub
      (hA.preimage OnePoint.continuous_coe) hE himg, coe_cut hq]

end CriticalFK.P1166
