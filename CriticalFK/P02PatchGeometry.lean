import CriticalFK.P02ScalingGeometry
import CriticalFK.P02PatchKernels
import CriticalFK.P02InternalLocal
import CriticalFK.P46LocalLength

/-! Regular patch certificates give length geometry and compatible metric germs. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

theorem internalDistance_planar_internal
    (d : SupercriticalLQGUniqueness.LSCMetric)
    (hl : d.IsLengthSpace) (hf : ∀ x y : ℂ, d.1 (x, y) < ∞)
    (ht : IsHomeomorph d.pt) {V U : Window} (hVU : V ≤ U) (x y : V) :
    internalDistance (⟨d.internal U, continuous_internal d hl hf ht U⟩ : Distance U)
      {z | z.1 ∈ (V : Set ℂ)} ⟨x, hVU x.2⟩ ⟨y, hVU y.2⟩ = d.internal V (x, y) := by
  let E := (PositiveQMetric.LSCMetric.ofPlanar d).toExtMetric.internalMetric (U : Set ℂ)
  let e := (planar_internal_homeomorph d hl hf ht U).homeomorph E.pt
  rw [internalDistance_code_eq _ e (fun x y =>
    (PositiveQMetric.LSCMetric.ofPlanar_internal d U (x, y)).symm)]
  exact ((PositiveQMetric.LSCMetric.ofPlanar d).toExtMetric.internalMetric_internal
    hVU (x, y)).trans (PositiveQMetric.LSCMetric.ofPlanar_internal d V (x, y))

theorem RegularPatch.local_length {R : MetricRule} {U : Window} {η : Fld U}
    (h : RegularPatch R U η) : IsLocalLengthMetric (R U η) := by
  obtain ⟨d, a, ha, hl, hf, ht, he, _⟩ := h
  have heq : R U η = mulDistance (ENNReal.ofReal a) ENNReal.ofReal_ne_top
      (⟨d.internal U, continuous_internal d hl hf ht U⟩ : Distance U) :=
    ContinuousMap.ext he
  rw [heq]
  exact isLocalLengthMetric_mulDistance a ha _ (planar_internal_local_length d hl hf ht U)

theorem RegularPatch.disk_restriction {R : MetricRule} {U : Window} {η : Fld U}
    (h : RegularPatch R U η) (r : RationalDisk) (hr : 0 < r.2.2)
    (hc : Metric.closedBall (diskCenter r) (r.2.2 : ℝ) ⊆ (U : Set ℂ))
    (x y : diskWindow r) :
    internalDistance (R U η) {z | z.1 ∈ (diskWindow r : Set ℂ)}
      ⟨x, hc (Metric.ball_subset_closedBall x.2)⟩
      ⟨y, hc (Metric.ball_subset_closedBall y.2)⟩ =
        R (diskWindow r) (restrictField (diskWindow r) η) (x, y) := by
  obtain ⟨d, a, ha, hl, hf, ht, he, hdisk⟩ := h
  have heq : R U η = mulDistance (ENNReal.ofReal a) ENNReal.ofReal_ne_top
      (⟨d.internal U, continuous_internal d hl hf ht U⟩ : Distance U) :=
    ContinuousMap.ext he
  rw [heq, internalDistance_mulDistance _ _ (ENNReal.ofReal_pos.mpr ha).ne',
    internalDistance_planar_internal d hl hf ht (Metric.ball_subset_closedBall.trans hc),
    hdisk r hr hc]

/-- Two patches agreeing after internalization on a smaller disk have equal
ambient metric germs near each point of that disk. -/
theorem metric_germs_of_common_internal {U V W : Window} (hWU : W ≤ U) (hWV : W ≤ V)
    (d : Distance U) (e : Distance V) (hd : IsLocalLengthMetric d) (he : IsLocalLengthMetric e)
    (hcommon : ∀ x y : W,
      internalDistance d {z | z.1 ∈ (W : Set ℂ)} ⟨x, hWU x.2⟩ ⟨y, hWU y.2⟩ =
      internalDistance e {z | z.1 ∈ (W : Set ℂ)} ⟨x, hWV x.2⟩ ⟨y, hWV y.2⟩)
    (x : W) : ∃ O : Set ℂ, IsOpen O ∧ (x : ℂ) ∈ O ∧
      ∃ (hU : O ⊆ (U : Set ℂ)) (hV : O ⊆ (V : Set ℂ)),
      ∀ (y : ℂ) (hy : y ∈ O) (z : ℂ) (hz : z ∈ O),
        d (⟨y, hU hy⟩, ⟨z, hU hz⟩) = e (⟨y, hV hy⟩, ⟨z, hV hz⟩) := by
  obtain ⟨N, hn, hNW, hN⟩ := internalDistance_locally_eq d hd
    {z | z.1 ∈ (W : Set ℂ)} (W.isOpen.preimage continuous_subtype_val) ⟨x, hWU x.2⟩ x.2
  obtain ⟨M, hm, hMW, hM⟩ := internalDistance_locally_eq e he
    {z | z.1 ∈ (W : Set ℂ)} (W.isOpen.preimage continuous_subtype_val) ⟨x, hWV x.2⟩ x.2
  obtain ⟨N', hN'N, hoN, hxN⟩ := mem_nhds_iff.mp hn
  obtain ⟨M', hM'M, hoM, hxM⟩ := mem_nhds_iff.mp hm
  let O : Set ℂ := (Subtype.val '' N') ∩ (Subtype.val '' M')
  have hOU : O ⊆ (U : Set ℂ) := fun y hy => by
    obtain ⟨z, _, rfl⟩ := hy.1
    exact z.2
  have hOV : O ⊆ (V : Set ℂ) := fun y hy => by
    obtain ⟨z, _, rfl⟩ := hy.2
    exact z.2
  refine ⟨O, (U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hoN).inter
    (V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hoM),
    ⟨⟨⟨x, hWU x.2⟩, hxN, rfl⟩, ⟨⟨x, hWV x.2⟩, hxM, rfl⟩⟩, hOU, hOV, ?_⟩
  intro y hy z hz
  have hyN : (⟨y, hOU hy⟩ : U) ∈ N := by
    obtain ⟨y', hy', heq⟩ := hy.1
    have hh : y' = (⟨y, hOU hy⟩ : U) := Subtype.ext heq
    exact hh ▸ hN'N hy'
  have hzN : (⟨z, hOU hz⟩ : U) ∈ N := by
    obtain ⟨z', hz', heq⟩ := hz.1
    have hh : z' = (⟨z, hOU hz⟩ : U) := Subtype.ext heq
    exact hh ▸ hN'N hz'
  have hyM : (⟨y, hOV hy⟩ : V) ∈ M := by
    obtain ⟨y', hy', heq⟩ := hy.2
    have hh : y' = (⟨y, hOV hy⟩ : V) := Subtype.ext heq
    exact hh ▸ hM'M hy'
  have hzM : (⟨z, hOV hz⟩ : V) ∈ M := by
    obtain ⟨z', hz', heq⟩ := hz.2
    have hh : z' = (⟨z, hOV hz⟩ : V) := Subtype.ext heq
    exact hh ▸ hM'M hz'
  exact (hN _ hyN _ hzN).symm.trans
    ((hcommon ⟨y, hNW hyN⟩ ⟨z, hNW hzN⟩).trans (hM _ hyM _ hzM))

/-- Restrictions of one field force certified patches to agree on overlaps. -/
theorem regularPatch_germs {R : MetricRule} {U V W : Window}
    (hVU : V ≤ U) (hWU : W ≤ U) (η : Fld U)
    (hV : RegularPatch R V (restrictField V η))
    (hW : RegularPatch R W (restrictField W η))
    (x : V) (hxW : (x : ℂ) ∈ (W : Set ℂ)) :
    ∃ O : Set ℂ, IsOpen O ∧ (x : ℂ) ∈ O ∧
      ∃ (hi : O ⊆ (V : Set ℂ)) (hj : O ⊆ (W : Set ℂ)),
      ∀ (y : ℂ) (hy : y ∈ O) (z : ℂ) (hz : z ∈ O),
        R V (restrictField V η) (⟨y, hi hy⟩, ⟨z, hi hz⟩) =
        R W (restrictField W η) (⟨y, hj hy⟩, ⟨z, hj hz⟩) := by
  obtain ⟨r, hr, hxr, hc⟩ := P46.exists_rational_disk (V.isOpen.inter W.isOpen) ⟨x.2, hxW⟩
  have hcV := hc.trans inter_subset_left
  have hcW := hc.trans inter_subset_right
  have hrV : diskWindow r ≤ V := Metric.ball_subset_closedBall.trans hcV
  have hrW : diskWindow r ≤ W := Metric.ball_subset_closedBall.trans hcW
  apply metric_germs_of_common_internal hrV hrW
    (R V (restrictField V η)) (R W (restrictField W η)) hV.local_length hW.local_length
    (fun y z => ?_) ⟨x, hxr⟩
  rw [hV.disk_restriction r hr hcV, hW.disk_restriction r hr hcW,
    restrictField_restrict hrV hVU, restrictField_restrict hrW hWU]

end CriticalFK.P02
