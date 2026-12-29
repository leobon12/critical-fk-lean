import CriticalFK.P1059Ext
import CriticalFK.P38HeightReadout

/-! P1059: covariance of the nested loops under one fixed chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1059
open CriticalFK.P25 CriticalFK.P609 CriticalFK.P38 CriticalFK.S49
open ST3 (LoopCollection Loop Occurrence occurrenceLoop mapCollection mapCollection_spec)
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open SupercriticalConformalCovariance.BiLip.PortRev

/-- The reader in the image of a uniformization, for any boundary height. -/
theorem reader_conf (h : S43.U6_1a) {U W : Window} (hU : S43.BoundedDisk U) (hW : S43.BoundedDisk W)
    {φ : Sph ≃ₜ Sph} (hφ : IsUniformization φ (onSphere U) (onSphere W)) (c : ℝ) :
    ∀ᵐ k ∂gffLaw W (fun _ => c), nestingCollectionReader W c k =
      mapCollection φ (nestingCollectionReader U c (distPullback (conformal_localCoord hφ) k)) := by
  have hp : Measurable (distPullback (conformal_localCoord hφ) : Fld W → Fld U) := measurable_distPullback _
  have he : (gffLaw W (fun _ => c)).map (distPullback (conformal_localCoord hφ)) = gffLaw U (fun _ => c) :=
    gff_map_distPullback_const (LQGMetric.zbAdmissible_of_isBounded hU.2) (LQGMetric.zbAdmissible_of_isBounded hW.2) _ c
  have h2 := s43_ae_nestingCollectionReader h hU c
  rw [← he] at h2
  filter_upwards [s43_ae_nestingCollectionReader h hW c, ae_of_ae_map hp.aemeasurable h2,
    s43_ae_node_conformalCompatible h hU hW φ hφ c] with k k1 k2 k3
  exact s43_readout_unique k1.1 (conformal_readout φ hφ k3 k2.1)

theorem back {U W : Window} {g : ℂ → ℂ} (hg : IsConformalBijection g U W) (K : Fld W) :
    distPullback (inverse_conformal hg) (distPullback hg K) = K := by
  apply Lib.N25_2.fld_ext
  intro φ
  simp only [distPullback_apply, confPushTest_inverse_right]

/-- The field of the region, read in the disk. -/
theorem field_disk {f : SphereMap} (hf : Gd f) {W : Window} (hW : points W = P460.dsk '' V f)
    {φ : Sph ≃ₜ Sph} (hφ : EqOn φ (cj f) (closure disc)) {K : Fld W} {u : HField} {c : ℝ}
    (hK : pullAdd hWin (fun z => P460.dsk (localCoord f z)) (fun _ => 0) K = shift u c) :
    distPullback (conformal_localCoord (ext_unif hf hW hφ)) K = fieldHeightEquiv dWin c (Dk u) := by
  have hc := P986.diskCoord_conf hf hW
  have ht := P460.toHalf_onto
  show _ = shift (Dk u) c
  rw [← pullAdd_zero_eq_distPullback, Dk,
    ← Lib.N21_2.pullAdd_shift_window ht.1 ht.2.injOn ht.2.mapsTo continuousOn_const, ← hK]
  change _ = pullAdd dWin S44.toHalf (fun _ => 0) (pullAdd hWin (P986.diskCoord f) (fun _ => 0) K)
  rw [Lib.N4_6FieldCompose.pullAdd_comp hc.1 hc.2.injOn hc.2.mapsTo continuousOn_const
    ht.1 ht.2.injOn ht.2.mapsTo continuousOn_const]
  refine Lib.N21_2Fin.pullAdd_congr_window _ (fun z hz => ?_) fun z _ => by simp
  have hz' : ‖z‖ < 1 := P88.mem_disk.1 hz
  show value (φ (pt z)) = _
  rw [hφ (subset_closure ⟨z, mem_ball_zero_iff.2 hz', rfl⟩), cj_pt hf hz']
  rfl

/-- A collection of simple loops in `A` and its image under a homeomorphism. -/
theorem loopsBy_map (F : Sph ≃ₜ Sph) {A U : Set Sph} (hU : F '' A ⊆ U) {Γ : LoopCollection}
    (hs : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple)
    (hA : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ A) : LoopsBy F A U (mapCollection F Γ) Γ := by
  obtain ⟨e, he⟩ := mapCollection_spec F Γ
  have hi (i : Occurrence Γ) : (occurrenceLoop (e i)).trace = F '' (occurrenceLoop i).trace := by
    rw [he, loop_map_trace]
  refine ⟨e.trans ⟨fun i => ⟨i, ?_⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩, fun i => ⟨hs i, hA i, hi i⟩⟩
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [hi]
  exact (image_mono (hA j)).trans hU

theorem Gap1_of : CriticalFK.P986.Gap1 := by
  intro h f hf c
  by_cases hex : ∃ W : Window, points W = P460.dsk '' V f
  swap
  · exact ae_of_all _ fun u W K hW => (hex ⟨W, hW⟩).elim
  obtain ⟨W, hW⟩ := hex
  obtain ⟨φ, hφ⟩ := exists_ext hf hW
  have hu := ext_unif hf hW hφ
  have hB : S43.BoundedDisk W := by
    refine ⟨⟨φ, S10.onSphere_dWin ▸ hu⟩, bdd.2.subset (P986.chartWindow_le hf hW)⟩
  have zD := LQGMetric.zbAdmissible_of_isBounded bdd.2
  have zW := LQGMetric.zbAdmissible_of_isBounded hB.2
  set g := conformal_localCoord hu with hg
  -- the field of the region as a function of `u`
  have h1 : ∀ᵐ k ∂gffLaw dWin (fun _ => c), nestingCollectionReader W c (distPullback (inverse_conformal g) k) =
      mapCollection φ (nestingCollectionReader dWin c (distPullback g (distPullback (inverse_conformal g) k))) := by
    have h2 := reader_conf h bdd hB hu c
    rw [← gff_map_distPullback_const zW zD (inverse_conformal g) c] at h2
    exact ae_of_ae_map (measurable_distPullback _).aemeasurable h2
  have h3 := gff_map_fieldHeightEquiv zD 0 c
  rw [zero_add] at h3
  rw [← h3] at h1
  have h4 := ae_D (ae_of_ae_map (fieldHeightEquiv dWin c).measurable.aemeasurable h1)
  have h5 := ae_D (s43_nestingReader_heightShift h bdd 0 c)
  filter_upwards [h4, h5, L_raw h, L_in h] with u u4 u5 u6 u7
  intro W' K hW' hK
  obtain rfl : W' = W := SetLike.coe_injective (hW'.trans hW.symm)
  have hd : distPullback g K = fieldHeightEquiv dWin c (Dk u) := field_disk hf hW hφ hK
  rw [← hd, back g K, hd] at u4
  rw [zero_add] at u5
  rw [u4, u5]
  -- transport by the conjugated homeomorphism
  let F : Sph ≃ₜ Sph := (TI.trans φ).trans TT'
  have hF : EqOn F f (closure half) := fun x hx => by
    have hx' : TI x ∈ closure disc := TI_closure ▸ mem_image_of_mem _ hx
    show TT' (φ (TI x)) = f x
    rw [hφ hx']
    show TI.symm (TI (f (TI.symm (TI x)))) = f x
    rw [TI.symm_apply_apply, TI.symm_apply_apply]
  have hΓ : mapCollection TT' (mapCollection φ (nestingCollectionReader dWin 0 (Dk u))) = mapCollection F (L u) := by
    rw [u6]
    show _ = mapCollection F (mapCollection TT' (nst u))
    rw [← mapCollection_trans, ← mapCollection_trans]
    show mapCollection _ (nst u) = _
    congr 1
    refine Homeomorph.ext fun x => ?_
    show TT' (φ x) = TT' (φ (TI (TI.symm x)))
    rw [TI.apply_symm_apply]
  rw [hΓ]
  refine P612.loopsBy_congr hF (loopsBy_map F ?_ (L_sm u) fun i => (u7 i).trans subset_closure)
  rw [hF.image_eq]
  exact hf.cont.image_closure

#print axioms Gap1_of
end CriticalFK.P1059
