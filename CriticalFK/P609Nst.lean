import CriticalFK.P609Read
import CriticalFK.P609Dil
import CriticalFK.P467Ker
import CriticalFK.P38DiskLaw
import CriticalFK.P38ConformalReadout
import CriticalFK.P38BoundaryHeight
import CriticalFK.P460Loops
import CriticalFK.P613Disk
import CriticalFK.P612Pull

/-! P609: the nested loops `L ψ` of the half-plane, a Borel function of the field, and their four basic properties. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P609
open ST3 (LoopCollection Loop Occurrence occurrenceLoop mapCollection mapCollection_spec)
open P467 (dp)
open S49 P38
open CriticalFK.S44 (toHalf)
open CriticalFK.P460 (zeroLaw)
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

theorem two_I : 2 * Complex.I ∈ H := by show 0 < (2 * Complex.I).im; simp

/-- The Moebius maps of the sphere which extend `S44.toHalf` and its inverse. -/
def TI : Sph ≃ₜ Sph := Lib.N34_5Fin.rmob (2 * Complex.I) 1 two_I one_ne_zero
def TT' : Sph ≃ₜ Sph := TI.symm

theorem TI_half : TI '' half = disc := Lib.N34_5Fin.rmob_half two_I norm_one one_ne_zero
theorem T_disc : TT' '' disc = half := by rw [← TI_half]; exact TI.symm_image_image _

theorem toHalf_mem {w : ℂ} (hw : ‖w‖ < 1) : toHalf w ∈ H := P460.toHalf_onto.2.mapsTo (P88.mem_disk.2 hw)

theorem TI_pt {z : ℂ} (hz : z ∈ H) : TI (pt z) = pt ((z - 2 * Complex.I) / (z + 2 * Complex.I)) := by
  have h1 : TI (pt z) = pt (1 * Lib.N34_5FinDsk.mob (2 * Complex.I) z) := Lib.N34_5Fin.rmob_pt two_I one_ne_zero (le_of_lt hz)
  rw [h1, one_mul]
  unfold Lib.N34_5FinDsk.mob
  rw [show (starRingEnd ℂ) (2 * Complex.I) = -(2 * Complex.I) by rw [map_mul, Complex.conj_I, map_ofNat]; ring, sub_neg_eq_add]

theorem T_pt {w : ℂ} (hw : ‖w‖ < 1) : TT' (pt w) = pt (toHalf w) := by
  have h1 : (1 - w) ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h, norm_one] at hw; exact lt_irrefl _ hw
  have h2 : TI (pt (toHalf w)) = pt w := by
    rw [TI_pt (toHalf_mem hw)]
    congr 1
    have h3 : toHalf w + 2 * Complex.I = 4 * Complex.I / (1 - w) := by unfold toHalf; field_simp; ring
    have h4 : toHalf w - 2 * Complex.I = 4 * Complex.I * w / (1 - w) := by unfold toHalf; field_simp; ring
    rw [h3, h4]
    have := Complex.I_ne_zero
    field_simp
  rw [← h2]; exact TI.symm_apply_apply _

/-- A sphere map which is given in the disk by a holomorphic function. -/
theorem unif {φ : Sph ≃ₜ Sph} {g : ℂ → ℂ} (h1 : φ '' disc = disc) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (h2 : ∀ z : ℂ, ‖z‖ < 1 → φ (pt z) = pt (g z)) : IsUniformization φ (onSphere dWin) (onSphere dWin) := by
  have h0 : onSphere dWin = disc := S10.onSphere_dWin
  have hr : IsRegion disc := CriticalFK.S10.round_extended_identity.1.1
  rw [h0]
  refine ⟨hr, hr, ⟨fun x hx => h1 ▸ mem_image_of_mem φ hx, φ.injective.injOn, h1.ge⟩, φ.continuous.continuousOn, ?_⟩
  rintro z ⟨z', hz', e⟩ -
  obtain rfl : z' = z := OnePoint.coe_injective e
  have hz : z' ∈ Metric.ball (0 : ℂ) 1 := by simpa [IGBlueprint.D] using hz'
  refine ((hg z' hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
  show value (φ (pt y)) = g y
  rw [h2 y (mem_ball_zero_iff.1 hy)]; rfl

/-- The field in the disk. -/
abbrev Dk (ψ : HField) : Fld dWin := pullAdd dWin toHalf (fun _ => 0) ψ

/-- **The nested loops of ψ** in the disk and in the half-plane. -/
def nst (ψ : HField) : LoopCollection := nestingCollectionReader dWin 0 (Dk ψ)
def L0 (ψ : HField) : LoopCollection := mapCollection TT' (nst ψ)
/-- A Borel null set which contains all fields for which a loop of `L0` is not simple. -/
def bad : Set HField := toMeasurable zeroLaw {ψ | ¬ Sm (L0 ψ)}
/-- **The nested loops of ψ** in the half-plane; always simple. -/
def L (ψ : HField) : LoopCollection := if ψ ∈ bad then ST3.emptyCollection else L0 ψ

theorem L_sm (ψ : HField) : Sm (L ψ) := by
  unfold L
  split_ifs with h
  · exact sm_empty
  · by_contra h'; exact h (subset_toMeasurable _ _ h')

theorem bdd : S43.BoundedDisk dWin := P201.bd_dWin

theorem ae_D {p : Fld dWin → Prop} (h : ∀ᵐ k ∂gffLaw dWin (fun _ => 0), p k) : ∀ᵐ ψ ∂zeroLaw, p (Dk ψ) := by
  rw [← P460.disk_law] at h
  exact ae_of_ae_map P460.measurable_pull.aemeasurable h

theorem nst_meas (h : S43.U6_1a) : Measurable nst :=
  (measurable_nestingCollectionReader_at h.1 bdd.2 0).comp P460.measurable_pull

theorem L0_meas (h : S43.U6_1a) : Measurable L0 := (ST3.mapCollection_continuous TT').measurable.comp (nst_meas h)

theorem nst_read (h : S43.U6_1a) : ∀ᵐ ψ ∂zeroLaw, S43.IsNestedReadout dWin 0 (Dk ψ) (nst ψ) ∧ (nst ψ).IsSimpleDisjoint :=
  ae_D (s43_ae_nestingCollectionReader h bdd 0)

theorem L_raw (h : S43.U6_1a) : ∀ᵐ ψ ∂zeroLaw, L ψ = L0 ψ := by
  have h1 : zeroLaw bad = 0 := by
    rw [bad, measure_toMeasurable, ← ae_iff]
    filter_upwards [nst_read h] with ψ hψ using (mapCollection_simple_disjoint TT' hψ.2).1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with ψ hψ using ite_eq_right hψ

theorem L_meas (h : S43.U6_1a) : Measurable L :=
  measurable_const.ite (measurableSet_toMeasurable _ _) (L0_meas h)

theorem L_sd (h : S43.U6_1a) : ∀ᵐ ψ ∂zeroLaw, (L ψ).IsSimpleDisjoint := by
  filter_upwards [nst_read h, L_raw h] with ψ hψ e
  rw [e]; exact mapCollection_simple_disjoint _ hψ.2

theorem loop_of_map {φ : Sph ≃ₜ Sph} {Γ : LoopCollection} (i : Occurrence (mapCollection φ Γ)) :
    ∃ j : Occurrence Γ, occurrenceLoop i = (occurrenceLoop j).map φ := by
  obtain ⟨e, he⟩ := mapCollection_spec φ Γ
  obtain ⟨j, rfl⟩ := e.surjective i
  exact ⟨j, he j⟩

theorem nst_in (h : S43.U6_1a) : ∀ᵐ ψ ∂zeroLaw, ∀ i : Occurrence (nst ψ), (occurrenceLoop i).trace ⊆ disc := by
  filter_upwards [nst_read h, ae_D (ae_childClosureInside h.1 bdd 0)] with ψ h1 h2 i
  obtain ⟨e, he⟩ := (s43_readout_iff.1 h1.1).1
  obtain ⟨⟨s, hs, ha⟩, rfl⟩ := e.surjective i
  rw [he]
  obtain ⟨n, t, rfl⟩ := List.exists_cons_of_ne_nil hs
  refine frontier_subset_closure.trans ((h2 t n ha).trans ?_)
  rw [← S10.onSphere_dWin]
  exact image_mono (node_domain_subset_root dWin 0 (Dk ψ) t)

theorem L_in (h : S43.U6_1a) : ∀ᵐ ψ ∂zeroLaw, ∀ i : Occurrence (L ψ), (occurrenceLoop i).trace ⊆ half := by
  filter_upwards [nst_in h, L_raw h] with ψ hψ e
  rw [e]
  intro i
  obtain ⟨j, hj⟩ := loop_of_map i
  rw [show (occurrenceLoop i).trace = _ from congrArg _ hj, loop_map_trace, ← T_disc]
  exact image_mono (hψ j)

theorem pull_eq {w : ℂ} (hw : w ∈ H) {Γ : LoopCollection} (hs : Γ.IsSimpleDisjoint)
    (hh : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ half) : pull w Γ = mapCollection (P612.diskChart w hw) Γ := by
  refine P612.loopsBy_unique (P612.rootChart w hw).injective.injOn (P612.pull_spec hw hs hh) ?_
  obtain ⟨e, he⟩ := mapCollection_spec (P612.diskChart w hw) Γ
  refine ⟨e.symm.trans ⟨fun i => ⟨i, subset_univ _⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective i
  have h1 : (e.symm (e j)) = j := e.symm_apply_apply j
  refine ⟨?_, ?_, ?_⟩
  · rw [he]; exact loop_map_simple _ (hs.1 _)
  · rw [he, loop_map_trace, ← P612.diskChart_half hw]; exact image_mono (hh _)
  · show (occurrenceLoop (e.symm (e j))).trace = _
    rw [h1, he, loop_map_trace]
    exact ((P612.diskChart w hw).symm_image_image _).symm

/-- The pulled field through a chart of the disk. -/
theorem read_eq (h : S43.U6_1a) {φ : Sph ≃ₜ Sph} (hφ : IsUniformization φ (onSphere dWin) (onSphere dWin)) :
    ∀ᵐ k ∂gffLaw dWin (fun _ => 0), nestingCollectionReader dWin 0 k =
      mapCollection φ (nestingCollectionReader dWin 0 (distPullback (conformal_localCoord hφ) k)) := by
  have hp : Measurable (distPullback (conformal_localCoord hφ) : Fld dWin → Fld dWin) := measurable_distPullback _
  have he : (gffLaw dWin (fun _ => 0)).map (distPullback (conformal_localCoord hφ)) = gffLaw dWin (fun _ => 0) :=
    gff_map_distPullback_const (LQGMetric.zbAdmissible_of_isBounded bdd.2) (LQGMetric.zbAdmissible_of_isBounded bdd.2) _ 0
  have h1 := s43_ae_nestingCollectionReader h bdd 0
  have h2 := h1
  rw [← he] at h2
  filter_upwards [h1, ae_of_ae_map hp.aemeasurable h2, s43_ae_node_conformalCompatible h bdd bdd φ hφ 0] with k k1 k2 k3
  exact s43_readout_unique k1.1 (conformal_readout φ hφ k3 k2.1)

theorem dp_law {a : ℝ} (ha : 0 < a) : zeroLaw.map (dp a) = zeroLaw := by
  have h := P467.const_dp 0 ha
  rwa [P467.const_law] at h

theorem dp_ae {a : ℝ} (ha : 0 < a) {p : HField → Prop} (h : ∀ᵐ ψ ∂zeroLaw, p ψ) : ∀ᵐ ψ ∂zeroLaw, p (dp a ψ) := by
  rw [← dp_law ha] at h
  exact ae_of_ae_map (P467.measurable_dpa ha).aemeasurable h

/-- **Covariance under a fixed dilation.** -/
theorem L_dil (h : S43.U6_1a) {a : ℝ} (ha : 0 < a) : ∀ᵐ ψ ∂zeroLaw, L ψ = big a (L (dp a ψ)) := by
  set φ : Sph ≃ₜ Sph := (TT'.trans (ds a)).trans TI with hφd
  have e0 : ∀ z : ℂ, ‖z‖ < 1 → ds a (TT' (pt z)) = pt ((a : ℂ) * toHalf z) := fun z hz => by
    rw [T_pt hz, ds_eq ha]; rfl
  have m0 : ∀ z : ℂ, ‖z‖ < 1 → (a : ℂ) * toHalf z ∈ H := fun z hz => mul_H ha (toHalf_mem hz)
  have e1 : ∀ z : ℂ, ‖z‖ < 1 → φ (pt z) = pt (((a : ℂ) * toHalf z - 2 * Complex.I) / ((a : ℂ) * toHalf z + 2 * Complex.I)) :=
    fun z hz => by show TI (ds a (TT' (pt z))) = _; rw [e0 z hz, TI_pt (m0 z hz)]
  have hd : ds a '' half = half := by
    rw [ds_eq ha]
    refine Subset.antisymm (gd_dil ha).maps.image_subset ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨pt (((a⁻¹ : ℝ) : ℂ) * z), ⟨_, mul_H (inv_pos.2 ha) hz, rfl⟩, ?_⟩
    show pt ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z)) = pt z
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]
  have hi : φ '' disc = disc := by
    show (fun x => TI (ds a (TT' x))) '' disc = disc
    rw [← image_image TI, ← image_image (ds a), T_disc, hd, TI_half]
  have hdT : DifferentiableOn ℂ toHalf (Metric.ball 0 1) := by
    refine P460.toHalf_onto.1.mono fun z hz => P88.mem_disk.2 (mem_ball_zero_iff.1 hz)
  have hu : IsUniformization φ (onSphere dWin) (onSphere dWin) := by
    refine unif hi ?_ e1
    refine ((hdT.const_mul _).sub_const _).div ((hdT.const_mul _).add_const _) fun z hz h0 => ?_
    have h1 : 0 < ((a : ℂ) * toHalf z).im := m0 z (mem_ball_zero_iff.1 hz)
    have h2 := congrArg Complex.im h0
    have h3 : (2 * Complex.I).im = 2 := by simp
    rw [Complex.add_im, h3, Complex.zero_im] at h2
    linarith
  filter_upwards [ae_D (read_eq h hu), L_raw h, dp_ae ha (L_raw h)] with ψ hψ r1 r2
  rw [r1, r2]
  have e2 : distPullback (conformal_localCoord hu) (Dk ψ) = Dk (dp a ψ) := by
    have hc := conformal_localCoord hu
    have hm := conf_mul_half ha
    have ht := P460.toHalf_onto
    rw [← pullAdd_zero_eq_distPullback]
    show pullAdd dWin _ _ (pullAdd dWin toHalf _ ψ) = pullAdd dWin toHalf _ (pullAdd hWin (mulChart a) _ ψ)
    rw [Lib.N4_6FieldCompose.pullAdd_comp ht.1 ht.2.injOn ht.2.mapsTo continuousOn_const hc.1 hc.2.injOn hc.2.mapsTo continuousOn_const,
      Lib.N4_6FieldCompose.pullAdd_comp hm.diff hm.inj hm.maps continuousOn_const ht.1 ht.2.injOn ht.2.mapsTo continuousOn_const]
    refine Lib.N21_2Fin.pullAdd_congr_window _ (fun z hz => ?_) fun z _ => by simp
    have hz' : ‖z‖ < 1 := P88.mem_disk.1 hz
    have h1 : φ (pt z) = pt (localCoord φ z) := by
      show φ (pt z) = pt (value (φ (pt z)))
      rw [e1 z hz']; rfl
    have h2 : ‖localCoord φ z‖ < 1 := P88.mem_disk.1 (hc.2.mapsTo hz)
    have h3 : TT' (φ (pt z)) = ds a (TT' (pt z)) := TI.symm_apply_apply _
    rw [h1, T_pt h2, e0 z hz'] at h3
    exact OnePoint.coe_injective h3
  have e3 : nst ψ = mapCollection φ (nst (dp a ψ)) := by unfold nst; rw [← e2]; exact hψ
  show mapCollection TT' (nst ψ) = mapCollection (ds a) (mapCollection TT' (nst (dp a ψ)))
  rw [e3, ← mapCollection_trans, ← mapCollection_trans]
  congr 1
  refine Homeomorph.ext fun x => ?_
  exact TI.symm_apply_apply _

theorem L_pull_eq (h : S43.U6_1a) {w : ℂ} (hw : w ∈ H) :
    ∀ᵐ ψ ∂zeroLaw, pull w (L ψ) = mapCollection (TT'.trans (P612.diskChart w hw)) (nst ψ) := by
  filter_upwards [L_sd h, L_in h, L_raw h] with ψ h1 h2 e
  rw [mapCollection_trans, pull_eq hw h1 h2, e]; rfl

theorem L_pull_meas (h : S43.U6_1a) {w : ℂ} (hw : w ∈ H) : AEMeasurable (fun ψ => pull w (L ψ)) zeroLaw :=
  ⟨_, (ST3.mapCollection_continuous _).measurable.comp (nst_meas h), L_pull_eq h hw⟩

/-- **The law in the chart of a mark.** -/
theorem L_pull (h : S43.U6_1a) {w : ℂ} (hw : w ∈ H) : zeroLaw.map (fun ψ => pull w (L ψ)) = nest := by
  set f : Sph ≃ₜ Sph := TT'.trans (P612.diskChart w hw) with hfd
  have h1 : ∀ᵐ ψ ∂zeroLaw, pull w (L ψ) = mapCollection f (nst ψ) := L_pull_eq h hw
  have hi : f '' disc = disc := by
    show (fun x => P612.diskChart w hw (TT' x)) '' disc = disc
    rw [← image_image (P612.diskChart w hw), T_disc, P612.diskChart_half hw]
  have hdT : DifferentiableOn ℂ toHalf (Metric.ball 0 1) :=
    P460.toHalf_onto.1.mono fun z hz => P88.mem_disk.2 (mem_ball_zero_iff.1 hz)
  have hu : IsUniformization f (onSphere dWin) (onSphere dWin) := by
    refine unif (g := fun z => P612.rootPhase w * Lib.N34_5FinDsk.mob w (toHalf z)) hi ?_ fun z hz => ?_
    · refine DifferentiableOn.const_mul ?_ _
      unfold Lib.N34_5FinDsk.mob
      refine (hdT.sub_const _).div (hdT.sub_const _) fun z hz h0 => ?_
      exact Lib.N34_5FinDsk.den_ne hw (le_of_lt (toHalf_mem (mem_ball_zero_iff.1 hz))) h0
    · show P612.diskChart w hw (TT' (pt z)) = _
      rw [T_pt hz]
      exact Lib.N34_5Fin.rmob_pt hw (P612.rootPhase_ne hw) (le_of_lt (toHalf_mem hz))
  have hN := P38.NestedDisk_of h
  have e0 : onSphere dWin = S43.disk 1 := by
    rw [S10.onSphere_dWin]
    show pt '' IGBlueprint.D = pt '' Metric.ball 0 1
    congr 1
  have h2 := s43_nestedDisk_conformal h dWin dWin bdd bdd f hu _ (s43DiskLaw_spec h bdd)
  rw [e0] at h2
  have h3 := s43_disk_law_unique h2 (P613.nest_spec hN)
  have mf := (ST3.mapCollection_continuous f).measurable
  have mr := measurable_nestingCollectionReader_at h.1 bdd.2 0
  rw [Measure.map_congr h1]
  show zeroLaw.map (mapCollection f ∘ (nestingCollectionReader dWin 0 ∘ Dk)) = _
  rw [← Measure.map_map mf (mr.comp P460.measurable_pull), ← Measure.map_map mr P460.measurable_pull, P460.disk_law]
  exact congrArg (fun ν : ProbabilityMeasure LoopCollection => (ν : Measure LoopCollection)) h3

end CriticalFK.P609
