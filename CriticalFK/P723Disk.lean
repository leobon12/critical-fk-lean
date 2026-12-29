import CriticalFK.P723Contact
import CriticalFK.P723Length
import CriticalFK.P723Scale

/-! P723 (5): the conditional comparison under a rotation of the disk, and from a large
disk to the punctured plane. The outside chart changes by a collar map; the
length at its cut is controlled by outside regularity for all roots. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P723
open S49 ST3 P626

variable {c : ℂ} {L : Loop}

theorem aem_circle {r : ℝ} (h : Fld (ringWin r)) {f : ℂ → ℂ}
    (hf : ContinuousOn f S04.boundaryCircle) : AEMeasurable f (circleLen 2 h) :=
  P625.aem_supported P88.meas_circle (P625.length_supported h) hf

theorem map_unscale (hc : c ≠ 0) {r : ℝ} (h : Fld (ringWin r)) {f : ℂ → ℂ}
    (hf : ContinuousOn f S04.boundaryCircle) :
    ((circleLen 2 h).map fun z => c * f z).map (fun z => c⁻¹ * z) = (circleLen 2 h).map f := by
  have hm : AEMeasurable (fun z => c * f z) (circleLen 2 h) := (aem_circle h hf).const_mul c
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm]
  congr 1
  funext z
  exact inv_mul_cancel_left₀ hc _

theorem diskContacts_rot (h1 : ‖c‖ = 1) (hc : c ≠ 0) (hs : L.IsSimple)
    (hsub : L.trace ⊆ pt '' points pWin) {h : PField}
    (H : DiskContacts h (L.map (mulS c hc))) :
    DiskContacts (chg 2 pWin (fun z => c * z) h) L := by
  intro p r a b ha hb n hn hreg hgood
  have hp := pole_of_sub hsub
  have hm := P612.rotation_conf h1
  have ca : Conf a (ringWin (radius n)) pWin := ringChart_conf_collar ha inter_subset_left hn
  have cb : Conf b pWin pWin := ringChart_conf hb (disk_inside_subset hs hsub)
  have ha' := ringChart_mul ha hc
  have hb' := ringChart_mul hb hc
  rw [← mul_outside_disk (hc := hc) h1 hs hp, ← flat_mul (hc := hc), ← mul_trace] at ha'
  rw [← mul_inside (hc := hc) hs hp, ← flat_mul (hc := hc), ← mul_trace] at hb'
  rw [chg_comp 2 hm cb] at hreg ⊢
  rw [chg_comp 2 hm ca] at hgood ⊢
  have hh := contact_map (H _ r _ _ ha' hb' n hn hreg hgood)
    (f := fun z => c⁻¹ * z) (g := fun z => c * z) (by fun_prop) (by fun_prop)
    (fun z => mul_inv_cancel_left₀ hc z)
  rwa [map_unscale hc _ (hb.cont.mono subset_union_right),
    map_unscale hc _ (ha.cont.mono subset_union_right)] at hh

theorem ringChart_root {U K : Set ℂ} {p ρ : ℂ} {a : ℂ → ℂ} (ha : RingChart 0 U K p a)
    (hρ : ‖ρ‖ = 1) : RingChart 0 U K (a ρ) (fun z => a (ρ * z)) := by
  have hρ0 : ρ ≠ 0 := norm_ne_zero_iff.1 (by rw [hρ]; norm_num)
  have e1 : (fun z => ρ * z) '' ring 0 = ring 0 := by
    have := mul_points hρ hρ0
    rwa [P625.points_ring] at this
  have e2 : (fun z => ρ * z) '' S04.boundaryCircle = S04.boundaryCircle := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      change ‖ρ * w‖ = 1
      rw [norm_mul, hρ, one_mul]; exact hw
    · intro hz
      refine ⟨ρ⁻¹ * z, ?_, mul_inv_cancel_left₀ hρ0 z⟩
      change ‖ρ⁻¹ * z‖ = 1
      rw [norm_mul, norm_inv, hρ, inv_one, one_mul]; exact hz
  have hm : MapsTo (fun z => ρ * z) (ring 0 ∪ S04.boundaryCircle) (ring 0 ∪ S04.boundaryCircle) := by
    rw [mapsTo_iff_image_subset, image_union, e1, e2]
  exact
    { radius := ha.radius
      hol := ha.hol.comp (differentiable_id.const_mul ρ).differentiableOn
        (mapsTo_iff_image_subset.2 e1.subset)
      cont := ha.cont.comp (by fun_prop) hm
      inj := ha.inj.comp (mul_right_injective₀ hρ0).injOn hm
      image := by
        change (a ∘ fun z => ρ * z) '' _ = _
        rw [image_comp, e1, ha.image]
      edge := by
        change (a ∘ fun z => ρ * z) '' _ = _
        rw [image_comp, e2, ha.edge]
      root := by rw [mul_one] }

theorem exists_radius {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : ∃ n, r ≤ radius n := by
  obtain ⟨q, hq, hq1⟩ := exists_rat_btwn h1
  obtain ⟨n, hn⟩ := radius_surj q (by exact_mod_cast h0.trans hq.le) (by exact_mod_cast hq1)
  exact ⟨n, hn ▸ hq.le⟩

/-- **From a disk to the plane.** -/
theorem plane_of_disk (hc : c ≠ 0) (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) (hsub : (L.map (mulS c hc)).trace ⊆ pt '' points pWin)
    {h : Fld deletedPlane} (ho : PlaneOuterRegular h L)
    (H : DiskContacts (chg 2 pWin (fun z => c⁻¹ * z) h) (L.map (mulS c hc))) :
    PlaneContacts h L := by
  intro p a b ha hb hreg _
  have hci := inv_ne_zero hc
  have hm : Conf (fun z => c⁻¹ * z) pWin deletedPlane := conf_mul hci fun z hz => by
    rw [points_deleted]
    exact mul_ne_zero hci (P603.p_ne hz)
  have hs' := mul_simple (hc := hc) hs
  have h0' := mul_around (hc := hc) hs hp h0
  have hb' := ringChart_mul hb hc
  rw [← mul_inside (hc := hc) hs hp, ← flat_mul (hc := hc), ← mul_trace] at hb'
  have hpL : c * p ∈ flat (L.map (mulS c hc)).trace := by
    rw [← hb'.edge, ← hb'.root]
    exact mem_image_of_mem _ (show ‖(1 : ℂ)‖ = 1 from norm_one)
  obtain ⟨q, a', -, ha', -, -⟩ := disk_charts hs' hsub h0' hpL
  -- the ring chart in the coordinates of the plane
  have ha1 := ringChart_mul ha' hci
  rw [inv_mul_cancel_left₀ hc, mul_trace, flat_mul, image_image] at ha1
  simp only [inv_mul_cancel_left₀ hc, image_id'] at ha1
  have hUV : (fun z => c⁻¹ * z) '' outside pWin (L.map (mulS c hc)) ⊆ outside deletedPlane L := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ outside deletedPlane (L.map (mulS c hc)) :=
      ⟨by rw [points_deleted]; exact P603.p_ne hz.1, hz.2⟩
    rw [mul_outside_plane hs hp] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    simpa only [inv_mul_cancel_left₀ hc] using hw
  set S := ring 0 ∪ S04.boundaryCircle
  set χ := Function.invFunOn a S ∘ fun z => c⁻¹ * a' z
  have hχ : P613.Collar ‖q‖ χ :=
    (chart_collar ha1 ha hUV (P613.inverse_edge_sphere hs hp h0 ha).2).1
  have hχa : ∀ z ∈ ring ‖q‖ ∪ S04.boundaryCircle, a (χ z) = c⁻¹ * a' z := by
    intro z hz
    apply Function.invFunOn_eq
    change c⁻¹ * a' z ∈ a '' S
    rcases hz with hz | hz
    · refine image_mono subset_union_left ?_
      rw [ha.image]
      exact hUV (ha1.image ▸ mem_image_of_mem _ hz)
    · refine image_mono subset_union_right ?_
      rw [ha.edge, ← ha1.edge]
      exact mem_image_of_mem _ hz
  have hedge : χ '' S04.boundaryCircle = S04.boundaryCircle := by
    refine (mapsTo_iff_image_subset.1 hχ.edge).antisymm fun u hu => ?_
    have hau : a u ∈ flat L.trace := ha.edge ▸ mem_image_of_mem a hu
    rw [← ha1.edge] at hau
    obtain ⟨w, hw, he⟩ := hau
    refine ⟨w, hw, ha.inj (Or.inr (hχ.edge hw)) (Or.inr hu) ?_⟩
    rw [hχa w (Or.inr hw)]; exact he
  obtain ⟨n, hn⟩ := exists_radius ha'.radius.1 ha'.radius.2
  have hsubr : ring (radius n) ⊆ ring ‖q‖ := fun z hz => ⟨hn.trans_lt hz.1, hz.2⟩
  have hsubs := union_subset_union_left S04.boundaryCircle hsubr
  have hχn : P613.Collar (radius n) χ := ⟨radius_mem n, hχ.hol.mono hsubr, hχ.cont.mono hsubs,
    hχ.inj.mono hsubs, hχ.maps.mono_left hsubr, hχ.edge, hχ.root⟩
  have ca : Conf a pWin deletedPlane := ringChart_conf ha inter_subset_left
  have cb : Conf b pWin deletedPlane := ringChart_conf hb (inner_subset_deleted L)
  set k := chg 2 pWin a h
  have hk (ρ : ℂ) (hρ : ‖ρ‖ = 1) : RegularLength (chg 2 pWin (fun z => ρ * z) k) := by
    rw [chg_comp 2 ca (P612.rotation_conf hρ)]
    exact ho _ _ (ringChart_root ha hρ)
  have hgood := collar_good hχn (hk 1 (by simp)).1 (hk (-1) (by simp)).1
  have hlen := collar_length hχn hedge (hk 1 (by simp)) (hk (-1) (by simp))
  -- the fields in the charts of the disk
  have cb' : Conf (fun z => c * b z) pWin pWin := ringChart_conf hb' (disk_inside_subset hs' hsub)
  have ca' : Conf a' (ringWin (radius n)) pWin := ringChart_conf_collar ha' inter_subset_left hn
  have e1 : chg 2 pWin (fun z => c * b z) (chg 2 pWin (fun z => c⁻¹ * z) h) = chg 2 pWin b h := by
    rw [chg_comp 2 hm cb']
    exact S03S2.chg_congr' 2 (fun z _ => inv_mul_cancel_left₀ hc _) h
  have e2 : chg 2 (ringWin (radius n)) a' (chg 2 pWin (fun z => c⁻¹ * z) h) =
      chg 2 (ringWin (radius n)) χ k := by
    rw [chg_comp 2 hm ca', chg_comp 2 ca (collar_conf hχn)]
    refine S03S2.chg_congr' 2 (fun z hz => ?_) h
    rw [P625.points_ring] at hz
    exact (hχa z (Or.inl (hsubr hz))).symm
  have hh := H (c * p) ‖q‖ a' _ ha' hb' n hn (by rw [e1]; exact hreg) (by rw [e2]; exact hgood)
  rw [e1, e2] at hh
  have hh := contact_map hh (f := fun z => c⁻¹ * z) (g := fun z => c * z) (by fun_prop)
    (by fun_prop) (fun z => mul_inv_cancel_left₀ hc z)
  rw [map_unscale hc _ (hb.cont.mono subset_union_right)] at hh
  have e3 : ((circleLen 2 (chg 2 (ringWin (radius n)) χ k)).map a').map (fun z => c⁻¹ * z) =
      (circleLen 2 k).map a := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (aem_circle _ (ha'.cont.mono subset_union_right)), ← hlen,
      AEMeasurable.map_map_of_aemeasurable
        (by rw [hlen]; exact aem_circle _ (ha.cont.mono subset_union_right))
        (aem_circle _ (hχ.cont.mono subset_union_right))]
    refine Measure.map_congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (P625.length_supported
      (chg 2 (ringWin (radius n)) χ k))] with z hz
    exact (hχa z (Or.inr (not_not.1 hz))).symm
  rwa [e3] at hh

end CriticalFK.P723
#print axioms CriticalFK.P723.diskContacts_rot
#print axioms CriticalFK.P723.plane_of_disk
