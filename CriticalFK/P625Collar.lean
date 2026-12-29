import CriticalFK.P625Flat
import CriticalFK.P625Geometry
import CriticalFK.P468State

/-! P625: covariance in every conformal collar of a disk with a good critical field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical Real
namespace CriticalFK.P625
open S49 P603 P88 P468

/-- Read a half-plane field on the punctured disk. -/
def diskP (h : HField) : PField := chg 2 pWin S04.uncayley h

theorem conf_unc_p : Conf S04.uncayley pWin hWin :=
  S03S2.conf_mono conf_uncayley P603.p_le_d

theorem length_supported {r : ℝ} (h : Fld (ringWin r)) :
    circleLen 2 h S04.boundaryCircleᶜ = 0 := by
  change (ENNReal.ofReal (S04.boundaryScale 2) •
    (S04.boundaryInitial 2 Jc (chg 2 (slab r) E h)).map (fun x : ℝ => E x)) _ = 0
  have mE : Measurable (fun x : ℝ => E x) :=
    (continuous_E.comp Complex.continuous_ofReal).measurable
  rw [Measure.smul_apply, Measure.map_apply mE P88.meas_circle.compl]
  have he : (fun x : ℝ => E x) ⁻¹' S04.boundaryCircleᶜ = ∅ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    exact norm_Er x
  change ENNReal.ofReal (S04.boundaryScale 2) •
    (S04.boundaryInitial 2 Jc (chg 2 (slab r) E h)) ((fun x : ℝ => E x) ⁻¹' S04.boundaryCircleᶜ) = 0
  rw [he, measure_empty, smul_zero]

theorem Collar.length_aem {r : ℝ} {χ : ℂ → ℂ} (H : Collar r χ)
    (h : Fld (ringWin r)) : AEMeasurable χ (circleLen 2 h) :=
  aem_supported P88.meas_circle (length_supported h) (H.cont.mono subset_union_right)

theorem Collar.field_aligned {r : ℝ} {χ : ℂ → ℂ} (H : Collar r χ) (h : HField) :
    chg 2 (slab r) E (chg 2 (ringWin r) χ (diskP h)) =
      chg 2 (slab r) (S04.uncayley ∘ aligned χ)
        (moved 2 (rotation (χ (-1)) H.cut_norm) h) := by
  rw [diskP, chg_comp 2 conf_unc_p H.conf,
    chg_comp 2 (conf_unc_p.comp H.conf) (conf_angle r)]
  unfold moved
  rw [chg_comp 2 (conf_act _) (conf_uncayley.comp H.aligned_conf)]
  apply S03S2.chg_congr'
  intro z hz
  change S04.uncayley (χ (E z)) =
    S04.uncayley (S04.autMap (rotation (χ (-1)) H.cut_norm)
      (S04.cayley (S04.uncayley (aligned χ z))))
  rw [cayley_uncayley (ne_one_of (mem_disk.1 (H.aligned_conf.maps hz))), rotation_map]
  congr 1
  unfold aligned
  have hn : χ (-1) ≠ 0 := norm_ne_zero_iff.1 (by rw [H.cut_norm]; norm_num)
  exact (mul_div_cancel₀ (χ (E z)) hn).symm.trans (by ring)

/-- Push a collar's length all the way into the original disk coordinates. -/
theorem Collar.length_map {r : ℝ} {χ : ℂ → ℂ} (H : Collar r χ)
    {h : HField} (hh : CriticalBoundaryFull2 h) :
    (circleLen 2 (chg 2 (ringWin r) χ (diskP h))).map χ = criticalLM h := by
  let a := rotation (χ (-1)) H.cut_norm
  let k := moved 2 a h
  have hk : CriticalBoundaryFull2 k := critical_boundary_full_moved hh a
  let μ := S04.boundaryCritical (slab r) Jc
    (chg 2 (slab r) (S04.uncayley ∘ aligned χ) k)
  have he : μ.map (fun x : ℝ => aligned χ x) =
      (S04.boundaryCritical hWin univ k).map (fun x : ℝ => S04.cayley x) :=
    circle_map (flat_slab H.radius.2) H.aligned_conf
      (fun _ hx => H.aligned_cont hx) (fun _ hx => H.aligned_boundary hx)
      H.aligned_image hk.1.1
  have hg := (P291.cg_chart (flat_half isOpen_univ) hk.1.1
    (circle_edge (flat_slab H.radius.2) H.aligned_conf
      (fun _ hx => H.aligned_cont hx) (fun _ hx => H.aligned_boundary hx))).1
  have mg : AEMeasurable (fun x : ℝ => aligned χ x) μ := by
    have hc : ContinuousOn (fun x : ℝ => aligned χ x) Jc := by
      have hχ := H.cont.mono subset_union_right
      have hE : ContinuousOn (fun x : ℝ => E x) Jc :=
        (continuous_E.comp Complex.continuous_ofReal).continuousOn
      exact (hχ.comp hE (fun x _ => norm_Er x)).div_const _
    exact aem_supported isOpen_Ioo.measurableSet (hg.spec isOpen_Ioo).1 hc
  have mE : Measurable (fun x : ℝ => E x) :=
    (continuous_E.comp Complex.continuous_ofReal).measurable
  have hlen : circleLen 2 (chg 2 (ringWin r) χ (diskP h)) =
      ENNReal.ofReal (S04.boundaryScale 2) • μ.map (fun x : ℝ => E x) := by
    unfold circleLen S04.boundaryInitial
    rw [ite_eq_left rfl]
    change ENNReal.ofReal (S04.boundaryScale 2) •
      (S04.boundaryCritical (slab r) Jc (chg 2 (slab r) E
        (chg 2 (ringWin r) χ (diskP h)))).map (fun x : ℝ => E x) = _
    rw [H.field_aligned]
  have he' : μ.map (fun x : ℝ => χ (E x)) =
      ((S04.boundaryCritical hWin univ k).map (fun x : ℝ => S04.cayley x)).map
        (S04.autMap a) := by
    rw [← he, AEMeasurable.map_map_of_aemeasurable (measurable_autMap a).aemeasurable mg]
    congr 1
    funext x
    change χ (E x) = S04.autMap a (aligned χ x)
    rw [rotation_map]
    unfold aligned
    have hn : χ (-1) ≠ 0 := norm_ne_zero_iff.1 (by rw [H.cut_norm]; norm_num)
    field_simp
  have mχ : AEMeasurable χ (μ.map (fun x : ℝ => E x)) :=
    aem_supported P88.meas_circle (by
      rw [Measure.map_apply mE P88.meas_circle.compl]
      have h0 : (fun x : ℝ => E x) ⁻¹' S04.boundaryCircleᶜ = ∅ := by
        ext x; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
        exact norm_Er x
      rw [h0, measure_empty]) (H.cont.mono subset_union_right)
  calc
    _ = ENNReal.ofReal (S04.boundaryScale 2) • μ.map (fun x : ℝ => χ (E x)) := by
      rw [hlen, Measure.map_smul _ mχ]
      congr 1
      exact AEMeasurable.map_map_of_aemeasurable mχ mE.aemeasurable
    _ = (criticalLM k).map (S04.autMap a) := by
      rw [he']
      unfold criticalLM S04.halfLength S04.boundaryInitial
      rw [ite_eq_left rfl, critical_boundary_puncture hk.1,
        Measure.map_smul, Measure.map_smul]
      all_goals first | exact (measurable_autMap a).aemeasurable | exact measurable_circleMap.aemeasurable
    _ = criticalLM h := critical_LM_cov hh a

/-- Every conformal collar is valid on the same deterministic event. -/
theorem charted_diskP {h : HField} (H : CriticalBoundaryFull2 h) : Charted (diskP h) := by
  have Hid : Collar 0 id := ⟨⟨le_refl _, zero_lt_one⟩, differentiableOn_id,
    continuousOn_id, injOn_id _, fun _ hz => hz, image_id _⟩
  have he := Hid.length_map H
  have hid : chg 2 (ringWin 0) id (diskP h) = diskP h := chg_id _ _
  rw [hid, Measure.map_id] at he
  intro r χ hr hr1 hd hc hi hm hb
  exact (Collar.length_map ⟨⟨hr, hr1⟩, hd, hc, hi,
    fun z hz => hm (mem_image_of_mem χ hz), hb⟩ H).trans he.symm

#print axioms charted_diskP
end CriticalFK.P625
