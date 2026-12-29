import CriticalFK.P625Collar
import CriticalFK.P625Geometry
import CriticalFK.P104Cov

/-! P601: the subcritical length in the circular angle chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical Real
namespace CriticalFK.P601
open S49 S04 P603 P625 P88
attribute [local irreducible] chg

theorem below_edge_map {U V : Window} {I J : Set ℝ} {ψ : ℂ → ℂ} {g : ℝ → ℝ}
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (hJ : FlatEdge U J) {h : Fld U} (H : Sk03.EdgeGood γ J h)
    (hψ : EdgeChart ψ V U I J g) (hs : g '' I = J) :
    (edgeLen γ I (chg γ V ψ h)).map g =
      edgeLen γ J h := by
  obtain ⟨_, _, hG, hc⟩ := S03A4.edge_chart hγ hJ H hψ
  have hI := hψ.2.1.1
  have h0 := (P87.edgeLen_local (J := I) γ (chg γ V ψ h)).1
  have hg := S03A4.edge_cont hJ hψ
  have mg := aem_supported hI.measurableSet h0 hg
  apply Measure.ext
  intro B mB
  rw [Measure.map_apply_of_aemeasurable mg mB]
  calc
    _ = edgeLen γ I (chg γ V ψ h) (g ⁻¹' B ∩ I) :=
      (measure_inter_conull h0).symm
    _ = edgeLen γ J h (g '' (g ⁻¹' B ∩ I)) :=
      hc _ inter_subset_right (by
        have hm := (hg.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) hI.measurableSet) mB
        have he : g ⁻¹' B ∩ I = (I.piecewise g (fun _ => 0)) ⁻¹' B ∩ I := by
          ext x; by_cases hx : x ∈ I <;> simp [hx]
        rw [he]
        exact hm.inter hI.measurableSet)
    _ = edgeLen γ J h (B ∩ J) := by
      congr 1
      rw [image_preimage_inter, hs]
    _ = edgeLen γ J h B :=
      measure_inter_conull (P87.edgeLen_local γ h).1

theorem below_circle_map {U : Window} {I : Set ℝ} {f : ℂ → ℂ}
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (hI : FlatEdge U I) (hf : Conf f U dWin)
    (hc : ∀ x ∈ I, ContinuousWithinAt f (points U) (x : ℂ))
    (hb : ∀ x ∈ I, ‖f (x : ℂ)‖ = 1 ∧ f (x : ℂ) ≠ 1)
    (hs : (fun x : ℝ => f x) '' I = S04.boundaryCircle \ {1})
    {h : HField} (H : Sk03.EdgeGood γ univ h) :
    (edgeLen γ I (chg γ U (S04.uncayley ∘ f) h)).map
      (fun x : ℝ => f x) =
      (edgeLen γ univ h).map (fun x : ℝ => S04.cayley x) := by
  let g : ℝ → ℝ := fun x => (S04.uncayley (f x)).re
  have hψ := circle_edge hI hf hc hb
  have hg : g '' I = univ := by
    apply eq_univ_of_forall
    intro y
    have hy : S04.cayley (y : ℂ) ∈ S04.boundaryCircle \ {1} :=
      ⟨P88.cayley_real y, P88.cayley_ne_one y⟩
    rw [← hs] at hy
    obtain ⟨x, hx, he⟩ := hy
    refine ⟨x, hx, ?_⟩
    dsimp [g]
    change f (x : ℂ) = S04.cayley (y : ℂ) at he
    rw [he, P88.uncayley_cayley (by simp), Complex.ofReal_re]
  have hm := below_edge_map hγ (P88.flat_half isOpen_univ) H hψ hg
  rw [← hm]
  have hG := (S03A4.edge_chart hγ (P88.flat_half isOpen_univ) H hψ).2.2.1
  have mg := aem_supported hI.1.measurableSet (P87.edgeLen_local γ (chg γ U (S04.uncayley ∘ f) h)).1
    (S03A4.edge_cont (P88.flat_half isOpen_univ) hψ)
  rw [AEMeasurable.map_map_of_aemeasurable P88.measurable_circleMap.aemeasurable mg]
  apply Measure.map_congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (P87.edgeLen_local γ (chg γ U (S04.uncayley ∘ f) h)).1] with x hx
  have hx : x ∈ I := not_not.1 hx
  exact (congrArg S04.cayley (P223.unc_real (hb x hx).2 (hb x hx).1)).trans
    (P88.cayley_uncayley (hb x hx).2) |>.symm

theorem below_field_aligned {γ r : ℝ} {χ : ℂ → ℂ} (H : Collar r χ) (h : HField) :
    chg γ (slab r) E (chg γ (ringWin r) χ (chg γ pWin uncayley h)) =
      chg γ (slab r) (S04.uncayley ∘ aligned χ)
        (moved γ (rotation (χ (-1)) H.cut_norm) h) := by
  rw [chg_comp γ conf_unc_p H.conf,
    chg_comp γ (conf_unc_p.comp H.conf) (conf_angle r)]
  unfold moved
  rw [chg_comp γ (conf_act _) (conf_uncayley.comp H.aligned_conf)]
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

theorem below_circle_half {γ : ℝ} (hγ : S04.Subcritical γ) {h : HField}
    (H : P104.Fine γ h) : circleLen γ (chg γ pWin uncayley h) = P104.LM γ h := by
  let C : Collar 0 id := ⟨⟨le_refl _, zero_lt_one⟩, differentiableOn_id,
    continuousOn_id, injOn_id _, fun _ hz => hz, image_id _⟩
  let a := rotation (id (-1)) C.cut_norm
  let k := moved γ a h
  have hk : P104.Fine γ k := H.onto (P90.sub_mem hγ) (P104.act_onto a)
  let μ := edgeLen γ Jc (chg γ (slab 0) (uncayley ∘ aligned id) k)
  have he : μ.map (fun x : ℝ => aligned id x) =
      (edgeLen γ univ k).map (fun x : ℝ => cayley x) :=
    below_circle_map (P90.sub_mem hγ) (flat_slab zero_lt_one) C.aligned_conf
      (fun _ hx => C.aligned_cont hx) (fun _ hx => C.aligned_boundary hx)
      C.aligned_image hk.full.1.1
  have ma : Measurable (fun x : ℝ => aligned id x) := by
    unfold aligned
    exact ((continuous_E.comp Complex.continuous_ofReal).measurable).div_const _
  have mE : Measurable (fun x : ℝ => E x) :=
    (continuous_E.comp Complex.continuous_ofReal).measurable
  have he' : μ.map (fun x : ℝ => E x) =
      ((edgeLen γ univ k).map (fun x : ℝ => cayley x)).map (autMap a) := by
    rw [← he, Measure.map_map (measurable_autMap a) ma]
    congr 1
    funext x
    change E x = autMap (rotation (id (-1)) C.cut_norm) (aligned id x)
    rw [rotation_map]
    simp only [aligned, id_eq, div_neg, div_one, neg_neg, neg_mul, one_mul]
  have hfield := below_field_aligned C h (γ := γ)
  rw [chg_id] at hfield
  have hlen : circleLen γ (chg γ pWin uncayley h) = P104.cL γ • μ.map (fun x : ℝ => E x) := by
    unfold circleLen boundaryInitial boundaryBelow
    rw [ite_eq_right hγ.2.ne]
    change ENNReal.ofReal (boundaryScale γ) •
      (((ENNReal.ofReal (gap γ))⁻¹ • edgeLen γ Jc
        (chg γ (slab 0) E (chg γ pWin uncayley h))).map (fun x : ℝ => E x)) = _
    rw [hfield, Measure.map_smul _ mE.aemeasurable, smul_smul]
    rfl
  rw [hlen, he', ← Measure.map_smul _ (measurable_autMap a).aemeasurable]
  have hl : P104.cL γ • (edgeLen γ univ k).map (fun x : ℝ => cayley x) = P104.LM γ k := by
    rw [P104.LM_eq hγ hk, S34J1.rootLen_eq]
  rw [hl]
  exact P104.LM_cov hγ H a

#print axioms below_circle_half
end CriticalFK.P601
