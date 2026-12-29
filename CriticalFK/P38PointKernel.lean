import CriticalFK.P38ExpectedCell
import CriticalFK.P38PointBranch
import CriticalFK.P214Point

/-! The transition law along the branch containing one fixed point.
Only the conditional fresh-field law and the one-point mean identity are
used. No independence assertion for the labels of different cells occurs. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P38
open S10

def pointRest (R : (V : Window) → ℝ → Fld V → Prop)
    (U : Window) (z : ℂ) : Set (Layer × Fld U) :=
  {p | ∃ i, z ∈ points (cell U p.1 i) ∧
    R (cell U p.1 i) (p.1.label i) (restrictField (cell U p.1 i) p.2)}

theorem measurableSet_pointRest {R : (V : Window) → ℝ → Fld V → Prop}
    (hR : MeasurableLocalProperty R) (U : Window) (z : ℂ) :
    MeasurableSet (pointRest R U z) := by
  have he : pointRest R U z = ⋃ i, {p : Layer × Fld U |
      z ∈ points (cell U p.1 i) ∧
      R (cell U p.1 i) (p.1.label i) (restrictField (cell U p.1 i) p.2)} := by
    ext p
    simp only [pointRest, mem_ofPred_eq, mem_iUnion]
  rw [he]
  refine MeasurableSet.iUnion fun i => ?_
  have hc := (P202.measurable_cell i).comp (measurable_const.prodMk measurable_fst :
    Measurable fun p : Layer × Fld U => (U, p.1))
  have hl := (P202.measurable_label_apply i).comp
    (measurable_fst : Measurable (Prod.fst : Layer × Fld U → Layer))
  have hz := (hc.prodMk (measurable_const (a := z))) MoT.S05M2.meas_mem
  have hh := (hc.prodMk (hl.prodMk measurable_snd)) (hR U)
  convert hz.inter hh using 1
  ext p
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Function.comp_apply,
    P202.cell_le', true_and]

theorem measure_graph_fibre {U : Window} {μ : Measure (Fld U)} {F : Fld U → Layer}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hF : Measurable F) (hP : P = μ.map (fun k => (k, F k)))
    {E : Set (Layer × Fld U)} (hE : MeasurableSet E) :
    μ {k | (F k, k) ∈ E} = ∫⁻ x, P202.fibre U P x.2 (Prod.mk x.2 ⁻¹' E) ∂P := by
  have hh := lintegral_graph_fibre hF hP (measurable_const.indicator hE :
    Measurable (E.indicator (fun _ => (1 : ℝ≥0∞))))
  have he : (fun k => E.indicator (fun _ => (1 : ℝ≥0∞)) (F k, k)) =
      {k | (F k, k) ∈ E}.indicator (fun _ => 1) := by
    funext k
    simp only [indicator_apply, mem_ofPred_eq]
  have hm : MeasurableSet {k | (F k, k) ∈ E} := (hF.prodMk measurable_id) hE
  rw [he, lintegral_indicator_const hm, one_mul] at hh
  refine hh.trans (lintegral_congr fun x => ?_)
  have he' : (fun k => E.indicator (fun _ => (1 : ℝ≥0∞)) (x.2, k)) =
      (Prod.mk x.2 ⁻¹' E).indicator (fun _ => 1) := by
    funext k
    simp only [indicator_apply, mem_preimage]
  have hm' : MeasurableSet (Prod.mk x.2 ⁻¹' E) :=
    (measurable_const.prodMk measurable_id) hE
  rw [he', lintegral_indicator_const hm', one_mul]

/-- A fresh event in the cell of a fixed point has the average of its two
possible constant-boundary probabilities. -/
theorem pointRest_probability (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) {z : ℂ} (hz : z ∈ points U)
    {R : (V : Window) → ℝ → Fld V → Prop} (hR : MeasurableLocalProperty R)
    {p : ℝ → ℝ≥0∞}
    (hp : ∀ V : Window, P25.BoundedDisk V → z ∈ points V → ∀ d : ℝ,
      (gffLaw V (fun _ => d)) {k | R V d k} = p d) :
    (gffLaw U (fun _ => c)) {k | (rootLayer U c k, k) ∈ pointRest R U z} =
      (1 / 2) * p (c - 2 * heightGap) + (1 / 2) * p (c + 2 * heightGap) := by
  let P := (gffLaw U (fun _ => c)).map (fun k => (k, rootLayer U c k))
  have hP := (rootLayer_map hF hU c).2
  have : IsProbabilityMeasure P := hP.1
  have hUa := P202.admissible_of_dirichlet (Or.inl hU)
  have hne := P202.ne_univ_of_dirichlet (Or.inl hU)
  have hg : 0 < 2 * heightGap := by unfold heightGap; positivity
  have h0 : ∀ᵐ x ∂P, z ∉ x.2.trace :=
    measure_eq_zero_iff_ae_notMem.1 (P214.trace_null hUa hne hP hz)
  obtain ⟨hplus, hminus⟩ := P214.half_half hg hUa hne hP hz
  let A : Set (Fld U × Layer) := {x | layerMean U x.2 z = c - 2 * heightGap}
  let B : Set (Fld U × Layer) := {x | layerMean U x.2 z = c + 2 * heightGap}
  have hm : Measurable fun x : Fld U × Layer => layerMean U x.2 z :=
    (P214.measurable_mean_at U z).comp measurable_snd
  have hA : MeasurableSet A := hm (measurableSet_singleton _)
  have hB : MeasurableSet B := hm (measurableSet_singleton _)
  have he : ∀ᵐ x ∂P, P202.fibre U P x.2 (Prod.mk x.2 ⁻¹' pointRest R U z) =
      A.indicator (fun _ => p (c - 2 * heightGap)) x +
        B.indicator (fun _ => p (c + 2 * heightGap)) x := by
    filter_upwards [h0, hP.2.2.1, P202.fibre_cell hUa hP] with x hx hv hf
    obtain ⟨i, hi⟩ := P202.exists_cell (V := U) (A := x.2) ⟨hz, hx⟩
    have hI := P202.index_of_mem hi
    have hV := boundedDisk_cell hU hv.1 hv.2.2.1 hI
    have hset : Prod.mk x.2 ⁻¹' pointRest R U z =
        restrictField (cell U x.2 i) ⁻¹' {k | R (cell U x.2 i) (x.2.label i) k} := by
      ext k
      constructor
      · rintro ⟨j, hj, hk⟩
        obtain rfl := P202.cell_unique hj hi
        exact hk
      · exact fun hk => ⟨i, hi, hk⟩
    rw [hset, ← Measure.map_apply (Lib.N2_3R.measurable_restrictField (P202.cell_le' U x.2 i))
      (localProperty_at hR _ _), hf i hI, hp _ hV hi]
    have hy := P202.layerMean_of_mem hi
    rcases hv.2.2.2 i hI with hl | hl
    · have hxA : x ∈ A := hy.trans hl
      have hxB : x ∉ B := by
        intro hb
        have hb' : layerMean U x.2 z = c + 2 * heightGap := hb
        rw [hy, hl] at hb'
        linarith
      rw [indicator_of_mem hxA, indicator_of_notMem hxB, add_zero, hl]
    · have hxB : x ∈ B := hy.trans hl
      have hxA : x ∉ A := by
        intro ha
        have ha' : layerMean U x.2 z = c - 2 * heightGap := ha
        rw [hy, hl] at ha'
        linarith
      rw [indicator_of_mem hxB, indicator_of_notMem hxA, zero_add, hl]
  rw [measure_graph_fibre (measurable_rootLayer hF U c) (P := P) rfl
    (measurableSet_pointRest hR U z), lintegral_congr_ae he,
    lintegral_add_left (measurable_const.indicator hA),
    lintegral_indicator_const hA, lintegral_indicator_const hB, hminus, hplus]
  ac_rfl

#print axioms pointRest_probability

end CriticalFK.P38
