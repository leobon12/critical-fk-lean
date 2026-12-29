import CriticalFK.P163Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Continuous observations supported on compact positive prefixes. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08

@[instance_reducible] def vectorMetric : PseudoMetricSpace VectorPath :=
  PseudoEMetricSpace.toPseudoMetricSpace
    (fun x y => ne_top_of_le_ne_top ENNReal.one_ne_top
      (GMCTilings.CadlagPath.edist_le_one x y))
attribute [local instance] vectorMetric

lemma compact_of_values {p : VectorPath} {h : ℝ≥0} {δ M : ℝ}
    (hb : ∀ t ≤ h, ∀ i : Fin 2, p t i ∈ Icc δ M) : CompactSurvival h δ M p := by
  intro t ht i
  refine ⟨(hb t ht i).1, (hb t ht i).2, fun h0 => ?_⟩
  have := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have hf := p.cadlag.continuous_comp (PiLp.continuous_apply 2 _ i)
  apply isClosed_Icc.mem_of_tendsto (hf.tendsto_nhdsLT_leftLim t)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hb s (hs.le.trans ht) i

lemma compact_interior {p : VectorPath} {h H : ℝ≥0} {δ M a : ℝ}
    (hh : h < H) (ha : 0 < a)
    (hb : ∀ t ≤ H, ∀ i : Fin 2, p t i ∈ Icc (δ + a) (M - a)) :
    p ∈ interior {q | CompactSurvival h δ M q} := by
  apply mem_interior_iff_mem_nhds.mpr
  have hX : Tendsto (id : VectorPath → VectorPath) (𝓝 p) (𝓝 p) := tendsto_id
  have he : 0 < min (a / 2) (((H : ℝ) - h) / 2) := by
    have : (h : ℝ) < H := by exact_mod_cast hh
    positivity
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp hX _ he H]
    with n hn
  obtain ⟨l, hl, hx⟩ := hn
  apply compact_of_values
  intro t ht i
  have hlt : l.symm t ≤ H := by
    have hu := (abs_le.mp (hl (l.symm t))).1
    rw [l.apply_symm_apply] at hu
    have ht' : (t : ℝ) ≤ h := by exact_mod_cast ht
    have hh' : (h : ℝ) < H := by exact_mod_cast hh
    have hm := min_le_right (a / 2) (((H : ℝ) - h) / 2)
    rw [← NNReal.coe_le_coe]
    linarith
  have hd := (PiLp.dist_apply_le (n (l (l.symm t))) (p (l.symm t)) i).trans
    (hx (l.symm t) hlt)
  rw [l.apply_symm_apply, Real.dist_eq, abs_le] at hd
  have hm := min_le_left (a / 2) (((H : ℝ) - h) / 2)
  have hb' := hb (l.symm t) hlt i
  constructor <;> linarith [hb'.1, hb'.2]

def boxBump (h : ℝ≥0) (δ M : ℝ) (p : VectorPath) : ℝ :=
  min 1 (Metric.infDist p (interior {q | CompactSurvival h δ M q})ᶜ)

lemma continuous_boxBump (h : ℝ≥0) (δ M : ℝ) : Continuous (boxBump h δ M) :=
  continuous_const.min (Metric.continuous_infDist_pt _)

lemma boxBump_mem (h : ℝ≥0) (δ M : ℝ) (p : VectorPath) :
    boxBump h δ M p ∈ Icc 0 1 :=
  ⟨le_min zero_le_one Metric.infDist_nonneg, min_le_left _ _⟩

lemma boxBump_eq_zero {h : ℝ≥0} {δ M : ℝ} {p : VectorPath}
    (hp : ¬ CompactSurvival h δ M p) : boxBump h δ M p = 0 := by
  have hmem : p ∈ (interior {q | CompactSurvival h δ M q})ᶜ :=
    fun h => hp (interior_subset h)
  simp [boxBump, Metric.infDist_zero_of_mem hmem]

lemma boxBump_pos {h : ℝ≥0} {δ M : ℝ} {p : VectorPath} (hδ : 0 < δ)
    (hp : p ∈ interior {q | CompactSurvival h δ M q}) : 0 < boxBump h δ M p := by
  have hn : (interior {q | CompactSurvival h δ M q})ᶜ.Nonempty := by
    refine ⟨GMCTilings.stepPath 1 (fun _ => 0), fun hx => ?_⟩
    have he := (interior_subset hx) 0 zero_le 0
    have : ¬ δ ≤ (GMCTilings.stepPath 1 (fun _ => 0) : VectorPath) 0 0 := by
      simpa [GMCTilings.stepPath, GMCTilings.stepFun] using not_le.mpr hδ
    exact this he.1
  exact lt_min zero_lt_one
    ((isOpen_interior.isClosed_compl.notMem_iff_infDist_pos hn).mp (by simpa using hp))

#print axioms compact_interior
#print axioms boxBump_pos
end CriticalFK.P163
