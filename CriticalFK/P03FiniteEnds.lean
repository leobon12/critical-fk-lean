import CriticalFK.P03Compactification
import CriticalFK.P03PathPieces
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
open Set Filter Topology UniformSpace
open scoped ENNReal
open LQGMetric.MetricGeometry
namespace CriticalFK.P03

/-- Finite missing sets and the length property already give the lower exit
estimate. Only the upper diameter estimate is an extra extension hypothesis. -/
theorem separatedEnds_of_finite_complement {Y S : Type*}
    [MetricSpace Y] [MetricSpace S] [CompactSpace S]
    (j : Y → S) (hj : Topology.IsEmbedding j)
    (hF : (range j)ᶜ.Finite) (hY : IsLengthSpace Y) : SeparatedEnds j := by
  intro p q hpq
  let F : Set S := (range j)ᶜ \ {p}
  have hFc : IsClosed F := (hF.subset sdiff_subset).isClosed
  have hpF : p ∈ Fᶜ := by simp [F]
  obtain ⟨s, hs, hsF⟩ := Metric.mem_nhds_iff.1 (hFc.isOpen_compl.mem_nhds hpF)
  let r : ℝ := min (s / 3) (dist p q / 4)
  have hd : 0 < dist p q := dist_pos.mpr hpq
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrs : 2 * r < s := by have := min_le_left (s / 3) (dist p q / 4); dsimp [r]; linarith
  have hrq : 2 * r < dist q p := by
    have := min_le_right (s / 3) (dist p q / 4)
    rw [dist_comm q p]; dsimp [r]; linarith
  have sphere_in (t : ℝ) (ht : 0 < t) (hts : t < s) : Metric.sphere p t ⊆ range j := by
    intro w hw
    have hws : w ∈ Metric.ball p s := by
      rw [Metric.mem_ball, Metric.mem_sphere.1 hw]; exact hts
    have hwF := hsF hws
    by_contra hwr
    apply hwF
    refine ⟨hwr, ?_⟩
    intro hwp
    have : dist w p = 0 := by simpa using congrArg (fun v => dist v p) hwp
    linarith [Metric.mem_sphere.1 hw]
  let K₁ : Set Y := j ⁻¹' Metric.sphere p r
  let K₂ : Set Y := j ⁻¹' Metric.sphere p (2 * r)
  have hK₁ : IsCompact K₁ := hj.isInducing.isCompact_preimage'
    Metric.isClosed_sphere.isCompact (sphere_in r hr (by linarith))
  have hK₂ : IsCompact K₂ := hj.isInducing.isCompact_preimage'
    Metric.isClosed_sphere.isCompact (sphere_in (2 * r) (by positivity) hrs)
  have hdis : Disjoint K₁ K₂ := by
    rw [disjoint_left]
    intro w hw₁ hw₂
    have h1 := Metric.mem_sphere.1 hw₁
    have h2 := Metric.mem_sphere.1 hw₂
    linarith
  obtain ⟨c, hc, hcsep⟩ := Metric.exists_pos_forall_lt_edist hK₁ hK₂.isClosed hdis
  refine ⟨Metric.ball p r, Metric.ball_mem_nhds p hr,
    (Metric.closedBall p (2 * r))ᶜ,
    Metric.isClosed_closedBall.isOpen_compl.mem_nhds (by simpa using hrq), c, hc, ?_⟩
  intro x y hx hy
  have hx' := Metric.mem_ball.1 hx
  have hy' : 2 * r < dist (j y) p := by simpa only [mem_compl_iff, Metric.mem_closedBall, not_le] using hy
  have hlen (γ : Path x y) : (c : ℝ≥0∞) ≤ pathLength γ := by
    let f : ℝ → ℝ := fun t => dist (j (γ.extend t)) p
    have hfc : Continuous f := (hj.continuous.comp γ.continuous_extend).dist continuous_const
    have hf0 : f 0 < r := by simpa [f] using hx'
    have hf1 : 2 * r < f 1 := by simpa [f] using hy'
    obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc zero_le_one hfc.continuousOn
      (show r ∈ Icc (f 0) (f 1) by constructor <;> linarith)
    obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc zero_le_one hfc.continuousOn
      (show 2 * r ∈ Icc (f 0) (f 1) by constructor <;> linarith)
    have haK : γ.extend a ∈ K₁ := Metric.mem_sphere.2 hfa
    have hbK : γ.extend b ∈ K₂ := Metric.mem_sphere.2 hfb
    obtain ⟨δ, -, hδ⟩ := join_on_path γ
      (by rw [← γ.extend_range]; exact mem_range_self a)
      (by rw [← γ.extend_range]; exact mem_range_self b)
    exact (hcsep _ haK _ hbK).le.trans ((edist_le_pathLength δ).trans hδ)
  have hdist : (c : ℝ≥0∞) ≤ edist x y := by
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨γ, hγ⟩ := hY x y ε (by exact_mod_cast hε)
    exact (hlen γ).trans (by simpa using hγ)
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hdist
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 hdist

/-- Corrected finite-mark completion theorem: vanishing punctured-neighborhood
diameters are the single extra estimate beyond the topology and length axioms. -/
theorem finite_compactification {Y S : Type*} [MetricSpace Y] [MetricSpace S]
    [CompactSpace S] (j : Y → S) (hj : Topology.IsEmbedding j)
    (hd : DenseRange j) (hF : (range j)ᶜ.Finite)
    (hsmall : ShrinkingDiameters j) (hY : IsLengthSpace Y) :
    (∃ e : Completion Y ≃ₜ S, ∀ y : Y, e (y : Completion Y) = j y) ∧
      CompactSpace (Completion Y) ∧ IsLengthSpace (Completion Y) :=
  compactification j hj hd hsmall (separatedEnds_of_finite_complement j hj hF hY) hY

end CriticalFK.P03
