import CriticalFK.ST2MetricCharts
import IGBlueprint.Lib.CurveBorel

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.A01
open ST2 IGBlueprint.Lib.CurveBorel

@[instance_reducible] def roundMetric : MetricSpace Sphere := by
  letI := sphMetric
  apply MetricSpace.ofDistTopology sdist sdist_self sdist_comm sdist_triangle
  · intro S
    rw [Metric.isOpen_iff]
    constructor
    · intro h x hx
      obtain ⟨ε, hε, hball⟩ := h x hx
      exact ⟨ε, hε, fun y hy => hball ((dist_le_sdist y x).trans_lt
        (by simpa [sdist_comm] using hy))⟩
    · intro h x hx
      obtain ⟨ε, hε, hball⟩ := h x hx
      refine ⟨ε / (Real.pi / 2), div_pos hε (by positivity), ?_⟩
      intro y hy
      apply hball y
      have hy' : dist x y < ε / (Real.pi / 2) := by
        simpa [Metric.mem_ball, dist_comm] using hy
      exact (sdist_le_dist x y).trans_lt (by nlinarith [(lt_div_iff₀ (show 0 < Real.pi / 2 by positivity)).mp hy'])
  · intro x y h
    apply vec_injective
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hs := two_sarg_le_sdist x y
    have hn := sarg_nonneg x y
    rw [norm_vec_sub]
    linarith

theorem roundMetric_topology :
    roundMetric.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace Sphere) := rfl

def roundDistance : SphereDistance := by
  letI := roundMetric
  exact ⟨fun p => dist p.1 p.2, continuous_fst.dist continuous_snd⟩

theorem roundDistance_eq (x y : Sphere) : roundDistance (x,y) = sdist x y := rfl

theorem punctured_dense : Dense ST2.punctured := by
  simpa only [ST2.punctured, ST2.marks, compl_eq_univ_sdiff] using (dense_univ.sdiff_finite (finite_range standardMarks))

theorem round_completion : CompletionAddsMarks roundDistance := by
  refine ⟨roundMetric, rfl, fun _ _ => rfl, ?_⟩
  let := roundMetric
  let : CompactSpace Sphere := OnePoint.instCompactSpace
  let : CompleteSpace Sphere := complete_of_compact
  let f : {x : Sphere // x ∈ ST2.punctured} → Sphere := Subtype.val
  have hi : Isometry f := isometry_subtype_coe
  have he : Isometry (UniformSpace.Completion.extension f) := hi.completion_extension
  have hd : DenseRange (UniformSpace.Completion.extension f) := by
    apply punctured_dense.mono
    intro x hx
    exact ⟨(⟨x,hx⟩ : {x : Sphere // x ∈ ST2.punctured}),
      UniformSpace.Completion.extension_coe hi.uniformContinuous _⟩
  have hs : Function.Surjective (UniformSpace.Completion.extension f) :=
    by
      have hh := he.isClosedEmbedding.isClosed_range.closure_eq
      rw [hd.closure_range] at hh
      exact Set.range_eq_univ.mp hh.symm
  exact ⟨⟨Equiv.ofBijective _ ⟨he.injective, hs⟩, he⟩,
    fun x => UniformSpace.Completion.extension_coe hi.uniformContinuous x⟩

theorem no_curve_outside (d : SphereDistance) {A : Set Sphere} {x y : Sphere}
    (hx : x ∉ A) : internalDistance d A x y = ⊤ := by
  apply le_antisymm le_top
  apply le_iInf
  intro p
  apply le_iInf
  intro hp
  apply le_iInf
  intro _
  apply le_iInf
  intro hA
  exact (hx (hp ▸ hA 0)).elim

theorem completion_nonzero {d : SphereDistance} (hd : CompletionAddsMarks d)
    {x y : Sphere} (hxy : x ≠ y) : d (x,y) ≠ 0 := by
  obtain ⟨m, _, hm, _⟩ := hd
  let := m
  rw [← hm]
  exact dist_ne_zero.mpr hxy

theorem round_curve_length_constant (x : Sphere) :
    curveLength roundDistance (ContinuousMap.const unitInterval x) = 0 := by
  apply le_antisymm _ bot_le
  apply iSup_le
  intro n
  apply iSup_le
  intro t
  apply iSup_le
  intro _
  apply iSup_le
  intro _
  apply iSup_le
  intro _
  simp [roundDistance_eq, sdist_self]

theorem intrinsic_diagonal (D : DGMetric) (H : HMinusOne) (x : Sphere) :
    intrinsicDistance D H x x = 0 := by
  apply le_antisymm _ bot_le
  unfold intrinsicDistance
  exact (iInf_le_of_le 0 (iInf_le_of_le (fun _ => x)
    (iInf_le_of_le (fun _ => 0) (iInf_le_of_le rfl (iInf_le_of_le rfl
      (iInf_le_of_le (fun i hi => (Nat.not_lt_zero i hi).elim) (by simp)))))))

theorem step_starts_punctured {D : DGMetric} {H : HMinusOne} {x y : Sphere}
    {a : ℝ≥0∞} (hs : LocalStep D H x y a) : x ∈ ST2.punctured := by
  obtain ⟨r, hr, u, _, hu, _, _⟩ := hs
  exact hu ▸ hr.2 ⟨u, Metric.ball_subset_closedBall u.property, rfl⟩

theorem intrinsic_mark_infinite (D : DGMetric) (H : HMinusOne)
    {x y : Sphere} (hx : x ∈ ST2.marks) (hxy : x ≠ y) :
    intrinsicDistance D H x y = ⊤ := by
  apply le_antisymm le_top
  unfold intrinsicDistance
  apply le_iInf
  intro n
  apply le_iInf
  intro v
  apply le_iInf
  intro a
  apply le_iInf
  intro hv0
  apply le_iInf
  intro hvn
  apply le_iInf
  intro hs
  cases n with
  | zero => exact (hxy (hv0.symm.trans hvn)).elim
  | succ n =>
    have hp := step_starts_punctured (hs 0 (Nat.zero_lt_succ n))
    rw [hv0] at hp
    exact (hp hx).elim

#print axioms round_completion
#print axioms no_curve_outside
#print axioms intrinsic_mark_infinite
end CriticalFK.A01
