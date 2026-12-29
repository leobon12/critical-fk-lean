import CriticalFK.P626CellLength
import CriticalFK.P612RootChart
import CriticalFK.P433Disc

/-! P1047, part 2: null sets of the real line in the rooted disk chart. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P1047
open S49 S04 S41

/-- A boundary point of the disk, read in the half-plane. -/
theorem root_real {w : ℂ} (hw : w ∈ H) {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ}
    (he : autMap (P607.fromPoint (S04.cayley w) (P88.cayley_lt hw)) u = S04.cayley r) :
    P612.rootChart w hw (pt u) = pt (r : ℂ) := by
  set g := P607.fromPoint (S04.cayley w) (P88.cayley_lt hw) with hg
  have hcl : u ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
    exact hu.le
  have hne : (𝓝[Metric.ball (0 : ℂ) 1] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 : Tendsto (fun z : ℂ => P612.rootChart w hw (pt z)) (𝓝[Metric.ball (0 : ℂ) 1] u)
      (𝓝 (P612.rootChart w hw (pt u))) :=
    (((P612.rootChart w hw).continuous.comp OnePoint.continuous_coe).tendsto u).mono_left
      nhdsWithin_le_nhds
  have h2 : Tendsto (autMap g) (𝓝[Metric.ball (0 : ℂ) 1] u) (𝓝 (S04.cayley r)) := by
    rw [← he]
    exact ((P88.autMap_cont g) u (mem_closedBall_zero_iff.2 hu.le)).mono_left
      (nhdsWithin_mono _ Metric.ball_subset_closedBall)
  have h3 : Tendsto uncayley (𝓝 (S04.cayley (r : ℂ))) (𝓝 (r : ℂ)) := by
    have h := P433.uncay_cont (P88.cayley_ne_one r)
    rw [ContinuousAt, P88.uncayley_cayley (by simp)] at h
    exact h
  have h4 : Tendsto (fun z : ℂ => pt (uncayley (autMap g z)))
      (𝓝[Metric.ball (0 : ℂ) 1] u) (𝓝 (pt (r : ℂ))) :=
    (OnePoint.continuous_coe.tendsto _).comp (h3.comp h2)
  refine tendsto_nhds_unique h1 (h4.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  rw [P612.rootChart_pt hw hz', hg, P607.fromPoint_map, P607.rootMap_cayley hw hz']

/-- **Almost every point of the rooted circle is a real point outside a null set.** -/
theorem circle_null {h : HField} (H0 : P468.CriticalBoundaryFull2 h) {w : ℂ} (hw : w ∈ H)
    {N : Set ℝ} (hN : lenM 2 h N = 0) :
    ∀ᵐ u ∂circleLen 2 (chg 2 pWin (rootH w) h), ‖u‖ = 1 ∧
      ∃ r : ℝ, r ∉ N ∧ P612.rootChart w hw (pt u) = pt (r : ℂ) := by
  set g := P607.fromPoint (S04.cayley w) (P88.cayley_lt hw) with hg
  have hf : chg 2 pWin (rootH w) h = chg 2 pWin uncayley (P88.moved 2 g h) := by
    rw [← P601.centered_half h g, hg, P607.fromPoint_zero, P607.fromPoint_root,
      P607.centered_half 2 h hw]
  have hm : (circleLen 2 (chg 2 pWin (rootH w) h)).map (autMap g) = P468.criticalLM h := by
    rw [hf, P601.critical_circle_half (P468.critical_boundary_full_moved H0 g),
      P468.critical_LM_cov H0]
  let N' := toMeasurable (lenM 2 h) N
  have hN' : lenM 2 h N' = 0 := by rw [measure_toMeasurable, hN]
  have mN : MeasurableSet N' := measurableSet_toMeasurable _ _
  have mE : MeasurableSet ((fun r : ℝ => S04.cayley r) '' N'ᶜ) :=
    mN.compl.image_of_measurable_injOn P88.measurable_circleMap
      fun a _ b _ hab => P91.cayley_inj hab
  have h1 : ∀ᵐ z ∂P468.criticalLM h, z ∈ (fun r : ℝ => S04.cayley r) '' N'ᶜ := by
    rw [ae_iff]
    change P468.criticalLM h ((fun r : ℝ => S04.cayley r) '' N'ᶜ)ᶜ = 0
    unfold P468.criticalLM
    rw [Measure.map_apply P88.measurable_circleMap mE.compl]
    refine measure_mono_null (fun r hr => ?_) hN'
    by_contra hn
    exact hr ⟨r, hn, rfl⟩
  rw [← hm] at h1
  have h2 := ae_of_ae_map (P88.measurable_autMap g).aemeasurable h1
  filter_upwards [h2, ae_iff.2 (P625.length_supported (chg 2 pWin (rootH w) h))] with u hu hc
  have hc' : ‖u‖ = 1 := by simpa [S04.boundaryCircle] using hc
  obtain ⟨r, hr, he⟩ := hu
  exact ⟨hc', r, fun h => hr (subset_toMeasurable _ _ h), root_real hw hc' he.symm⟩

end CriticalFK.P1047
