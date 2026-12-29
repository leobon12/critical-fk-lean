import CriticalFK.P03ChartLength
import CriticalFK.P11MeasurableScalar
import CriticalFK.S02StatementsMetric

/-! A measurable sphere code is reconstructed from countably many regular entries. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P03

theorem sphereDistance_nonneg {c : ST2.SphereDistance}
    (hc : ST2.CompletionAddsMarks c) (x y : ST2.Sphere) : 0 ≤ c (x, y) := by
  obtain ⟨m, ht, hm, he⟩ := hc
  rw [← hm]
  exact @dist_nonneg ST2.Sphere m.toPseudoMetricSpace x y

theorem measurable_sphere_reconstruction {T : Type*} [MeasurableSpace T]
    (d : T → P02.Distance S01.sampledPlaneWindow) (hd : Measurable d) :
    ∃ M : T → ST2.SphereDistance, Measurable M ∧
      ∀ t (c : ST2.SphereDistance), ST2.CompletionAddsMarks c →
        (∀ x y : S01.sampledPlaneWindow,
          ENNReal.ofReal (c (pt (x : ℂ), pt (y : ℂ))) = d t (x, y)) → M t = c := by
  letI : MetricSpace ST2.Sphere := Lib.CurveBorel.sphMetric
  letI : SecondCountableTopology ST2.Sphere := Lib.CurveBorel.sph_secondCountable
  haveI : Nonempty S01.sampledPlaneWindow := by
    refine ⟨⟨2, ?_⟩⟩
    change (2 : ℂ) ∈ (S01.sampledPlaneWindow : Set ℂ)
    rw [sampledPlaneWindow_coe]
    simp
  let a : ℕ → S01.sampledPlaneWindow := TopologicalSpace.denseSeq _
  let b : ℕ → ST2.Sphere := fun n => pt (a n : ℂ)
  have ha : DenseRange a := TopologicalSpace.denseRange_denseSeq _
  have hj : DenseRange (fun z : S01.sampledPlaneWindow => pt (z : ℂ)) := by
    change Dense (range _)
    rw [regular_pt_range]
    exact punctured_dense
  have hb : DenseRange b := hj.comp ha regular_pt_embedding.continuous
  let entries : T → ℕ × ℕ → ℝ := fun t ij => (d t (a ij.1, a ij.2)).toReal
  have hm : Measurable entries := measurable_pi_iff.mpr fun ij =>
    ENNReal.measurable_toReal.comp ((ContinuousMap.measurable_eval _).comp hd)
  obtain ⟨M, hM, hMspec, -⟩ := measurable_extension_of_entries b hb entries hm
  refine ⟨M, hM, ?_⟩
  intro t c hc he
  apply hMspec t c
  funext ij
  change c (b ij.1, b ij.2) = (d t (a ij.1, a ij.2)).toReal
  rw [← he]
  exact (ENNReal.toReal_ofReal (sphereDistance_nonneg hc _ _)).symm

theorem measurable_sphere_local_reconstruction (h10 : S02.L2_10)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D) :
    ∃ M : ST2.HMinusOne → ST2.SphereDistance, Measurable M ∧
      ∀ H (c : ST2.SphereDistance), ST2.CompletionAddsMarks c →
        (∀ x y : S01.sampledPlaneWindow,
          ENNReal.ofReal (c (pt (x : ℂ), pt (y : ℂ))) =
            S02.localMetric ξ D S01.sampledPlaneWindow
              (restrictField S01.sampledPlaneWindow (ST2.localField 2 H)) (x, y)) →
        M H = c := by
  apply measurable_sphere_reconstruction
  exact ((h10.2 ξ D hD).1.measurable S01.sampledPlaneWindow).comp
    ((Lib.N2_3R.measurable_restrictField le_top).comp (P11.measurable_localField 2))

end CriticalFK.P03
