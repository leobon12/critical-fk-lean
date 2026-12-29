import CriticalFK.P1858Area
import CriticalFK.P1858Meas
import CriticalFK.P1832Plan
import CriticalFK.P1828
import CriticalFK.P1830Near

/-! P1858: **`P1832.Gap1`**. Area, area of the blue side, central loop and signed loops of the finite maps converge along subsequences to those of
the limit, which are a Borel function of the embedded input. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1858
open I01 S09 ST3 K13 P1832 P539

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {κ : SurfaceKind}

/-- **Almost every sample is good.** -/
theorem good_ae (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem) (h3 : CriticalFK.S02.T1_1) (h4 : CriticalFK.S02.CLE4SphereLaw)
    (h5 : CriticalFK.S08.P5_9) (hx : IsSurface κ x) : ∀ᵐ ω ∂x.primary.law, (∃ η c, Good x ω η c) ∧ Centre (x.sphere ω) ∧
      ∀ᶠ j in atTop, (P705.FirstBlue (x.primary.finite j ω) ↔ I01.markBlue (x.sphere ω)) := by
  have hD : ∀ᵐ S ∂sphereMarkedLaw, S.1.1.2.IsSimpleDisjoint := P192.marked_of_sample (P := fun y => y.1.2.IsSimpleDisjoint)
    (P705.sample_of_base (p := fun a => a.2.IsSimpleDisjoint) (Measure.quasiMeasurePreserving_snd.ae h4.2.2.2.1))
  filter_upwards [P1473.sound_ae h1 h2 h3 h5 hx, P1824.sample_ae h1 h2 h3 h5 hx, P1828.surface_ae hx (P705.good_marked h4 h5),
    P1828.surface_ae hx hD, P1828.surface_bit hx] with ω a1 a2 a3 a4 a5
  have hs := a1.spatial
  obtain ⟨η, c, hC⟩ := P1828.chosen_of (z := fun j => x.primary.finite j ω) (H := x.primary.placement ω) hs.2.2.2.1 a3.1 a4
  refine ⟨⟨η, c, a1, a2.small, hC⟩, ?_, P705.blue_bit (z := fun j => x.primary.finite j ω) hs.2.2.2.2.2.2.1 a3 a5⟩
  obtain ⟨hg, ⟨i, hi⟩, hn⟩ := a3
  have h6 := hg.2 i
  have h7 := hn i
  rw [hi] at h6 h7
  exact ⟨h6.1, h6.2.1, h7.1, h6.2.2.1, a5⟩

/-- **`P1832.Gap1`.** -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem) (h3 : CriticalFK.S02.T1_1) (h4 : CriticalFK.S02.CLE4SphereLaw)
    (h5 : CriticalFK.S08.P5_9) : CriticalFK.P1832.Gap1 := by
  intro κ Ω _ x hx hn hE
  refine ⟨fun r hr => ?_, limitScene_measurable.aemeasurable⟩
  obtain ⟨s, hs, h⟩ := P1830.fast_subsequence (A := fun ε j => {ω | ∃ z, ε < dist (surfaceMap .marks x ω j z) z}) hn
    (fun j a b hab ω ⟨z, hz⟩ => ⟨z, hab.trans_lt hz⟩) hr
  refine ⟨s, hs, ?_⟩
  filter_upwards [h, good_ae h1 h2 h3 h4 h5 hx, closed_ae hx hE] with ω a1 ⟨⟨η, c, G⟩, a3, a4⟩ a5
  have ht : Tendsto (fun j => r (s j)) atTop atTop := (hr.comp hs).tendsto_atTop
  have hu : TendstoUniformly (fun j => (turn x ω (r (s j)) : ST3.Sphere → ST3.Sphere)) (frame (x.sphere ω).1) atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [a1 (ε / 2) (half_pos hε)] with j hj w
    have b1 : dist (surfaceMap .marks x ω (r (s j)) (primaryCoordinate x.primary ω (r (s j)) w)) (primaryCoordinate x.primary ω (r (s j)) w) ≤ ε / 2 := by
      by_contra hc; exact hj ⟨_, not_le.1 hc⟩
    have b2 : surfaceMap .marks x ω (r (s j)) (primaryCoordinate x.primary ω (r (s j)) w) = S16.prescribedNormalization (x.sphere ω).1.2 w := by
      simp [surfaceMap, stageMap, gaugeMap]
    rw [b2, P539.coordinate_eq] at b1
    have b3 : turn x ω (r (s j)) w = _ := unif_eq (x.primary.finite (r (s j)) ω) ((x.primary.placement ω (r (s j))).symm w)
    rw [b3]
    exact b1.trans_lt (half_lt_self hε)
  exact ((scene_area G.sound.spatial ht hu).prodMk_nhds (blue_limit G.sound.spatial a3 a4 ht hu)).prodMk_nhds
    ((scene_central G.sound.spatial ht hu).prodMk_nhds ((G.signed_limit a5 ht hu true).prodMk_nhds (G.signed_limit a5 ht hu false)))

end CriticalFK.P1858
#print axioms CriticalFK.P1858.Gap1_of
