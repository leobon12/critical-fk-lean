import CriticalFK.P471FixedSample
import CriticalFK.P471CriticalParent
import CriticalFK.P471Late

/-! Geometric properties at a prescribed boundary label, on the common sample space. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S04 S05 S44

theorem fixed_marks {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c), P112.Marks (labelSample c u w).1 := by
  have := P202.isProbability_gff Lib.N31_1Fin.dwin_adm c
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (K_parent_boundary hs)] with w hw
  exact label_goodMarks hs hw.2.2.1 hw.2.2.2 hu

theorem fixed_gen (hcrit : CritMap_exists) (htransport : Q13_transport)
    {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c), P106.Gen (labelSample c u w).2 := by
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  have := J_probability hz
  have := critLaw_prob
  exact fixed_sample_ae htransport hs hu c
    (Measure.quasiMeasurePreserving_snd.ae (critLaw_gen hcrit))

theorem fixed_toured (htransport : Q13_transport)
    {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c), Toured (labelSample c u w).2 := by
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  have := J_probability hz
  have := critLaw_prob
  exact fixed_sample_ae htransport hs hu c
    (Measure.quasiMeasurePreserving_snd.ae ae_toured_law)

theorem fixed_collar_data {s u : ℝ}
    (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c),
      let d := (labelSample c u w).1
      P291.CG {0}ᶜ (parentHalf d) ∧
      (w.1.1.2.2 : Measure ℂ) = P104.LM 2 (parentHalf d) ∧
      CircleLength (P104.LM 2 (parentHalf d)) s ∧
      w.1.2 ∈ boundaryCircle ∧ d.2 ≠ 1 ∧ d.2 ≠ -1 := by
  have := P202.isProbability_gff Lib.N31_1Fin.dwin_adm c
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (K_parent_boundary hs),
    Measure.quasiMeasurePreserving_fst.ae (K_target_avoids hs hu 1),
    Measure.quasiMeasurePreserving_fst.ae (K_target_avoids hs hu (-1))] with w hw h1 hm1
  dsimp only
  rw [parentHalf_eq]
  exact ⟨hw.1, hw.2.1, hw.2.1 ▸ hw.2.2.1, hw.2.2.2, h1, hm1⟩

#print axioms fixed_collar_data
end CriticalFK.P471
