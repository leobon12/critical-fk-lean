import CriticalFK.P11CircleClass
import CriticalFK.P11SphereTransfer
import CriticalFK.P11SphereInversion

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P11
open MoT.SRO3 MoT.S06O2 MoT.S04C1

theorem maxZero_circleRule {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ h ∂maxZeroC γ (coneDrift γ (4 - γ ^ 2)), CircleRule γ ⊤ h :=
  maxZero_property hγ (CircleRule γ ⊤)
    (by intro h hh u hu; exact circleRule_add hh hu.continuousOn)
    (by intro h hh τ σ ht hs hst hts; exact circleRule_plane_chart hh ht hs hst hts)
    (normalized_circleRule hγ)

theorem maxZero_inverse_circle {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ h ∂maxZeroC γ (coneDrift γ (4 - γ ^ 2)),
      ∃ k : PlaneField, CircleRule γ ⊤ k ∧ AreaRule γ ⊤ k ∧ NegSobolev (1 / 8) k ∧
        chg γ deletedPlane (fun z => 1 / z) (restrictField deletedPlane h) =
          restrictField deletedPlane k := by
  have mr := Lib.N2_3R.measurable_restrictField (show deletedPlane ≤ ⊤ from le_top)
  have he : ∀ᵐ k ∂(maxZeroC γ (coneDrift γ (4 - γ ^ 2))).map (restrictField deletedPlane),
      ∃ h : PlaneField, CircleRule γ ⊤ h ∧ AreaRule γ ⊤ h ∧ NegSobolev (1 / 8) h ∧
        k = restrictField deletedPlane h := by
    apply S15O3.ae_map_law mr.aemeasurable
    have hn : ∀ᵐ h ∂maxZeroC γ (coneDrift γ (4 - γ ^ 2)), NegSobolev (1 / 8) h := by
      apply S15O3.ae_map_law (S04C3.aem_zero latC γ zero_le_one _)
      filter_upwards [ae_good_sample latC,
        Measure.quasiMeasurePreserving_snd.ae S15O3.ae_latC] with p hp hY
      exact S15O3.radField_neg γ (good_max zero_le_one _ 0 hp) hY
    filter_upwards [maxZero_circleRule hγ, maxZero_area_rule hγ, hn] with h hc ha hn
    exact ⟨h, hc, ha, hn, rfl⟩
  rw [← (maxZero_inverse_law γ (coneDrift γ (4 - γ ^ 2))).2] at he
  exact ae_of_ae_map (maxZero_inverse_law γ _).1 he

theorem sphere_two_circle_charts {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (A : ℝ) :
    ∀ᵐ h ∂sphereAt γ (4 - γ ^ 2) A, CircleRule γ ⊤ h ∧ AreaRule γ ⊤ h ∧
      ∃ k : PlaneField, CircleRule γ ⊤ k ∧ AreaRule γ ⊤ k ∧ NegSobolev (1 / 8) k ∧
        chg γ deletedPlane (fun z => 1 / z) (restrictField deletedPlane h) =
          restrictField deletedPlane k := by
  apply withSize_ae (S04C3.meas_sphere γ)
  filter_upwards [maxZero_circleRule hγ, maxZero_area_rule hγ, maxZero_inverse_circle hγ]
    with h hc ha hk
  intro c
  obtain ⟨k, hkc, hka, hn, he⟩ := hk
  refine ⟨circleRule_add hc continuousOn_const, Pf.S23_I1r.rule_add ha continuous_const,
    shift k c, circleRule_add hkc continuousOn_const, Pf.S23_I1r.rule_add hka continuous_const,
    Lib.N48_4Fin.sob_shift (by norm_num) hn c, ?_⟩
  rw [S04C3.shift_rest]
  change chg γ deletedPlane (fun z => 1 / z) (shift (restrictField deletedPlane h) c) = _
  rw [Anc8.chg_shift conf_inv_plane, he, S04C3.shift_rest]
  rfl

end CriticalFK.P11
