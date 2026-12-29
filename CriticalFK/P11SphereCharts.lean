import CriticalFK.P11SphereBasic
import MoT.S04C1B

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P11

theorem lateral_inverse_regular : ∀ᵐ Y ∂MoT.gaussField ⊤ MoT.latC,
    ∃ Z : PlaneField, NegSobolev (1 / 8) Z ∧
      MoT.S03F1.comp deletedPlane (fun z => 1 / z)
        (restrictField deletedPlane Y) = restrictField deletedPlane Z := by
  have hr := Lib.N2_3R.measurable_restrictField (show deletedPlane ≤ ⊤ from le_top)
  have ha : ∀ᵐ k ∂(MoT.gaussField ⊤ MoT.latC).map (restrictField deletedPlane),
      ∃ Z : PlaneField, NegSobolev (1 / 8) Z ∧ k = restrictField deletedPlane Z := by
    apply MoT.S15O3.ae_map_law hr.aemeasurable
    exact MoT.S15O3.ae_latC.mono fun Z hZ => ⟨Z, hZ, rfl⟩
  rw [← MoT.S03F3.symm_plane.2.2.2] at ha
  exact ae_of_ae_map MoT.S03F3.symm_plane.2.2.1 ha

theorem sphere_two_charts (γ W A : ℝ) : ∀ᵐ h ∂MoT.sphereAt γ W A,
    NegSobolev (1 / 8) h ∧ ∃ k : PlaneField, NegSobolev (1 / 8) k ∧
      MoT.chg γ deletedPlane (fun z => 1 / z)
        (restrictField deletedPlane h) = restrictField deletedPlane k := by
  apply withSize_ae (MoT.S04C3.meas_sphere γ)
  apply MoT.S15O3.ae_map_law (MoT.S04C3.aem_zero MoT.latC γ zero_le_one _)
  filter_upwards [MoT.SRO3.ae_good_sample MoT.latC,
    Measure.quasiMeasurePreserving_snd.ae MoT.S15O3.ae_latC,
    Measure.quasiMeasurePreserving_snd.ae lateral_inverse_regular] with p hp hY hI
  intro c
  obtain ⟨Y, hY', he⟩ := hI
  rw [MoT.S04C3.bead_shift zero_le_one hp, zero_add]
  let d := MoT.coneDrift γ W
  let k := MoT.beadOf γ d 1 ((MoT.S04C1.swap p.1, Y), c)
  have hp' := MoT.S04C1.good_swap hp
  refine ⟨MoT.S15O3.radField_neg γ
      (MoT.SRO3.GoodPath.add_const (MoT.SRO3.hat_good zero_le_one d hp) c) hY,
    k, MoT.S15O3.radField_neg γ
      (MoT.SRO3.GoodPath.add_const (MoT.SRO3.hat_good zero_le_one d hp') c) hY', ?_⟩
  change MoT.chg γ deletedPlane (fun z => 1 / z)
    (restrictField deletedPlane (MoT.radField γ (fun x => c + MoT.hat 1 d p.1 x) p.2)) = _
  rw [MoT.S04C1.rest_rad le_top (MoT.S04C1.good_max zero_le_one d c hp)]
  change MoT.chg γ deletedPlane (fun z => 1 / z)
    (MoT.beadOf γ d 1 ((p.1, restrictField deletedPlane p.2), c)) = _
  rw [MoT.S04C1.reverse zero_le_one d MoT.S04C1.conf_inv_plane
    (fun z => by rw [norm_div, norm_one, one_div])
    (fun z hz => MoT.S04C1.corr_inv hz) p.1 hp _ c, he]
  exact (MoT.S04C1.rest_rad le_top (MoT.S04C1.good_max zero_le_one d c hp') Y).symm

end CriticalFK.P11
