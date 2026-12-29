import MoT.GEN
import MoT.S03A5
import MoT.S15O3F

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P11

theorem sphere_area_one {γ W : ℝ} (hγ : γ ∈ Ioo 0 2)
    (hW : 0 < W) (hW' : W < 4) :
    ∀ᵐ h ∂MoT.sphereAt γ W 1, MoT.planeArea γ h univ = 1 := by
  filter_upwards [(MoT.GEN.sphereAt_spec hγ hW hW' (by norm_num : (0 : ℝ) < 1)).2]
    with h hh
  have hh' : (MoT.planeArea γ h univ).toReal = 1 := hh
  have ht : MoT.planeArea γ h univ ≠ ⊤ := by
    intro ht
    simp [ht] at hh'
  have he := congrArg ENNReal.ofReal hh'
  simpa [ENNReal.ofReal_toReal ht] using he

theorem withSize_ae {U : Window} {P : Measure (Fld U)} [SFinite P] {D : Fld U → ℝ}
    (hm : Measurable D) (a lam l : ℝ) {R : Fld U → Prop}
    (hR : ∀ᵐ h ∂P, ∀ c : ℝ, R (shift h c)) :
    ∀ᵐ h ∂MoT.withSize P D a lam l, R h := by
  have : SFinite (IGBlueprint.normalize (weight P fun h => D h ^ a)) := by
    unfold IGBlueprint.normalize weight
    infer_instance
  apply MoT.S15O3.ae_map_law
    (MoT.S04C3.meas_shift measurable_id
      (measurable_const.mul (measurable_const.div hm).log)).aemeasurable
  exact MoT.S04C3.norm_ac.ae_le (hR.mono fun h hh => hh _)

theorem sphere_negSobolev (γ W A : ℝ) :
    ∀ᵐ h ∂MoT.sphereAt γ W A, NegSobolev (1 / 8) h := by
  apply withSize_ae (MoT.S04C3.meas_sphere γ)
  apply MoT.S15O3.ae_map_law (MoT.S04C3.aem_zero MoT.latC γ zero_le_one _)
  filter_upwards [MoT.SRO3.ae_good_sample MoT.latC,
    Measure.quasiMeasurePreserving_snd.ae MoT.S15O3.ae_latC] with p hp hY
  intro c
  apply Lib.N48_4Fin.sob_shift (by norm_num)
  exact MoT.S15O3.radField_neg γ
    (MoT.SRO3.GoodPath.add_const (MoT.SRO3.hat_good zero_le_one _ hp) 0) hY

theorem sphere_no_atoms {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (W A : ℝ) :
    ∀ᵐ h ∂MoT.sphereAt γ W A, ∀ z : ℂ, MoT.planeArea γ h {z} = 0 := by
  apply withSize_ae (MoT.S04C3.meas_sphere γ)
  filter_upwards [MoT.S04C3.ae_zeroC
      ((MoT.S03A5.diffuse_support hγ).1 _ _ (MoT.S04C3.zero_plane γ _)),
    MoT.S04C3.ae_zeroC
      (MoT.S03A2.area_class hγ _ _ (MoT.S04C3.zero_plane γ _))] with h hd hw
  intro c z
  unfold MoT.planeArea
  rw [MoT.S04C3.shift_rest, hw.weyl _ continuousOn_const,
    withDensity_const, Measure.smul_apply, hd.1 z, smul_zero]

end CriticalFK.P11
