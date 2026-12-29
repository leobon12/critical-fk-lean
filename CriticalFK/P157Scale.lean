import CriticalFK.P157Const
import CriticalFK.P157Field

/-! P157: critical disks of a random perimeter: one constant bounds the images of the whole
boundary (U4.7 at perimeter one, and the change of the field by a constant). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P157
open S04 S06

/-- **One constant for all perimeters.** -/
theorem scaled_bound (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) (hw : S06.U4_7_whole) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, ∃ H : StripNoise → ℝ≥0∞, Measurable H ∧ ∫⁻ ω, H ω ^ M ∂shapeLaw 2 ≤ ENNReal.ofReal C ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], (∀ᵐ l ∂ν, 0 < l) → ∀ᵐ p ∂ν.prod (shapeLaw 2),
        ImageBound 2 (S04.diskField 2 p.1 p.2) boundaryCircle (H p.2 * ENNReal.ofReal (p.1 ^ xi0)) := by
  obtain ⟨γ₀, hγ₀, C, -, H, mH, hH⟩ := hw M hM
  obtain ⟨a, b⟩ := hH 2 ⟨hγ₀.2, le_rfl⟩ 1 one_pos
  have D1 := P131.data_of h1 h2 (Or.inr rfl) one_pos
  have := D1.shape
  refine ⟨C, fun ω => H 2 (diskState 2 (S04.diskField 2 1 ω)), (mH 2).comp D1.meas, ?_, fun ν _ hν => ?_⟩
  · unfold S06.moment at b
    rw [diskLaw, lintegral_map ((mH 2).pow_const M) D1.meas, Real.one_rpow, mul_one] at b
    exact b
  have m1 : Measurable fun p : ℝ × StripNoise => uf 1 p.2 := (measurable_uf1 1).comp measurable_snd
  have L1 := loc_one h1 h2 ν
  have hv := P126.U4_6_versions_repaired_of P124.D4_6_proxy_repaired_of (ν.prod (shapeLaw 2)) dWin
    (fun p => uf 1 p.2) (fun p => uf p.1 p.2) (fun p _ => Real.log p.1) m1 measurable_uf L1 (loc_mix h1 h2 hν) (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hν, Measure.quasiMeasurePreserving_snd.ae (perim_pos h1 h2)] with p a b
      exact ⟨continuousOn_const, field_shift b a⟩)
  filter_upwards [hv, Measure.quasiMeasurePreserving_fst.ae hν,
    Measure.quasiMeasurePreserving_snd.ae (ae_of_ae_map D1.meas.aemeasurable a)] with p c d e
  have hx : Real.exp (xi0 * Real.log p.1) = p.1 ^ xi0 := by rw [Real.rpow_def_of_pos d, mul_comm]
  refine image_const (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos d _)).ne' ENNReal.ofReal_ne_top (fun q => ?_) e
  refine (c q).le.trans (P129.weightedLength_le_length fun t _ => ?_)
  rw [hx]

end CriticalFK.P157
