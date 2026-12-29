import CriticalFK.S01StatementsTransfer
import MoT.S09B2BA

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P42
open CriticalFK.S01

/-- The zero fallback in the area selector also respects constant shifts. -/
theorem qArea_shift {U : Window} (γ : ℝ) (h : Fld U) (c : ℝ) :
    MoT.qArea γ (shift h c) =
      ENNReal.ofReal (Real.exp (γ * c)) • MoT.qArea γ h := by
  by_cases H : ∃ μ, QuantumZipper.IsVagueLimitOn (points U) (MoT.areaSeq γ h) μ
  · obtain ⟨μ, hμ⟩ := H
    exact (MoT.S09B2B.area_shift_any (MoT.qArea_eq hμ) c).2
  · have H' : ¬ ∃ μ, QuantumZipper.IsVagueLimitOn (points U)
        (MoT.areaSeq γ (shift h c)) μ := by
      rintro ⟨μ, hμ⟩
      have hb := (MoT.S09B2B.area_shift_any (MoT.qArea_eq hμ) (-c)).1
      have he : shift (shift h c) (-c) = h := by
        ext φ
        simp only [MoT.S03F1.shift_eval]
        ring
      rw [he] at hb
      exact H ⟨_, hb⟩
    simp only [MoT.qArea, dite_eq_right H, dite_eq_right H', smul_zero]

/-- A compact set has a common buffer for all sufficiently small radii. -/
theorem eventually_fit {U : Window} {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ points U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ K,
      Metric.closedBall z (2 * ε) ⊆ points U := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open U.isOpen hKU
  filter_upwards [((gt_mem_nhds (half_pos hδ)).filter_mono nhdsWithin_le_nhds)]
    with ε hε z hz
  exact Subset.trans (fun w hw => Metric.mem_cthickening_of_dist_le w z δ K hz
    ((Metric.mem_closedBall.1 hw).trans (by linarith))) hδU

theorem circle_add {U : Window} {h : Fld U} (H : CirclePatch h (points U))
    {F : ℂ → ℝ} (hF : ContinuousOn F (points U))
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ K,
      quantumCircle (h + regular U F) z ε =
        quantumCircle h z ε + Real.circleAverage F z ε := by
  obtain ⟨δ, hδ, -, hlim⟩ := H K hKU hK
  filter_upwards [eventually_fit hK hKU, self_mem_nhdsWithin,
    (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds] with ε hfit hε hεδ z hz
  have hp : 0 < ε := hε
  apply MoT.S03A2.qc_eq hp (hfit z hz)
  have ha := Lib.N76_1Fin.tendsto_average hF hp
    (by linarith : ε < 2 * ε) (hfit z hz)
  have hb := (hlim z hz ε ⟨hp, hεδ⟩).2
  convert hb.add ha using 1
  funext n
  rw [← MoT.S03A2.reg_apply hF]
  rfl

theorem circle_shift {U : Window} {h : Fld U} (H : CirclePatch h (points U))
    (c : ℝ) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ K,
      quantumCircle (shift h c) z ε = quantumCircle h z ε + c := by
  simpa only [shift, Real.circleAverage_const] using
    (circle_add H (F := fun _ => c) continuousOn_const hK hKU)

theorem integrable_supported {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℝ}
    (hf : ContinuousOn f K) (hz : ∀ z ∉ K, f z = 0) : Integrable f := by
  apply (integrableOn_iff_integrable_of_support_subset (s := K) ?_).1
  · exact hf.integrableOn_compact hK
  · intro z hn
    by_contra h
    exact hn (hz z h)

theorem pair_integrable {U : Window} {h : Fld U} (H : CirclePatch h (points U))
    (φ : C(ℂ, ℝ)) (hφ : TestIn U φ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Integrable (fun z => φ z * ε ^ 2 * Real.exp (2 * quantumCircle h z ε)) ∧
      Integrable (fun z => φ z * (2 * Real.log (1 / ε) - quantumCircle h z ε) *
        ε ^ 2 * Real.exp (2 * quantumCircle h z ε)) := by
  obtain ⟨δ, hδ, hc, -⟩ := H (tsupport φ) hφ.2 hφ.1
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds] with ε hε hεδ
  have hqc : ContinuousOn (fun z => quantumCircle h z ε) (tsupport φ) :=
    hc.comp (f := fun z : ℂ => (z, ε))
      (continuous_id.prodMk continuous_const).continuousOn
      (fun z hz => ⟨hz, hε, hεδ⟩)
  have hexp : ContinuousOn (fun z => Real.exp (2 * quantumCircle h z ε)) (tsupport φ) :=
    (hqc.const_mul 2).rexp
  have ha : ContinuousOn (fun z => φ z * ε ^ 2 * Real.exp (2 * quantumCircle h z ε))
      (tsupport φ) := (φ.continuous.continuousOn.mul_const (ε ^ 2)).mul hexp
  have hd : ContinuousOn (fun z => φ z * (2 * Real.log (1 / ε) - quantumCircle h z ε) *
      ε ^ 2 * Real.exp (2 * quantumCircle h z ε)) (tsupport φ) :=
    ((φ.continuous.continuousOn.mul (continuousOn_const.sub hqc)).mul_const _).mul hexp
  constructor
  · apply integrable_supported hφ.1 ha
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (f := (φ : ℂ → ℝ)) hz, zero_mul, zero_mul]
  · apply integrable_supported hφ.1 hd
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (f := (φ : ℂ → ℝ)) hz, zero_mul, zero_mul, zero_mul]

theorem pair_shift {U : Window} {h : Fld U} (H : CirclePatch h (points U))
    (c : ℝ) (φ : C(ℂ, ℝ)) (hφ : TestIn U φ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      additivePair (shift h c) ε φ = Real.exp (2 * c) * additivePair h ε φ ∧
      derivativePair (shift h c) ε φ = Real.exp (2 * c) *
        (derivativePair h ε φ - c * additivePair h ε φ) := by
  filter_upwards [circle_shift H c hφ.1 hφ.2, pair_integrable H φ hφ]
    with ε he hi
  let a : ℂ → ℝ := fun z => φ z * ε ^ 2 * Real.exp (2 * quantumCircle h z ε)
  let d : ℂ → ℝ := fun z =>
    φ z * (2 * Real.log (1 / ε) - quantumCircle h z ε) *
      ε ^ 2 * Real.exp (2 * quantumCircle h z ε)
  have ia : Integrable a := hi.1
  have id : Integrable d := hi.2
  have ea : ∀ z, φ z * ε ^ 2 * Real.exp (2 * quantumCircle (shift h c) z ε) =
      Real.exp (2 * c) * a z := by
    intro z
    by_cases hz : z ∈ tsupport φ
    · rw [he z hz, mul_add, Real.exp_add]
      dsimp [a]
      ring
    · simp [a, image_eq_zero_of_notMem_tsupport hz]
  have ed : ∀ z, φ z * (2 * Real.log (1 / ε) - quantumCircle (shift h c) z ε) *
      ε ^ 2 * Real.exp (2 * quantumCircle (shift h c) z ε) =
      Real.exp (2 * c) * (d z - c * a z) := by
    intro z
    by_cases hz : z ∈ tsupport φ
    · rw [he z hz, mul_add, Real.exp_add]
      dsimp [d, a]
      ring
    · simp [d, a, image_eq_zero_of_notMem_tsupport hz]
  constructor
  · change (∫ z, φ z * ε ^ 2 * Real.exp (2 * quantumCircle (shift h c) z ε)) =
        Real.exp (2 * c) * ∫ z, a z
    simp only [ea, integral_const_mul]
  · change (∫ z, φ z * (2 * Real.log (1 / ε) - quantumCircle (shift h c) z ε) *
        ε ^ 2 * Real.exp (2 * quantumCircle (shift h c) z ε)) =
        Real.exp (2 * c) * ((∫ z, d z) - c * ∫ z, a z)
    simp only [ed, integral_const_mul, integral_sub id (ia.const_mul c)]

end CriticalFK.P42
