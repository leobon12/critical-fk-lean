import CriticalFK.P62BoundaryVague
import CriticalFK.P59Probability

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62.Boundary
open S32 MoT MoT.Anc MoT.S03A2

theorem inProb_iff {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter T}
    {X : T → Ω → ℝ} {Y : Ω → ℝ} :
    S04.InProbability P l X Y ↔ TendstoInMeasure P X l Y := by
  rw [tendstoInMeasure_iff_norm]
  constructor
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h (ε / 2) (half_pos hε)) (fun _ => bot_le) fun t => measure_mono fun ω hω => ?_
    exact (half_lt_self hε).trans_le hω
  · intro h ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h ε hε) (fun _ => bot_le) fun t => measure_mono fun ω hω => show ε ≤ _ from le_of_lt hω

theorem edge_local (γ : ℝ) {U : Window} (I : Set ℝ) (h : Fld U) :
    S04.LocalFiniteOn I (edgeLen γ I h) := by
  unfold edgeLen
  split_ifs with H
  · exact ⟨H.choose_spec.1, H.choose_spec.2.1⟩
  · exact ⟨by simp, by simp⟩

theorem below_local {γ : ℝ} (hγ : γ < 2) {U : Window} (I : Set ℝ) (h : Fld U) :
    S04.LocalFiniteOn I (S04.boundaryBelow γ I h) := by
  have hc : (ENNReal.ofReal (S04.gap γ))⁻¹ < ⊤ :=
    ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by dsimp [S04.gap]; linarith))
  have hq := edge_local γ I h
  refine ⟨?_, fun K hK hKI => ?_⟩
  · simp [S04.boundaryBelow, Measure.smul_apply, hq.1]
  · simpa only [S04.boundaryBelow, Measure.smul_apply, smul_eq_mul] using
      ENNReal.mul_lt_top hc (hq.2 K hK hKI)

theorem measurable_below (γ : ℝ) {U : Window} {I : Set ℝ} (hI : FlatEdge U I) :
    Measurable (S04.boundaryBelow γ I : Fld U → Measure ℝ) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp only [S04.boundaryBelow, Measure.smul_apply, smul_eq_mul]
  exact ((Measure.measurable_coe hB).comp (MoT.S03A2M.edge_borel γ hI).1).const_mul _

theorem below_integral {γ : ℝ} (hγ : γ < 2) {U : Window} (I : Set ℝ)
    (h : Fld U) (f : ℝ → ℝ) :
    (∫ x, f x ∂S04.boundaryBelow γ I h) = (∫ x, f x ∂edgeLen γ I h) / (2 - γ) := by
  rw [S04.boundaryBelow, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (show 0 ≤ S04.gap γ by dsimp [S04.gap]; linarith)]
  simp only [smul_eq_mul, S04.gap]
  ring

theorem boundary_integral (z r : ℝ) (h : Fld (S01.diskWindow z r)) (f : ℝ → ℝ) :
    (∫ x, f x ∂boundaryReference z r h) = criticalExponent * ∫ x, f x ∂diskChaos z r h := by
  rw [boundaryReference, integral_smul_measure, ENNReal.toReal_ofReal criticalExponent_pos.le]
  rfl

theorem alpha_lt {γ : ℝ} (hγ : γ < 2) : γ / criticalExponent < criticalExponent := by
  rw [div_lt_iff₀ criticalExponent_pos]
  nlinarith [criticalExponent_sq]

theorem alpha_tendsto : Tendsto (fun γ : ℝ => γ / criticalExponent)
    (𝓝[<] 2) (𝓝[<] criticalExponent) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, (show ∀ᶠ γ : ℝ in 𝓝[<] 2, γ < 2 from self_mem_nhdsWithin).mono
    fun γ hγ => alpha_lt hγ⟩
  have he : 2 / criticalExponent = criticalExponent := by
    rw [div_eq_iff criticalExponent_pos.ne']
    nlinarith [criticalExponent_sq]
  have ht : Tendsto (fun γ : ℝ => γ / criticalExponent) (𝓝[<] 2)
      (𝓝 (2 / criticalExponent)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).div_const criticalExponent
  rwa [he] at ht

theorem below_raw_integral {γ : ℝ} (hγ : γ < 2) (z r : ℝ)
    (h : Fld (S01.diskWindow z r)) (f : ℝ → ℝ) :
    (∫ x, f x ∂S04.boundaryBelow γ (edgeInterval z r)
      (S03F1.evenFld (halfBallW z r) h)) =
    criticalExponent * ∫ x, f x ∂normalizedChaos (γ / criticalExponent) z r h := by
  rw [below_integral hγ, integral_normalized (alpha_lt hγ)]
  have he : criticalExponent * (γ / criticalExponent) = γ := by
    field_simp
  simp only [rawChaos, he]
  rw [boundary_gap γ]
  have hd : criticalExponent - γ / criticalExponent ≠ 0 := sub_ne_zero.mpr (ne_of_gt (alpha_lt hγ))
  field_simp
  rw [criticalExponent_sq]

theorem signed_near (hE : E1_Existence) {z r : ℝ} (hr : 0 < r)
    {f : C(ℝ, ℝ)} (hf : TestIn (edgeInterval z r) f) :
    TendstoInMeasure (S01.diskLaw z r)
      (fun α h => ∫ x, f x ∂normalizedChaos α z r h) (𝓝[<] criticalExponent)
      (fun h => ∫ x, f x ∂diskChaos z r h) := by
  have hC := diskCandidate_of hE z r hr
  have hp := hC.2.2 (tsupport f) hf.1 hf.2 (positive f)
    ⟨positive_tsupport f, positive_nonneg f⟩
  have hn := hC.2.2 (tsupport f) hf.1 hf.2 (negative f)
    ⟨negative_tsupport f, negative_nonneg f⟩
  have he : (fun h => (∫ x, positive f x ∂diskChaos z r h) -
      ∫ x, negative f x ∂diskChaos z r h) =ᵐ[S01.diskLaw z r]
      (fun h => ∫ x, f x ∂diskChaos z r h) := by
    filter_upwards [hC.2.1] with h hh
    exact (integral_test_sub hh hf).symm
  apply (P62.inMeasure_sub hp.2.2.2 hn.2.2.2).congr' _ he
  filter_upwards [self_mem_nhdsWithin] with α hα
  exact ae_of_all _ fun h => by
    dsimp only
    rw [integral_normalized hα, integral_test_sub (rawChaos_local α z r h) hf]
    ring

theorem signed_near_boundary (hE : E1_Existence) {z r : ℝ} (hr : 0 < r) :
    S04.LocalMeasureProbability (S01.diskLaw z r) (edgeInterval z r) (𝓝[<] 2)
      (fun γ h => S04.boundaryBelow γ (edgeInterval z r) (S03F1.evenFld (halfBallW z r) h))
      (boundaryReference z r) := by
  intro f hf hc hs
  apply inProb_iff.mpr
  have ht := P59.inMeasure_const_mul ((signed_near hE hr (f := ⟨f, hf⟩) ⟨hc, hs⟩).comp
    alpha_tendsto) criticalExponent
  apply ht.congr' _ (ae_of_all _ fun h => (boundary_integral z r h f).symm)
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact ae_of_all _ fun h => (below_raw_integral hγ z r h f).symm

end CriticalFK.P62.Boundary
