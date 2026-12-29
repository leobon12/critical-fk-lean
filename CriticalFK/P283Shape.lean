import CriticalFK.P98Bounds
import CriticalFK.P98Values
import CriticalFK.S41Defs

/-! P283: the shape of a bead with an arbitrary radial drift; its two measures as weighted measures of the lateral field. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P283
open CriticalFK.S04 (stripNoiseLaw StripNoise StripField)
open CriticalFK.P98
open MoT.S04C1 (wt bd)

/-- The shape with radial drift `c` on the half-plane. -/
def hl (c γ : ℝ) (ω : StripNoise) : HField := radField γ (hat 2 c ω.1) ω.2

/-- The same shape on the strip; the parameter plays no role. -/
def st (c : ℝ) (ω : StripNoise) : StripField :=
  S03F1.comp quantumStrip Complex.exp ω.2 + regular quantumStrip (fun z => hat 2 c ω.1 z.re)

theorem beadShape_eq (γ W : ℝ) (ω : StripNoise) : S41.beadShape γ W ω = hl (wedgeDrift γ W) γ ω := by
  unfold S41.beadShape beadOf hl
  simp only [zero_add]

theorem st_drift (γ : ℝ) (ω : StripNoise) : st (S04.drift γ) ω = S04.stripShape γ ω := rfl

theorem hl_chart : ∀ᵐ ω ∂stripNoiseLaw, ∀ c γ, chg γ quantumStrip Complex.exp (hl c γ ω) = st c ω := by
  filter_upwards [hat_continuous] with ω hω c γ
  exact S06O2.chg_radField (hω c) γ ω.2

theorem st_chart : ∀ᵐ ω ∂stripNoiseLaw, ∀ c γ, chg γ hWin Complex.log (st c ω) = hl c γ ω := by
  filter_upwards [hl_chart] with ω h c γ
  rw [← h c γ]
  exact S06P9.ofStrip_toStrip γ _

theorem hl_lat : ∀ᵐ ω ∂stripNoiseLaw, ∀ c γ, hl c γ ω = latField γ ω.2 + regular hWin fun z => hat 2 c ω.1 (Real.log ‖z‖) := by
  filter_upwards [hat_continuous] with ω hω c γ
  have c1 := (hat_log_cont hω c).mono (subset_union_left (t := onLine {0}ᶜ))
  have c2 : ContinuousOn (S03A6B.lg γ) (points hWin) := S03A6B.lg_cont S03A6B.half_ne0'
  rw [S03A6B.latField_eq, add_assoc, ← S03S2.reg_add (S03S2.loc_cont c2) (S03S2.loc_cont c1), hl, radField]
  congr 1
  refine S03S2.reg_congr fun z _ => ?_
  simp only [S03A6B.lg]
  ring

/-- Two drifts differ by a continuous function: half-plane. -/
theorem hl_diff : ∀ᵐ ω ∂stripNoiseLaw, ∀ c d γ, hl c γ ω =
    hl d γ ω + regular hWin fun z => hat 2 c ω.1 (Real.log ‖z‖) - hat 2 d ω.1 (Real.log ‖z‖) := by
  filter_upwards [hat_continuous, hl_lat] with ω hω h c d γ
  have c1 := (hat_log_cont hω c).mono (subset_union_left (t := onLine {0}ᶜ))
  have c2 := (hat_log_cont hω d).mono (subset_union_left (t := onLine {0}ᶜ))
  rw [h c γ, h d γ, add_assoc, ← S03S2.reg_add (S03S2.loc_cont c2) (S03S2.loc_cont (W := hWin) (g := fun z => hat 2 c ω.1 (Real.log ‖z‖) - hat 2 d ω.1 (Real.log ‖z‖)) (c1.sub c2))]
  congr 1
  refine S03S2.reg_congr fun z _ => ?_
  ring

/-- Two drifts differ by a continuous function: strip. -/
theorem st_diff : ∀ᵐ ω ∂stripNoiseLaw, ∀ c d, st c ω =
    st d ω + regular quantumStrip fun z => hat 2 c ω.1 z.re - hat 2 d ω.1 z.re := by
  filter_upwards [hat_continuous] with ω hω c d
  have h : ∀ a, ContinuousOn (fun z : ℂ => hat 2 a ω.1 z.re) (points quantumStrip) := fun a =>
    ((hω a).comp Complex.continuous_re).continuousOn
  rw [st, st, add_assoc, ← S03S2.reg_add (S03S2.loc_cont (h d)) (S03S2.loc_cont (W := quantumStrip) (g := fun z => hat 2 c ω.1 z.re - hat 2 d ω.1 z.re) ((h c).sub (h d)))]
  congr 1
  refine S03S2.reg_congr fun z _ => ?_
  ring

theorem measurable_st (c : ℝ) : Measurable (st c) := by
  refine S03S2.meas_add ((S03F1.measurable_comp S06O2.conf_exp).comp measurable_snd) ?_
  exact S03S2.meas_reg (u := fun (ω : StripNoise) z => hat 2 c ω.1 z.re)
    ((measurable_hat 2 _).comp (measurable_fst.fst.prodMk (Complex.measurable_re.comp measurable_snd)))
    fun ω => P90.locInt_hat _ _ _

/-- The area measure on the strip. -/
def arM (γ c : ℝ) (ω : StripNoise) : Measure ℂ := S04.stripArea γ (st c ω)
/-- The boundary measure on the line, in initial units. -/
def leM (γ c : ℝ) (ω : StripNoise) : Measure ℝ := S04.boundaryInitial γ {0}ᶜ (hl c γ ω)

theorem ar_wt {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ ω ∂stripNoiseLaw, ∀ c, ∀ A : Set ℂ, MeasurableSet A →
    arM γ c ω (Complex.exp ⁻¹' A) = ∫⁻ z in A, wt c γ ω.1 z ∂latA γ ω.2 := by
  filter_upwards [hl_chart, hl_lat, hat_continuous, noise_snd (lat_area_good hγ)] with ω h1 h2 hω hY c A hA
  have c1 := (hat_log_cont hω c).mono (subset_union_left (t := onLine {0}ᶜ))
  obtain ⟨g1, g2⟩ := S03A2M.area_add hγ (lat_good hγ hY) c1
  rw [arM, S04.stripArea, ite_eq_right hγ.2.ne, ← h1 c γ, h2 c γ]
  show (ENNReal.ofReal (2 * (2 - γ)))⁻¹ * qArea γ _ _ = _
  rw [area_points, (S03A4.area_chart hγ g1 S06O2.conf_exp).2 _ inter_subset_right
    ((Complex.continuous_exp.measurable hA).inter quantumStrip.isOpen.measurableSet), exp_image, ← area_points, g2,
    withDensity_apply _ hA, latA, S01.normalizedChaos, Measure.restrict_smul, lintegral_smul_measure]
  rfl

theorem le_wt {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ ω ∂stripNoiseLaw, ∀ c, ∀ A : Set ℝ, MeasurableSet A →
    leM γ c ω A = ∫⁻ x in A, wt c (γ / 2) ω.1 x ∂latB γ ω.2 := by
  filter_upwards [hl_lat, hat_continuous, noise_snd (lat_edge_good_ae hγ)] with ω h2 hω hY c A hA
  have g2 := (A2d_of hγ S03A6B.flat0 (lat_edge_good hγ hY) (hat_log_cont hω c)).2
  rw [leM, S04.boundaryInitial, ite_eq_right hγ.2.ne]
  show (ENNReal.ofReal (S04.gap γ))⁻¹ * edgeLen γ {0}ᶜ (hl c γ ω) A = _
  rw [h2 c γ, g2, withDensity_apply _ hA, latB, Measure.restrict_smul, lintegral_smul_measure, S04C1.qLen_eq]
  simp only [wt, Complex.norm_real]
  rfl

/-- Moments of the area for all drifts in a bounded range: total and far away. -/
theorem ar_moments (hW : S04.U4_2_whitney) (D : ℝ) : ∃ q γ₀ : ℝ, 0 < q ∧ γ₀ ∈ Ico (1 : ℝ) 2 ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2, ∀ c ∈ Icc 0 D, ∫⁻ ω, arM γ c ω univ ^ q ∂stripNoiseLaw ≤ C) ∧
    ∀ η : ℝ≥0∞, 0 < η → ∃ K : ℕ, ∀ γ ∈ Ioo γ₀ 2, ∀ c ∈ Icc 0 D, ∫⁻ ω, arM γ c ω (Complex.exp ⁻¹' far ℂ K) ^ q ∂stripNoiseLaw ≤ η := by
  obtain ⟨q, γ₁, hq, hq1, hγ₁, ⟨C, hC, h1⟩, -⟩ := latA_bands hW
  have hmem : ∀ γ ∈ Ioo (max γ₁ 1) 2, γ ∈ Ioo γ₁ 2 ∧ γ ∈ Ioo (0 : ℝ) 2 ∧ 1 ≤ γ := fun γ h =>
    ⟨⟨(le_max_left _ _).trans_lt h.1, h.2⟩, ⟨one_pos.trans ((le_max_right _ _).trans_lt h.1), h.2⟩, ((le_max_right _ _).trans_lt h.1).le⟩
  obtain ⟨g, hg, hT⟩ := band_tail hq hq1 one_pos D
  have key : ∀ γ ∈ Ioo (max γ₁ 1) 2, ∀ c ∈ Icc 0 D, ∀ (K : ℕ) (A : Set ℂ), MeasurableSet A →
      (∀ n < K, ∀ e, bd ℂ (S04C1.unitBand e n) ∩ A = ∅) →
      ∫⁻ ω, arM γ c ω (Complex.exp ⁻¹' A) ^ q ∂stripNoiseLaw ≤ 2 * C * ∑' n, g (n + K) := fun γ hγ c hc K A hA hK => by
    obtain ⟨m1, m2, m3⟩ := hmem γ hγ
    refine le_trans (le_of_eq (lintegral_congr_ae ((ar_wt m2).mono fun ω hω => ?_)))
      (hT ℂ HField latLaw (latA γ) C (ae_of_all _ (latA_zero γ)) (fun x => (measurable_latA γ (meas_bd ℂ x)).aemeasurable)
        (h1 γ m1) c hc γ m3 K A hK)
    exact congrArg (· ^ q) (hω c A hA)
  refine ⟨q, max γ₁ 1, hq, ⟨le_max_right _ _, max_lt hγ₁.2 (by norm_num)⟩, ⟨2 * C * ∑' n, g (n + 0),
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hC) (lt_top_iff_ne_top.2 hg), fun γ hγ c hc =>
      key γ hγ c hc 0 univ MeasurableSet.univ (fun n hn => absurd hn (Nat.not_lt_zero n))⟩, fun η hη => ?_⟩
  obtain ⟨K, hK⟩ := tail_small hg hC hη
  exact ⟨K, fun γ hγ c hc => (key γ hγ c hc K _ (measurableSet_far ℂ K) (bands_far K)).trans hK⟩

/-- Moments of the length for all drifts in a bounded range: total and far away. -/
theorem le_moments {q γ₁ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hγ₁ : γ₁ ∈ Ico (1 : ℝ) 2) {C : ℝ≥0∞} (hC : C < ⊤)
    (h1 : ∀ γ ∈ Ioo γ₁ 2, ∀ x, ∫⁻ Y, latB γ Y (bd ℝ x) ^ q ∂latLaw ≤ C) (D : ℝ) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₁ 2, ∀ c ∈ Icc 0 D, ∫⁻ ω, leM γ c ω univ ^ q ∂stripNoiseLaw ≤ C) ∧
    ∀ η : ℝ≥0∞, 0 < η → ∃ K : ℕ, ∀ γ ∈ Ioo γ₁ 2, ∀ c ∈ Icc 0 D, ∫⁻ ω, leM γ c ω (far ℝ K) ^ q ∂stripNoiseLaw ≤ η := by
  have hmem : ∀ γ ∈ Ioo γ₁ 2, γ ∈ Ioo (0 : ℝ) 2 := fun γ h => ⟨one_pos.trans_le (hγ₁.1.trans h.1.le), h.2⟩
  obtain ⟨g, hg, hT⟩ := band_tail hq hq1 (half_pos one_pos) D
  have key : ∀ γ ∈ Ioo γ₁ 2, ∀ c ∈ Icc 0 D, ∀ (K : ℕ) (A : Set ℝ), MeasurableSet A →
      (∀ n < K, ∀ e, bd ℝ (S04C1.unitBand e n) ∩ A = ∅) →
      ∫⁻ ω, leM γ c ω A ^ q ∂stripNoiseLaw ≤ 2 * C * ∑' n, g (n + K) := fun γ hγ c hc K A hA hK => by
    refine le_trans (le_of_eq (lintegral_congr_ae ((le_wt (hmem γ hγ)).mono fun ω hω => ?_)))
      (hT ℝ HField latLaw (latB γ) C (ae_of_all _ (latB_zero γ)) (fun x => (measurable_latB γ (meas_bd ℝ x)).aemeasurable)
        (h1 γ hγ) c hc (γ / 2) (by linarith [hγ.1, hγ₁.1]) K A hK)
    exact congrArg (· ^ q) (hω c A hA)
  refine ⟨⟨2 * C * ∑' n, g (n + 0), ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hC) (lt_top_iff_ne_top.2 hg),
    fun γ hγ c hc => key γ hγ c hc 0 univ MeasurableSet.univ (fun n hn => absurd hn (Nat.not_lt_zero n))⟩, fun η hη => ?_⟩
  obtain ⟨K, hK⟩ := tail_small hg hC hη
  exact ⟨K, fun γ hγ c hc => (key γ hγ c hc K _ (measurableSet_far ℝ K) (bands_far K)).trans hK⟩

end CriticalFK.P283
