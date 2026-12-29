import CriticalFK.P98LocalArea
import CriticalFK.P98LocalEdge
import CriticalFK.P98Bands
import MoT.S24N15C

/-! P98: the area and the boundary measure of the disk are weighted measures of the lateral field on the half-plane. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P98
open CriticalFK.S04 (drift stripNoiseLaw StripNoise StripField stripShape)
open MoT.S04C1 (wt bd)

/-- The normalized area measure of the lateral field. -/
def latA (γ : ℝ) (Y : HField) : Measure ℂ := S01.normalizedChaos γ (latField γ Y)

/-- The normalized boundary measure of the lateral field. -/
def latB (γ : ℝ) (Y : HField) : Measure ℝ := (ENNReal.ofReal (2 - γ))⁻¹ • qLen γ (latField γ Y)

/-- The boundary measure of the disk, on the real line. -/
def lenB (γ : ℝ) (ω : StripNoise) : Measure ℝ := S04.boundaryBelow γ {0}ᶜ (hlf γ ω)

theorem hat_log_cont {ω : StripNoise} (hω : ∀ a, Continuous (hat 2 a ω.1)) (a : ℝ) :
    ContinuousOn (fun z : ℂ => hat 2 a ω.1 (Real.log ‖z‖)) (points hWin ∪ onLine {0}ᶜ) :=
  (hω a).comp_continuousOn (ContinuousOn.log continuous_norm.continuousOn fun z hz h0 =>
    S03A6B.half_ne0 (norm_eq_zero.1 h0 ▸ hz))

theorem hlf_lat : ∀ᵐ ω ∂stripNoiseLaw, ∀ γ, hlf γ ω =
    latField γ ω.2 + regular hWin fun z => hat 2 (drift γ) ω.1 (Real.log ‖z‖) := by
  filter_upwards [hlf_eq, hat_continuous] with ω h1 hω γ
  have c1 := (hat_log_cont hω (drift γ)).mono (subset_union_left (t := onLine {0}ᶜ))
  have c2 : ContinuousOn (S03A6B.lg γ) (points hWin) := S03A6B.lg_cont S03A6B.half_ne0'
  rw [h1 γ, S03A6B.latField_eq, add_assoc, ← S03S2.reg_add (S03S2.loc_cont c2) (S03S2.loc_cont c1)]
  congr 1
  refine S03S2.reg_congr fun z _ => ?_
  simp only [rad, S03A6B.lg]
  ring

theorem noise_snd {p : HField → Prop} (h : ∀ᵐ Y ∂latLaw, p Y) : ∀ᵐ ω ∂stripNoiseLaw, p ω.2 :=
  Measure.quasiMeasurePreserving_snd.ae h

theorem exp_image (A : Set ℂ) : Complex.exp '' (Complex.exp ⁻¹' A ∩ points quantumStrip) = A ∩ points hWin := by
  ext z
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, S06O2.conf_exp.maps h2⟩
  · rintro ⟨h1, h2⟩
    have h3 : z ≠ 0 := fun h => S03A6B.half_ne0' (h ▸ h2)
    exact ⟨Complex.log z, ⟨by rw [mem_preimage, Complex.exp_log h3]; exact h1, S06P9.conf_log.maps h2⟩, Complex.exp_log h3⟩

theorem strip_chart : ∀ᵐ ω ∂stripNoiseLaw, ∀ γ, stripShape γ ω = chg γ quantumStrip Complex.exp (hlf γ ω) := by
  filter_upwards [hat_continuous, hlf_eq] with ω hω h γ
  rw [h γ]
  exact (S06O2.chg_radField (hω (drift γ)) γ ω.2).symm

/-- The area of the disk. -/
theorem area_wt {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ ω ∂stripNoiseLaw, ∀ A : Set ℂ, MeasurableSet A →
    S04.stripArea γ (stripShape γ ω) (Complex.exp ⁻¹' A) = ∫⁻ z in A, wt (drift γ) γ ω.1 z ∂latA γ ω.2 := by
  filter_upwards [strip_chart, hlf_lat, hat_continuous, noise_snd (lat_area_good hγ)] with ω h1 h2 hω hY A hA
  have c1 := (hat_log_cont hω (drift γ)).mono (subset_union_left (t := onLine {0}ᶜ))
  obtain ⟨g1, g2⟩ := S03A2M.area_add hγ (lat_good hγ hY) c1
  rw [S04.stripArea, ite_eq_right hγ.2.ne, h1 γ, h2 γ]
  show _ * qArea γ _ _ = _
  rw [area_points, (S03A4.area_chart hγ g1 S06O2.conf_exp).2 _ inter_subset_right
    ((Complex.continuous_exp.measurable hA).inter quantumStrip.isOpen.measurableSet), exp_image, ← area_points, g2,
    withDensity_apply _ hA, latA, S01.normalizedChaos, Measure.restrict_smul, lintegral_smul_measure]
  rfl

/-- The length of the disk. -/
theorem len_wt {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ ω ∂stripNoiseLaw, ∀ A : Set ℝ, MeasurableSet A →
    lenB γ ω A = ∫⁻ x in A, wt (drift γ) (γ / 2) ω.1 x ∂latB γ ω.2 := by
  filter_upwards [hlf_lat, hat_continuous, noise_snd (lat_edge_good_ae hγ)] with ω h2 hω hY A hA
  have g2 := (A2d_of hγ S03A6B.flat0 (lat_edge_good hγ hY) (hat_log_cont hω (drift γ))).2
  show _ * edgeLen γ {0}ᶜ (hlf γ ω) A = _
  rw [h2 γ, g2, withDensity_apply _ hA, latB, Measure.restrict_smul, lintegral_smul_measure, S04C1.qLen_eq]
  simp only [wt, Complex.norm_real]
  rfl

theorem latA_zero (γ : ℝ) (Y : HField) : latA γ Y {0} = 0 := by
  show _ * qArea γ _ _ = 0
  rw [area_points, show ({0} : Set ℂ) ∩ points hWin = ∅ from
    eq_empty_of_forall_notMem fun z hz => S03A6B.half_ne0' (mem_singleton_iff.1 hz.1 ▸ hz.2), measure_empty, mul_zero]

theorem edge_off (γ : ℝ) {U : Window} (I : Set ℝ) (h : Fld U) : edgeLen γ I h Iᶜ = 0 := by
  unfold edgeLen
  split_ifs with H
  · exact H.choose_spec.1
  · simp

theorem latB_zero (γ : ℝ) (Y : HField) : latB γ Y {0} = 0 := by
  have h := edge_off γ {0}ᶜ (latField γ Y)
  rw [compl_compl] at h
  show _ * qLen γ _ _ = 0
  rw [S04C1.qLen_eq, h, mul_zero]

/-- The set in the strip which corresponds to compact sets. -/
def core (K θ : ℝ) : Set ℂ := {z | |z.re| ≤ K ∧ 0 ≤ z.im ∧ z.im ≤ Real.pi ∧ θ ≤ Real.sin z.im}

theorem core_closed (K θ : ℝ) : IsClosed (core K θ) :=
  (isClosed_le Complex.continuous_re.abs continuous_const).inter ((isClosed_le continuous_const Complex.continuous_im).inter
    ((isClosed_le Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const (Real.continuous_sin.comp Complex.continuous_im))))

theorem core_compact (K θ : ℝ) : IsCompact (core K θ) := by
  refine Metric.isCompact_of_isClosed_isBounded (core_closed K θ) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := K + Real.pi)).subset fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  have h1 := Complex.norm_le_abs_re_add_abs_im z
  have h2 : |z.im| ≤ Real.pi := abs_le.2 ⟨by linarith [hz.2.1, Real.pi_pos], hz.2.2.1⟩
  linarith [hz.1]

theorem core_strip {K θ : ℝ} (hθ : 0 < θ) : core K θ ⊆ points quantumStrip := by
  intro z hz
  have h1 : 0 < Real.sin z.im := hθ.trans_le hz.2.2.2
  refine S06O2.mem_strip.2 ⟨lt_of_le_of_ne hz.2.1 fun h => ?_, lt_of_le_of_ne hz.2.2.1 fun h => ?_⟩
  · rw [← h, Real.sin_zero] at h1; exact lt_irrefl _ h1
  · rw [h, Real.sin_pi] at h1; exact lt_irrefl _ h1

/-- Points far from the unit circle, in the logarithmic scale. -/
def far (E : Type) [Norm E] (K : ℝ) : Set E := {x | K < |Real.log ‖x‖|}

theorem measurableSet_far (E : Type) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] (K : ℝ) : MeasurableSet (far E K) :=
  measurableSet_lt measurable_const (Real.measurable_log.comp measurable_norm).abs

theorem core_compl {K θ : ℝ} : (core K θ)ᶜ ∩ points quantumStrip ⊆ Complex.exp ⁻¹' far ℂ K ∪ Complex.exp ⁻¹' flat θ := by
  rintro z ⟨h1, h2⟩
  obtain ⟨h3, h4⟩ := S06O2.mem_strip.1 h2
  by_cases h5 : |z.re| ≤ K
  · refine Or.inr ?_
    have h6 : Real.sin z.im < θ := not_le.1 fun h => h1 ⟨h5, h3.le, h4.le, h⟩
    show (Complex.exp z).im ≤ θ * ‖Complex.exp z‖
    rw [Complex.exp_im, Complex.norm_exp, mul_comm]
    exact mul_le_mul_of_nonneg_right h6.le (Real.exp_pos _).le
  · refine Or.inl ?_
    show K < |Real.log ‖Complex.exp z‖|
    rw [Complex.norm_exp, Real.log_exp]
    exact not_le.1 h5

theorem bands_far {E : Type} [NormedAddCommGroup E] (K : ℕ) : ∀ n < K, ∀ e, bd E (S04C1.unitBand e n) ∩ far E K = ∅ := by
  intro n hn e
  refine eq_empty_of_forall_notMem fun z hz => ?_
  have h1 := band_log' hz.1
  have h2 : (K : ℝ) < |Real.log ‖z‖| := hz.2
  have h3 : (n : ℝ) + 1 ≤ K := by exact_mod_cast hn
  have h4 : (0 : ℝ) ≤ n := n.cast_nonneg
  cases e
  · simp only [S04C1.unitBand, Bool.false_eq_true, ↓reduceIte] at h1
    have : |Real.log ‖z‖| ≤ K := abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
    linarith
  · simp only [S04C1.unitBand, ↓reduceIte] at h1
    have : |Real.log ‖z‖| ≤ K := abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
    linarith

end CriticalFK.P98
