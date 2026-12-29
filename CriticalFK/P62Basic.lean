import CriticalFK.S31
import MoT.S03A2M
import IGBlueprint.Lib.N76_1ScalarReadings

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62
open S01 S31

theorem inMeasure_sub {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter ι} {f g : ι → Ω → ℝ} {F G : Ω → ℝ}
    (hf : TendstoInMeasure P f l F) (hg : TendstoInMeasure P g l G) :
    TendstoInMeasure P (fun i ω => f i ω - g i ω) l (fun ω => F ω - G ω) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have h := (hf (ε / 2) (by positivity)).add (hg (ε / 2) (by positivity))
  simp only [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le)
  intro i
  apply (measure_mono (show {ω | ε ≤ ‖f i ω - g i ω - (F ω - G ω)‖} ⊆
      {ω | ε / 2 ≤ ‖f i ω - F ω‖} ∪ {ω | ε / 2 ≤ ‖g i ω - G ω‖} from ?_)).trans
    (measure_union_le _ _)
  intro ω hω
  by_contra hn
  simp only [mem_union, mem_setOf_eq, not_or, not_le] at hn
  have he : f i ω - g i ω - (F ω - G ω) =
      (f i ω - F ω) - (g i ω - G ω) := by ring
  have hb := norm_sub_le (f i ω - F ω) (g i ω - G ω)
  change ε ≤ ‖f i ω - g i ω - (F ω - G ω)‖ at hω
  rw [he] at hω
  linarith

def positive (f : C(ℂ, ℝ)) : C(ℂ, ℝ) := f ⊔ 0
def negative (f : C(ℂ, ℝ)) : C(ℂ, ℝ) := (-f) ⊔ 0

theorem positive_nonneg (f : C(ℂ, ℝ)) (x : ℂ) : 0 ≤ positive f x := le_max_right _ _
theorem negative_nonneg (f : C(ℂ, ℝ)) (x : ℂ) : 0 ≤ negative f x := le_max_right _ _

theorem positive_sub_negative (f : C(ℂ, ℝ)) (x : ℂ) :
    positive f x - negative f x = f x := by
  change max (f x) 0 - max (-f x) 0 = f x
  by_cases h : 0 ≤ f x
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  · have hn : f x ≤ 0 := le_of_not_ge h
    rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]; ring

theorem positive_tsupport (f : C(ℂ, ℝ)) : tsupport (positive f) ⊆ tsupport f := by
  apply closure_mono
  intro x hx
  contrapose! hx
  simp only [Function.mem_support, not_not] at hx ⊢
  change max (f x) 0 = 0
  rw [hx, max_self]

theorem negative_tsupport (f : C(ℂ, ℝ)) : tsupport (negative f) ⊆ tsupport f := by
  apply closure_mono
  intro x hx
  contrapose! hx
  simp only [Function.mem_support, not_not] at hx ⊢
  change max (-f x) 0 = 0
  rw [hx, neg_zero, max_self]

theorem positive_test {U : Window} {f : C(ℂ, ℝ)} (hf : TestIn U f) :
    TestIn U (positive f) :=
  ⟨hf.1.of_isClosed_subset (isClosed_tsupport _) (positive_tsupport f),
    (positive_tsupport f).trans hf.2⟩

theorem negative_test {U : Window} {f : C(ℂ, ℝ)} (hf : TestIn U f) :
    TestIn U (negative f) :=
  ⟨hf.1.of_isClosed_subset (isClosed_tsupport _) (negative_tsupport f),
    (negative_tsupport f).trans hf.2⟩

theorem qArea_local (γ : ℝ) {U : Window} (h : Fld U) : LocalMeasure U (MoT.qArea γ h) := by
  classical
  unfold MoT.qArea
  split_ifs with H
  · exact ⟨H.choose_spec.1, H.choose_spec.2.1⟩
  · simp [LocalMeasure]

theorem integrable_test {U : Window} {μ : Measure ℂ} (hμ : LocalMeasure U μ)
    {f : C(ℂ, ℝ)} (hf : TestIn U f) : Integrable f μ :=
  MoT.S03A2.integrable_cc f.continuous hf.1 (Subset.refl _) (hμ.2 _ hf.1 hf.2)

theorem integral_test_sub {U : Window} {μ : Measure ℂ} (hμ : LocalMeasure U μ)
    {f : C(ℂ, ℝ)} (hf : TestIn U f) :
    (∫ x, f x ∂μ) = (∫ x, positive f x ∂μ) - ∫ x, negative f x ∂μ := by
  rw [← integral_sub (integrable_test hμ (positive_test hf))
    (integrable_test hμ (negative_test hf))]
  exact integral_congr_ae (ae_of_all _ fun x => (positive_sub_negative f x).symm)

theorem measurable_test_integral {Ω : Type*} [MeasurableSpace Ω] {U : Window}
    {M : Ω → Measure ℂ} (hM : Measurable M) (hlocal : ∀ ω, LocalMeasure U (M ω))
    {f : C(ℂ, ℝ)} (hf : TestIn U f) : Measurable (fun ω => ∫ x, f x ∂M ω) := by
  have hp := (Measure.measurable_lintegral f.continuous.measurable.ennreal_ofReal).comp hM
  have hn := (Measure.measurable_lintegral f.continuous.measurable.neg.ennreal_ofReal).comp hM
  have he : (fun ω => ∫ x, f x ∂M ω) =
      (fun ω => (∫⁻ x, ENNReal.ofReal (f x) ∂M ω).toReal -
        (∫⁻ x, ENNReal.ofReal (-f x) ∂M ω).toReal) :=
    funext fun ω => integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (integrable_test (hlocal ω) hf)
  rw [he]
  exact hp.ennreal_toReal.sub hn.ennreal_toReal

theorem measurable_qArea_integral (γ : ℝ) {U : Window} {f : C(ℂ, ℝ)}
    (hf : TestIn U f) : Measurable (fun h : Fld U => ∫ x, f x ∂MoT.qArea γ h) :=
  measurable_test_integral ((MoT.S03A2M.choice_borel γ).1 U).1 (qArea_local γ) hf

theorem integral_normalized (γ : ℝ) {U : Window} (h : Fld U) (f : C(ℂ, ℝ)) :
    (∫ x, f x ∂normalizedChaos γ h) =
      ((ENNReal.ofReal (2 * (2 - γ)))⁻¹).toReal * ∫ x, f x ∂MoT.qArea γ h := by
  exact integral_smul_measure _ _

theorem integral_normalized_of_lt {γ : ℝ} (hγ : γ < 2) {U : Window}
    (h : Fld U) (f : C(ℂ, ℝ)) :
    (∫ x, f x ∂normalizedChaos γ h) = (∫ x, f x ∂MoT.qArea γ h) / (2 * (2 - γ)) := by
  rw [integral_normalized, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith)]
  ring

theorem measurable_normalized_integral (γ : ℝ) {U : Window} {f : C(ℂ, ℝ)}
    (hf : TestIn U f) : Measurable (fun h : Fld U => ∫ x, f x ∂normalizedChaos γ h) := by
  simp_rw [integral_normalized]
  exact (measurable_qArea_integral γ hf).const_mul _

theorem measurable_derivative (ε : ℝ) {U : Window} (f : C(ℂ, ℝ)) :
    Measurable (fun h : Fld U => derivativePair h ε f) := by
  have hc : Measurable (fun p : Fld U × ℂ => quantumCircle p.1 p.2 ε) :=
    (Lib.N76_1Readings.measurable_quantumCircle U).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  exact (((f.continuous.measurable.comp measurable_snd).mul
    (measurable_const.sub hc)).mul_const (ε ^ 2) |>.mul (hc.const_mul 2).exp
    |>.stronglyMeasurable.integral_prod_right').measurable

end CriticalFK.P62
