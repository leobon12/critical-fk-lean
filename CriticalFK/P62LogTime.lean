import CriticalFK.P62Basic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62
open S01 S31

theorem exists_admissible {z : ℂ} {r : ℝ} (hr : 0 < r) {K : Set ℂ}
    (hK : IsCompact K) (hKD : K ⊆ Metric.ball z r) : ∃ t₀, Admissible z r K t₀ := by
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open Metric.isOpen_ball hKD
  have ht : Tendsto (fun t : ℝ => 2 * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2
  obtain ⟨t₀, h₀, he⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (ht.eventually (gt_mem_nhds hδ))).exists
  refine ⟨t₀, hr, hK, hKD, h₀, fun x hx => ?_⟩
  exact (Metric.closedBall_subset_closedBall he.le).trans
    ((Metric.closedBall_subset_cthickening hx δ).trans hδK)

theorem weighted_sub (f : C(ℂ, ℝ)) (N : ℂ → ℝ)
    (hp : Integrable (fun x => positive f x * N x) volume)
    (hn : Integrable (fun x => negative f x * N x) volume) :
    Integrable (fun x => f x * N x) volume ∧
    (∫ x, f x * N x) = (∫ x, positive f x * N x) - ∫ x, negative f x * N x := by
  have he : (fun x => f x * N x) =
      (fun x => positive f x * N x - negative f x * N x) := by
    funext x
    rw [← sub_mul, positive_sub_negative]
  rw [he]
  exact ⟨hp.sub hn, integral_sub hp hn⟩

theorem mass_signed_eventually (hA : S31.A3_Masses) {z : ℂ} {r : ℝ}
    (hr : 0 < r) {f : C(ℂ, ℝ)} (hf : TestIn (diskWindow z r) f) :
    ∀ᶠ T : ℝ in atTop, ∀ᵐ h ∂diskLaw z r,
      Integrable (fun x => f x * ((2 * T - circle h x T) * exponential 2 T h x)) volume ∧
      derivMass T f h = derivMass T (positive f) h - derivMass T (negative f) h ∧
      addMass 0 T f h = addMass 0 T (positive f) h - addMass 0 T (negative f) h := by
  obtain ⟨t₀, hAd⟩ := exists_admissible hr hf.1 hf.2
  filter_upwards [eventually_ge_atTop t₀] with T hT
  have hM := ((hA z r (tsupport f) t₀ hAd 1 zero_lt_one).2
    t₀ le_rfl T hT 0 ⟨le_rfl, zero_le_one⟩).2
  have hpf : NonnegTest (tsupport f) (positive f) :=
    ⟨positive_tsupport f, positive_nonneg f⟩
  have hnf : NonnegTest (tsupport f) (negative f) :=
    ⟨negative_tsupport f, negative_nonneg f⟩
  have hpd := (hM (positive f) hpf
    (fun h x => (2 * T - circle h x T) * exponential 2 T h x) (by simp)).2.1
  have hnd := (hM (negative f) hnf
    (fun h x => (2 * T - circle h x T) * exponential 2 T h x) (by simp)).2.1
  have hpa := (hM (positive f) hpf (exponential (2 - 0) T) (by simp)).2.1
  have hna := (hM (negative f) hnf (exponential (2 - 0) T) (by simp)).2.1
  filter_upwards [hpd, hnd, hpa, hna] with h hpd hnd hpa hna
  exact ⟨(weighted_sub f _ hpd hnd).1, (weighted_sub f _ hpd hnd).2,
    (weighted_sub f _ hpa hna).2⟩

theorem signed_near (hE : S31.E1_Existence) {z : ℂ} {r : ℝ} (hr : 0 < r) :
    LocalWeakInProbability (diskLaw z r) (𝓝[<] (2 : ℝ)) (diskWindow z r)
      (fun γ h => normalizedChaos γ h) (diskChaos z r) := by
  intro f hf
  have hC := diskCandidate_of hE z r hr
  have hp := hC.2.2 (tsupport f) hf.1 hf.2 (positive f)
    ⟨positive_tsupport f, positive_nonneg f⟩
  have hn := hC.2.2 (tsupport f) hf.1 hf.2 (negative f)
    ⟨negative_tsupport f, negative_nonneg f⟩
  have he : (fun h => (∫ x, positive f x ∂diskChaos z r h) -
      ∫ x, negative f x ∂diskChaos z r h) =ᵐ[diskLaw z r]
      (fun h => ∫ x, f x ∂diskChaos z r h) := by
    filter_upwards [hC.2.1] with h hh
    exact (integral_test_sub hh hf).symm
  refine ⟨fun γ => (measurable_normalized_integral γ hf).aemeasurable,
    (hp.1.sub hn.1).congr he, ?_⟩
  apply (inMeasure_sub hp.2.2.2 hn.2.2.2).congr' _ he
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact ae_of_all _ fun h => by
    dsimp only
    rw [integral_normalized_of_lt hγ, integral_test_sub (qArea_local γ h) hf]
    ring

theorem signed_log_limits (hA : S31.A3_Masses) (hE : S31.E1_Existence)
    (hSH : S31.E3_SH) {z : ℂ} {r : ℝ} (hr : 0 < r)
    {f : C(ℂ, ℝ)} (hf : TestIn (diskWindow z r) f) :
    TendstoInMeasure (diskLaw z r) (fun T => derivMass T f) atTop
      (fun h => ∫ x, f x ∂diskChaos z r h) ∧
    TendstoInMeasure (diskLaw z r) (fun T h => Real.sqrt T * addMass 0 T f h) atTop
      (fun h => Real.sqrt (2 / Real.pi) * ∫ x, f x ∂diskChaos z r h) ∧
    TendstoInMeasure (diskLaw z r) (fun T => addMass 0 T f) atTop (fun _ => 0) := by
  have hC := diskCandidate_of hE z r hr
  have hpf : NonnegTest (tsupport f) (positive f) :=
    ⟨positive_tsupport f, positive_nonneg f⟩
  have hnf : NonnegTest (tsupport f) (negative f) :=
    ⟨negative_tsupport f, negative_nonneg f⟩
  have hp := hC.2.2 (tsupport f) hf.1 hf.2 (positive f) hpf
  have hn := hC.2.2 (tsupport f) hf.1 hf.2 (negative f) hnf
  have hsplit := mass_signed_eventually hA hr hf
  have he : (fun h => (∫ x, positive f x ∂diskChaos z r h) -
      ∫ x, negative f x ∂diskChaos z r h) =ᵐ[diskLaw z r]
      (fun h => ∫ x, f x ∂diskChaos z r h) := by
    filter_upwards [hC.2.1] with h hh
    exact (integral_test_sub hh hf).symm
  refine ⟨(inMeasure_sub hp.2.1 hn.2.1).congr' ?_ he,
    (inMeasure_sub hp.2.2.1 hn.2.2.1).congr' ?_ ?_, ?_⟩
  · filter_upwards [hsplit] with T hT
    exact hT.mono fun h hh => hh.2.1.symm
  · filter_upwards [hsplit] with T hT
    filter_upwards [hT] with h hh
    rw [hh.2.2, mul_sub]
  · filter_upwards [he] with h hh
    rw [← mul_sub, hh]
  · have hp0 := (hSH z r hr (tsupport f) hf.1 hf.2 (positive f) hpf).2.2
    have hn0 := (hSH z r hr (tsupport f) hf.1 hf.2 (negative f) hnf).2.2
    apply (inMeasure_sub hp0 hn0).congr' _ (ae_of_all _ fun _ => sub_self _)
    filter_upwards [hsplit] with T hT
    exact hT.mono fun h hh => hh.2.2.symm

end CriticalFK.P62
