import CriticalFK.P62BoundaryMeasure

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62.Boundary
open S32

theorem weighted_sub (f : C(ℝ, ℝ)) (N : ℝ → ℝ)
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

theorem mass_signed_eventually (hA : S32.C0_Masses) {z : ℝ} {r : ℝ}
    (hR : S32.R_Preparation) (hr : 0 < r) {f : C(ℝ, ℝ)} (hf : TestIn (edgeInterval z r) f) :
    ∀ᶠ T : ℝ in atTop, ∀ᵐ h ∂S01.diskLaw z r,
      Integrable (fun x => f x * ((criticalExponent * T - circle h x T) * exponential criticalExponent T h x)) volume ∧
      derivMass T f h = derivMass T (positive f) h - derivMass T (negative f) h ∧
      addMass 0 T f h = addMass 0 T (positive f) h - addMass 0 T (negative f) h := by
  obtain ⟨t₀, hAd, -⟩ := (hR z r hr).2.2.2 (tsupport f) hf.1 hf.2
  filter_upwards [eventually_ge_atTop t₀] with T hT
  have hM := ((hA z r (tsupport f) t₀ hAd 1 zero_lt_one).2
    t₀ le_rfl T hT 0 ⟨le_rfl, gapMax_mem.1.le⟩).2
  have hpf : NonnegTest (tsupport f) (positive f) :=
    ⟨positive_tsupport f, positive_nonneg f⟩
  have hnf : NonnegTest (tsupport f) (negative f) :=
    ⟨negative_tsupport f, negative_nonneg f⟩
  have hpd := (hM (positive f) hpf
    (fun h x => (criticalExponent * T - circle h x T) * exponential criticalExponent T h x) (by simp)).2.1
  have hnd := (hM (negative f) hnf
    (fun h x => (criticalExponent * T - circle h x T) * exponential criticalExponent T h x) (by simp)).2.1
  have hpa := (hM (positive f) hpf (exponential (criticalExponent - 0) T) (by simp)).2.1
  have hna := (hM (negative f) hnf (exponential (criticalExponent - 0) T) (by simp)).2.1
  filter_upwards [hpd, hnd, hpa, hna] with h hpd hnd hpa hna
  exact ⟨(weighted_sub f _ hpd hnd).1, (weighted_sub f _ hpd hnd).2,
    (weighted_sub f _ hpa hna).2⟩

theorem signed_log_limits (hA : S32.C0_Masses) (hE : S32.E1_Existence)
    (hSH : S32.E3_SH) (hR : S32.R_Preparation) {z : ℝ} {r : ℝ} (hr : 0 < r)
    {f : C(ℝ, ℝ)} (hf : TestIn (edgeInterval z r) f) :
    TendstoInMeasure (S01.diskLaw z r) (fun T => derivMass T f) atTop
      (fun h => ∫ x, f x ∂diskChaos z r h) ∧
    TendstoInMeasure (S01.diskLaw z r) (fun T h => Real.sqrt T * addMass 0 T f h) atTop
      (fun h => Real.sqrt (2 / Real.pi) * ∫ x, f x ∂diskChaos z r h) ∧
    TendstoInMeasure (S01.diskLaw z r) (fun T => addMass 0 T f) atTop (fun _ => 0) := by
  have hC := diskCandidate_of hE z r hr
  have hpf : NonnegTest (tsupport f) (positive f) :=
    ⟨positive_tsupport f, positive_nonneg f⟩
  have hnf : NonnegTest (tsupport f) (negative f) :=
    ⟨negative_tsupport f, negative_nonneg f⟩
  have hp := hC.2.2 (tsupport f) hf.1 hf.2 (positive f) hpf
  have hn := hC.2.2 (tsupport f) hf.1 hf.2 (negative f) hnf
  have hsplit := mass_signed_eventually hA hR hr hf
  have he : (fun h => (∫ x, positive f x ∂diskChaos z r h) -
      ∫ x, negative f x ∂diskChaos z r h) =ᵐ[S01.diskLaw z r]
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

end CriticalFK.P62.Boundary
