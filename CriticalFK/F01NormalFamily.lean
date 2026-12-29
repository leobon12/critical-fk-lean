import QuantumZipper.Proofs.Complex.KoebeDistortion
import QuantumZipper.Proofs.Complex.BasicsMontel
import QuantumZipper.Proofs.Complex.BasicsHurwitz

/-! Compactness of univalent disk maps with a fixed value and derivative. -/

noncomputable section
open Set Metric Filter Topology

namespace CriticalFK.F01

theorem normalized_univalent_bounded {F : ℕ → ℂ → ℂ} {d : ℂ}
    (hF : ∀ n, DifferentiableOn ℂ (F n) (ball 0 1))
    (hi : ∀ n, InjOn (F n) (ball 0 1)) (h0 : ∀ n, F n 0 = 0)
    (hd : ∀ n, deriv (F n) 0 = d)
    {K : Set ℂ} (hK : K ⊆ ball 0 1) (hc : IsCompact K) :
    ∃ M : ℝ, ∀ n, ∀ z ∈ K, ‖F n z‖ ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ _ h => False.elim h⟩
  obtain ⟨a, ha, hmax⟩ := hc.exists_isMaxOn hne continuous_norm.continuousOn
  have ha1 : ‖a‖ < 1 := by simpa using hK ha
  refine ⟨‖a‖ * (‖d‖ * (1 - ‖a‖) ^ (-QuantumZipper.CA.Koebe.koebeDistExp)), ?_⟩
  intro n z hz
  have hg := QuantumZipper.CA.Koebe.norm_sub_le_growth_global (hF n) (hi n) (hK hz)
  simp only [h0 n, sub_zero, dist_zero_right, hd n, div_one] at hg
  refine hg.trans ?_
  have hzmax : ‖z‖ ≤ ‖a‖ := hmax hz
  have hz1 : ‖z‖ < 1 := hzmax.trans_lt ha1
  have hp : (1 - ‖z‖) ^ (-QuantumZipper.CA.Koebe.koebeDistExp) ≤
      (1 - ‖a‖) ^ (-QuantumZipper.CA.Koebe.koebeDistExp) := by
    apply Real.rpow_le_rpow_of_nonpos
    · linarith
    · linarith
    · linarith [QuantumZipper.CA.Koebe.koebeDistExp_pos]
  exact mul_le_mul hzmax (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)) (norm_nonneg _)

theorem normalized_univalent_montel {F : ℕ → ℂ → ℂ} {d : ℂ}
    (hF : ∀ n, DifferentiableOn ℂ (F n) (ball 0 1))
    (hi : ∀ n, InjOn (F n) (ball 0 1)) (h0 : ∀ n, F n 0 = 0)
    (hd : ∀ n, deriv (F n) 0 = d) :
    ∃ (t : ℕ → ℕ) (f : ℂ → ℂ), StrictMono t ∧
      DifferentiableOn ℂ f (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun n => F (t n)) f atTop (ball 0 1) :=
  QuantumZipper.CA.montel isOpen_ball hF
    (fun _ hK hc => normalized_univalent_bounded hF hi h0 hd hK hc)

theorem normalized_univalent_limit {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {d : ℂ}
    (hF : ∀ n, DifferentiableOn ℂ (F n) (ball 0 1))
    (hi : ∀ n, InjOn (F n) (ball 0 1)) (h0 : ∀ n, F n 0 = 0)
    (hd : ∀ n, deriv (F n) 0 = d) (hd0 : d ≠ 0)
    (hl : TendstoLocallyUniformlyOn F f atTop (ball 0 1)) :
    DifferentiableOn ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧
      f 0 = 0 ∧ deriv f 0 = d := by
  have hz : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have hf := hl.differentiableOn (Eventually.of_forall hF) isOpen_ball
  have hf0 : f 0 = 0 := tendsto_nhds_unique (hl.tendsto_at hz)
    (by simpa only [h0] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0)))
  have hfd : deriv f 0 = d := tendsto_nhds_unique
    ((hl.deriv (Eventually.of_forall hF) isOpen_ball).tendsto_at hz)
    (by simpa only [Function.comp_apply, hd] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => d) atTop (𝓝 d)))
  refine ⟨hf, QuantumZipper.CA.hurwitz_injOn isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected hF hi hl ?_, hf0, hfd⟩
  rintro ⟨c, hc⟩
  have he : f =ᶠ[𝓝 0] fun _ => c := by
    filter_upwards [isOpen_ball.mem_nhds hz] with z hz
    exact hc hz
  have : deriv f 0 = 0 := (hasDerivAt_const (0 : ℂ) c).congr_of_eventuallyEq he |>.deriv
  exact hd0 (hfd.symm.trans this)

end CriticalFK.F01
