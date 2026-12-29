import CriticalFK.P1949Ref

/-! P1949: elementary limits. Uniform continuity on the compact set of (source, places); the average over the p slots against the integral. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P1949
open I01 P1768

abbrev Ring := ℕ → ℂ

theorem uniform_test (F : (ℝ × Ring) →ᵇ ℝ) {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ∀ L M : Ring,
    (∀ k, ‖L k‖ ≤ 1) → (∀ k, ‖M k‖ ≤ 1) → |x - y| ≤ δ → (∀ k, ‖L k - M k‖ ≤ δ) → |F (x,L) - F (y,M)| ≤ η := by
  by_contra hcon
  push Not at hcon
  choose x hx y hy L M hL hM hxy hLM hF using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hK : IsCompact (Icc (0:ℝ) 1 ×ˢ (univ.pi fun _ : ℕ => Metric.closedBall (0:ℂ) 1)) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  obtain ⟨⟨x0,L0⟩,-,φ,hφ,hlim⟩ := hK.tendsto_subseq (x := fun n => (x n,L n)) fun n =>
    ⟨hx n,fun k _ => by simpa using hL n k⟩
  have h0 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have h1 : Tendsto (fun n => x (φ n)) atTop (𝓝 x0) := (continuous_fst.tendsto _).comp hlim
  have h2 : Tendsto (fun n => L (φ n)) atTop (𝓝 L0) := (continuous_snd.tendsto _).comp hlim
  have h3 : Tendsto (fun n => y (φ n)) atTop (𝓝 x0) := by
    refine h1.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0)
    rw [Real.dist_eq]; exact hxy _
  have h4 : Tendsto (fun n => M (φ n)) atTop (𝓝 L0) := by
    refine tendsto_pi_nhds.2 fun k => ((tendsto_pi_nhds.1 h2) k).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0)
    rw [dist_eq_norm]; exact hLM _ k
  have h5 := ((F.continuous.tendsto _).comp (h1.prodMk_nhds h2)).sub ((F.continuous.tendsto _).comp (h3.prodMk_nhds h4))
  rw [sub_self] at h5
  have h6 := h5.abs
  rw [abs_zero] at h6
  have := (h6.eventually (gt_mem_nhds hη)).exists
  obtain ⟨n,hn⟩ := this
  exact absurd hn (not_lt.2 (hF (φ n)).le)

instance seedLaw_prob : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩

theorem seed_ae : ∀ᵐ v ∂seedLaw, v ∈ Ico (0:ℝ) 1 := ae_restrict_mem measurableSet_Ico

theorem seeds_fair : ∀ᵐ s ∂seedsLaw, Fair s := ae_all_iff.2 fun k =>
  (measurePreserving_eval_infinitePi (fun _ : SeedKey => seedLaw) k).quasiMeasurePreserving.ae seed_ae

/-- The average over the slots is the integral over the slot of a fair seed. -/
theorem slot_average {p : ℕ} (hp : 0 < p) (g : ℕ → ℝ) :
    ∫ v, g ⌊v * p⌋₊ ∂seedLaw = (1 / p : ℝ) * ∑ l ∈ Finset.range p, g l := by
  have hN : (0:ℝ) < p := by exact_mod_cast hp
  let S : ℕ → Set ℝ := fun l => Ico ((l:ℝ) / p) (((l:ℝ) + 1) / p)
  have hS : ∀ l, ∀ v ∈ S l, ⌊v * p⌋₊ = l := fun l v hv => by
    have h1 := (div_le_iff₀ hN).1 hv.1
    have h2 := (lt_div_iff₀ hN).1 hv.2
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg l).trans h1)).2 ⟨h1,h2⟩
  have hU : (⋃ l ∈ Finset.range p, S l) = Ico (0:ℝ) 1 := by
    ext v
    simp only [mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨l,hl,hv⟩
      have h3 : ((l:ℝ) + 1) ≤ p := by exact_mod_cast hl
      exact ⟨(by positivity : (0:ℝ) ≤ (l:ℝ) / p).trans hv.1,hv.2.trans_le ((div_le_one hN).2 h3)⟩
    · intro hv
      have h0 : 0 ≤ v * p := mul_nonneg hv.1 hN.le
      refine ⟨⌊v * p⌋₊,(Nat.floor_lt h0).2 (by nlinarith [hv.2]),(div_le_iff₀ hN).2 (Nat.floor_le h0),(lt_div_iff₀ hN).2 (Nat.lt_floor_add_one _)⟩
  unfold seedLaw
  have hi : ∀ l, IntegrableOn (fun v : ℝ => g ⌊v * p⌋₊) (S l) volume := fun l =>
    (integrableOn_const (C := g l) (by simp [S])).congr_fun (fun v hv => by dsimp only; rw [hS l v hv]) measurableSet_Ico
  rw [← hU, integral_biUnion_finset _ (fun l _ => measurableSet_Ico) ?_ fun l _ => hi l, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ => g l) fun v hv => by dsimp only; rw [hS l v hv]]
    rw [setIntegral_const, smul_eq_mul]
    congr 1
    simp only [S, Real.volume_real_Ico]
    rw [← sub_div, add_sub_cancel_left, max_eq_left (by positivity)]
  · intro l _ m _ hlm
    exact disjoint_left.2 fun v h1 h2 => hlm ((hS l v h1).symm.trans (hS m v h2))

/-- Cutoff: 0 up to ε, then up to 1. -/
def cut (ε t : ℝ) : ℝ := min 1 (max 0 (t / ε - 1))

theorem cut_continuous (ε : ℝ) : Continuous (cut ε) := by unfold cut; fun_prop
theorem cut_nonneg (ε t : ℝ) : 0 ≤ cut ε t := le_min zero_le_one (le_max_left _ _)
theorem cut_le (ε t : ℝ) : cut ε t ≤ 1 := min_le_left _ _
theorem cut_zero {ε t : ℝ} (hε : 0 < ε) (h : t ≤ ε) : cut ε t = 0 := by
  have : t / ε ≤ 1 := (div_le_one hε).2 h
  unfold cut; rw [max_eq_left (by linarith), min_eq_right zero_le_one]
theorem cut_limit (t : ℝ) : Tendsto (fun n : ℕ => cut (1 / ((n:ℝ) + 1)) t) atTop (𝓝 (if 0 < t then 1 else 0)) := by
  split_ifs with ht
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N,hN⟩ := exists_nat_ge (2 / t)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : 2 ≤ t * ((n:ℝ) + 1) := by
      have h2 : (N:ℝ) ≤ n := by exact_mod_cast hn
      have := (div_le_iff₀ ht).1 hN
      nlinarith
    unfold cut
    rw [div_div_eq_mul_div, div_one, max_eq_right (by linarith), min_eq_left (by linarith)]
  · refine tendsto_const_nhds.congr fun n => (cut_zero (by positivity) ?_).symm
    exact (not_lt.1 ht).trans (by positivity)

end CriticalFK.P1949
