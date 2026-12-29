import IGBlueprint.Lib.N36_3Change

/-! P110: a normalized holomorphic map of the disk which is an automorphism
followed by a map close to the identity is itself close to the identity. -/
noncomputable section
open Set Filter Topology Complex Metric
namespace CriticalFK.P110
open IGBlueprint.Lib.N36_3 (diskMob disk_automorphism mem_D_iff)

theorem diskMob_near {a y : ℂ} (ha : ‖a‖ ≤ 1 / 2) (hy : ‖y‖ < 1) :
    ‖diskMob a y - y‖ ≤ 4 * ‖a‖ := by
  have hd : 1 - (starRingEnd ℂ) a * y ≠ 0 :=
    IGBlueprint.Lib.N36_3.diskMob_den (by linarith) hy.le
  have h1 : 1 / 2 ≤ ‖1 - (starRingEnd ℂ) a * y‖ := by
    have h2 := norm_sub_norm_le (1 : ℂ) ((starRingEnd ℂ) a * y)
    rw [norm_one, norm_mul, RCLike.norm_conj] at h2
    nlinarith [norm_nonneg a, norm_nonneg y]
  have e : diskMob a y - y = ((starRingEnd ℂ) a * y ^ 2 - a) / (1 - (starRingEnd ℂ) a * y) := by
    rw [diskMob, div_sub' hd]; congr 1; ring
  rw [e, norm_div, div_le_iff₀ (by linarith)]
  have h3 : ‖(starRingEnd ℂ) a * y ^ 2 - a‖ ≤ 2 * ‖a‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, RCLike.norm_conj, norm_pow]
    have : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hy.le
    nlinarith [norm_nonneg a]
  nlinarith [norm_nonneg a]

theorem near_id {φ G A : ℂ → ℂ} {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hA : DifferentiableOn ℂ A IGBlueprint.D) (hAb : BijOn A IGBlueprint.D IGBlueprint.D)
    (hG : ∀ z ∈ IGBlueprint.D, ‖G z - z‖ ≤ ε) (hφ : ∀ z ∈ IGBlueprint.D, φ z = G (A z))
    (hφd : DifferentiableOn ℂ φ IGBlueprint.D) (h0 : φ 0 = 0)
    (hi : (deriv φ 0).im = 0) (hr : 0 < (deriv φ 0).re) :
    ∀ z ∈ IGBlueprint.D, ‖φ z - z‖ ≤ 25 * ε := by
  have h00 : (0 : ℂ) ∈ IGBlueprint.D := mem_D_iff.2 (by simp)
  obtain ⟨a, ha, hAa⟩ := hAb.surjOn h00
  obtain ⟨l, hl, hf⟩ := disk_automorphism hA hAb ha hAa
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hG 0 h00)
  have hna : ‖a‖ ≤ ε := by
    have h1 := hG _ (hAb.mapsTo h00)
    rw [← hφ 0 h00, h0, zero_sub, norm_neg, hf 0 h00] at h1
    simpa [diskMob, hl] using h1
  have h5 : ∀ z ∈ IGBlueprint.D, ‖φ z - l * z‖ ≤ 5 * ε := fun z hz => by
    have h1 := hG _ (hAb.mapsTo hz)
    have h2 : ‖A z - l * z‖ ≤ 4 * ε := by
      rw [hf z hz, ← mul_sub, norm_mul, hl, one_mul]
      exact (diskMob_near (hna.trans hε) (mem_D_iff.1 hz)).trans (by linarith)
    rw [hφ z hz]
    calc ‖G (A z) - l * z‖ = ‖(G (A z) - A z) + (A z - l * z)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hopen : IsOpen IGBlueprint.D := isOpen_ball
  have hd0 : DifferentiableAt ℂ φ 0 := hφd.differentiableAt (hopen.mem_nhds h00)
  have hder : ‖deriv φ 0 - l‖ ≤ 10 * ε := by
    have h1 : deriv (fun z => φ z - l * z) 0 = deriv φ 0 - l := by
      have h2 := hd0.hasDerivAt.sub ((hasDerivAt_id (0 : ℂ)).const_mul l)
      rw [mul_one] at h2
      exact h2.deriv
    rw [← h1]
    have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ IGBlueprint.D := fun z hz =>
      mem_D_iff.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hz) (by norm_num))
    have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ)) (R := 1 / 2)
      (C := 5 * ε) (f := fun z => φ z - l * z) (by norm_num) ?_
      (fun z hz => h5 z (hsub (sphere_subset_closedBall hz)))
    · linarith [show 5 * ε / (1 / 2) = 10 * ε by ring]
    · refine DifferentiableOn.diffContOnCl ?_
      refine (DifferentiableOn.sub (hφd.mono ?_) (by fun_prop))
      exact (closure_ball_subset_closedBall).trans hsub
  have hc : deriv φ 0 = ((deriv φ 0).re : ℂ) := by
    apply Complex.ext <;> simp [hi]
  have hl1 : ‖l - 1‖ ≤ 20 * ε := by
    set c := (deriv φ 0).re
    rw [hc] at hder
    have h1 : |c - 1| ≤ 10 * ε := by
      have := abs_norm_sub_norm_le (c : ℂ) l
      rw [hl, Complex.norm_real, Real.norm_of_nonneg hr.le] at this
      exact this.trans hder
    have h2 : ‖(c : ℂ) - 1‖ ≤ 10 * ε := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]; exact h1
    calc ‖l - 1‖ = ‖((c : ℂ) - 1) - ((c : ℂ) - l)‖ := by ring_nf
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
  intro z hz
  calc ‖φ z - z‖ = ‖(φ z - l * z) + (l - 1) * z‖ := by ring_nf
    _ ≤ ‖φ z - l * z‖ + ‖(l - 1) * z‖ := norm_add_le _ _
    _ ≤ 5 * ε + 20 * ε := by
      refine add_le_add (h5 z hz) ?_
      rw [norm_mul]
      nlinarith [norm_nonneg (l - 1), (mem_D_iff.1 hz).le, norm_nonneg z]
    _ = _ := by ring

end CriticalFK.P110
