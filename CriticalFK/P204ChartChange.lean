import CriticalFK.P204Boundary
import IGBlueprint.Lib.N23_1DiskTransition
import IGBlueprint.Lib.N36_3Change

/-! Directed boundary arcs do not depend on the selected conformal chart.
The boundary change has a continuous increasing lift of degree one. -/
noncomputable section
open Set Filter Topology Metric
open IGBlueprint hiding Wall
namespace CriticalFK.P204
open S10

theorem disk_transition_bijective {f g : SphereMap} {U : Region}
    (hf : Extended f disc U) (hg : Extended g disc U)
    {N : ℂ → ℂ} (hN : MapsTo N D D)
    (he : ∀ z ∈ D, f (pt (N z)) = g (pt z)) : BijOn N D D := by
  refine ⟨hN, ?_, ?_⟩
  · intro z hz w hw heq
    apply OnePoint.coe_injective
    apply hg.1.2.2.1.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hw)
    rw [← he z hz, ← he w hw, heq]
  · intro y hy
    obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ :=
      hg.1.2.2.1.surjOn (hf.1.2.2.1.mapsTo (mem_image_of_mem pt hy))
    refine ⟨z, hz, OnePoint.coe_injective ?_⟩
    exact hf.1.2.2.1.injOn (mem_image_of_mem pt (hN hz))
      (mem_image_of_mem pt hy) ((he z hz).trans hz')

theorem circleLift_continuous {a : ℂ} (ha : ‖a‖ < 1) :
    Continuous (Lib.N36_3.circleLift a) := by
  apply continuous_iff_continuousAt.2
  intro θ
  have h := Lib.N36_3.circleLift_hasDerivAt (a := fun _ => a) (a' := 0)
    (θ := id) (θ' := 1) (x := θ) (s := univ)
    (hasDerivWithinAt_const _ _ _) (hasDerivWithinAt_id _ _) ha
  rw [hasDerivWithinAt_univ] at h
  exact h.continuousAt

theorem chart_circle_change {f g : SphereMap} {U : Region}
    (hf : Extended f disc U) (hg : Extended g disc U)
    {q : Sph} (hq : q ∉ U) :
    ∃ H : ℝ → ℝ, Continuous H ∧ StrictMono H ∧
      (∀ θ, H (θ + 2 * Real.pi) = H θ + 2 * Real.pi) ∧
      ∀ θ, g (cpt θ) = f (cpt (H θ)) := by
  obtain ⟨N, hNd, hNm, hNe⟩ := Lib.N23_1.exists_disk_transition hf hg Subset.rfl hq
  have hNb := disk_transition_bijective hf hg hNm hNe
  obtain ⟨a, ha, ha0⟩ := hNb.surjOn (show (0 : ℂ) ∈ D from mem_ball_self one_pos)
  obtain ⟨l, hl, hlN⟩ := Lib.N36_3.disk_automorphism hNd hNb ha ha0
  have ha1 := Lib.N36_3.mem_D_iff.1 ha
  let T : ℂ → ℂ := fun z => l * Lib.N36_3.diskMob a z
  have hTc : ContinuousOn T (closure D) := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by
      simpa only [D, closure_ball (0 : ℂ) (one_ne_zero : (1 : ℝ) ≠ 0),
        mem_closedBall, dist_zero_right] using hz
    exact (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
      (Lib.N36_3.diskMob_den ha1 hz1))).continuousWithinAt
  have hTm : MapsTo T D D := by
    intro z hz
    rw [Lib.N36_3.mem_D_iff]
    change ‖l * Lib.N36_3.diskMob a z‖ < 1
    rw [norm_mul, hl, one_mul]
    exact Lib.N36_3.diskMob_norm_lt ha1 (Lib.N36_3.mem_D_iff.1 hz)
  have hTcl := hTm.closure_of_continuousOn hTc
  have hpt : MapsTo pt (closure D) (closure disc) :=
    (mapsTo_image pt D).closure OnePoint.continuous_coe
  have he : EqOn (fun z => f (pt (T z))) (fun z => g (pt z)) D := by
    intro z hz
    change f (pt (l * Lib.N36_3.diskMob a z)) = _
    rw [← hlN z hz]
    exact hNe z hz
  have hecl : EqOn (fun z => f (pt (T z))) (fun z => g (pt z)) (closure D) := by
    apply he.of_subset_closure
    · exact hf.2.comp (OnePoint.continuous_coe.comp_continuousOn hTc)
        (hpt.comp hTcl)
    · exact hg.2.comp OnePoint.continuous_coe.continuousOn hpt
    · exact subset_closure
    · exact Subset.rfl
  let H : ℝ → ℝ := fun θ => l.arg + Lib.N36_3.circleLift a θ
  refine ⟨H, continuous_const.add (circleLift_continuous ha1),
    fun x y hxy => add_lt_add_right (Lib.N36_3.circleLift_strictMono ha1 hxy) _, ?_, ?_⟩
  · intro θ
    dsimp [H]
    rw [Lib.N36_3.circleLift_add_two_pi]
    ring
  · intro θ
    have hcis : cis (H θ) = T (cis θ) := by
      have hl' : Complex.exp (l.arg * Complex.I) = l := by
        simpa only [hl, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I l
      dsimp [H, cis, T, Lib.N36_3.diskMob]
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, hl', Lib.N36_3.exp_circleLift ha1]
    change g (pt (cis θ)) = f (pt (cis (H θ)))
    rw [hcis]
    exact (hecl (by simp [D, closure_ball (0 : ℂ) (one_ne_zero : (1 : ℝ) ≠ 0),
      mem_closedBall, dist_zero_right, cis, Complex.norm_exp_ofReal_mul_I])).symm

end CriticalFK.P204
