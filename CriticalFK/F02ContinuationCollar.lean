import CriticalFK.F02AnalyticPatches

/-! Compactness turns local analytic continuation at all circle points
other than 1, together with one singular sector, into an indented disc. -/

noncomputable section
open Complex Set Metric Filter
open scoped Topology
namespace CriticalFK.F02

theorem exists_deltaDomain_subset {U : Set ℂ} {θ δ : ℝ}
    (hU : IsOpen U) (hδ : 0 < δ)
    (hclosed : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → z ∈ U)
    (hlocal : ∀ z ∈ deltaDomain 2 θ, ‖1-z‖ < δ → z ∈ U) :
    ∃ R : ℝ, 1 < R ∧ R < 2 ∧ deltaDomain R θ ⊆ U := by
  let K := closedBall (0 : ℂ) 1 \ ball 1 (δ/2)
  have hK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hKU : K ⊆ U := by
    intro z hz
    apply hclosed z (by simpa using hz.1)
    intro he
    apply hz.2
    simp only [he, mem_ball, dist_self]
    positivity
  obtain ⟨ε, hε, hεU⟩ := hK.exists_thickening_subset_open hU hKU
  let η := min ε (min (δ/2) (1/2))
  have hη : 0 < η := lt_min hε (lt_min (by positivity) (by norm_num))
  have hηε : η ≤ ε := min_le_left _ _
  have hηδ : η ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη1 : η ≤ (1:ℝ)/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨1+η, by linarith, by linarith, ?_⟩
  intro z hz
  by_cases hnear : ‖1-z‖ < δ
  · apply hlocal z ⟨by linarith [hz.1], hz.2⟩ hnear
  by_cases hin : ‖z‖ < 1
  · exact hclosed z hin.le hz.2.1
  have hn : 1 ≤ ‖z‖ := le_of_not_gt hin
  have hp : ‖unitProjection z‖ = 1 := norm_unitProjection
    (norm_pos_iff.mp (zero_lt_one.trans_le hn))
  have hd : dist (unitProjection z) z < η := by rw [unitProjection_dist_self hn]; linarith [hz.1]
  have hpK : unitProjection z ∈ K := by
    refine ⟨by simpa only [mem_closedBall, dist_zero_right, hp, le_refl], ?_⟩
    intro hh
    have hnear' : δ ≤ dist z 1 := by simpa only [dist_eq_norm, norm_sub_rev] using le_of_not_gt hnear
    have htri := dist_triangle z (unitProjection z) 1
    rw [dist_comm z (unitProjection z)] at htri
    change dist (unitProjection z) 1 < δ/2 at hh
    linarith
  apply hεU
  rw [mem_thickening_iff]
  exact ⟨unitProjection z, hpK, by simpa only [dist_comm] using hd.trans_le hηε⟩

namespace AnalyticPatch
variable {f g : ℂ → ℂ} {θ δ : ℝ}

def singularCap (hθ : 0 < θ) (hθ' : θ < Real.pi/2)
    (sign : ℝ) (hsign : sign = 1 ∨ sign = -1)
    (hg : DifferentiableOn ℂ g {z | z ∈ deltaDomain 2 θ ∧ ‖1-z‖ < δ})
    (he : ∀ z : ℂ, ‖z‖ < 1 → ‖1-z‖ < δ → g z = f z) : AnalyticPatch f where
  domain := tiltedCap 2 (Real.sin θ) (sign*Real.cos θ) ∩ ball 1 δ
  isOpen := (isOpen_tiltedCap _ _ _).inter isOpen_ball
  convex := (convex_tiltedCap _ _ _).inter (convex_ball _ _)
  radial := by
    intro z hz hn
    refine ⟨unitProjection_mem_convex (convex_tiltedCap _ _ _) ?_ hz.1 hn,
      unitProjection_mem_ball hn (by simp) hz.2⟩
    refine ⟨by simp, ?_⟩
    simpa only [zero_re, zero_im, mul_zero, add_zero] using
      Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  value := g
  analytic := hg.mono (by
    intro z hz
    refine ⟨?_, by simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using hz.2⟩
    rw [deltaDomain_eq_tiltedCaps hθ hθ']
    rcases hsign with rfl | rfl
    · exact Or.inl (by simpa only [one_mul] using hz.1)
    · exact Or.inr (by simpa only [neg_one_mul] using hz.1))
  agrees := by
    intro z hz hn
    exact he z hn (by simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using hz.2)

theorem singular_mem_unionDomain (hθ : 0 < θ) (hθ' : θ < Real.pi/2)
    (hg : DifferentiableOn ℂ g {z | z ∈ deltaDomain 2 θ ∧ ‖1-z‖ < δ})
    (he : ∀ z : ℂ, ‖z‖ < 1 → ‖1-z‖ < δ → g z = f z)
    {z : ℂ} (hz : z ∈ deltaDomain 2 θ) (hd : ‖1-z‖ < δ) :
    z ∈ unionDomain f ∧ glued f z = g z := by
  rw [deltaDomain_eq_tiltedCaps hθ hθ'] at hz
  have hball : z ∈ ball 1 δ := by simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using hd
  rcases hz with hz | hz
  · let p := singularCap hθ hθ' 1 (Or.inl rfl) hg he
    have hp : z ∈ p.domain := ⟨by simpa only [one_mul] using hz, hball⟩
    exact ⟨⟨p, hp⟩, p.glued_eq hp⟩
  · let p := singularCap hθ hθ' (-1) (Or.inr rfl) hg he
    have hp : z ∈ p.domain := ⟨by simpa only [neg_one_mul] using hz, hball⟩
    exact ⟨⟨p, hp⟩, p.glued_eq hp⟩

end AnalyticPatch
end CriticalFK.F02
