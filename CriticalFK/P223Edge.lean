import CriticalFK.P202Green
import CriticalFK.P214Survive
import CriticalFK.P212Layer
import CriticalFK.P212Reflect

/-! P223: no cell of a two-valued set contains a neighbourhood, inside the window, of a rim point. The averages of
the field near the rim tend to the constant boundary value, and in the cell they would tend to its label. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric LQGMetric QuantumZipper
open QuantumZipper.K3 LQGMetric.MarkovZB LQGMetric.MarkovExt LQGMetric.MarkovGauss LQGMetric.MarkovHarm
open QuantumZipper.GermZeroOne InteractingSLE.GFF
open scoped ENNReal Classical RealInnerProductSpace
namespace CriticalFK.P223
open S10 Lib.N30_2AnnulusBumps Lib.N30_2AmbientCov Lib.N26_1Fin

/-- `K` contains balls near the outside of `U`, of a size comparable with the distance. -/
def Touch (U : Window) (K : Set ℂ) : Prop :=
  ∀ ε > 0, ∃ z ρ, 0 < ρ ∧ ρ < ε ∧ ball z ρ ⊆ K ∧ ∃ y ∉ points U, dist y z ≤ 4 * ρ

/-- The complement is connected and has two points. -/
def Outside (U : Window) : Prop :=
  IsPreconnected ((points U)ᶜ) ∧ ∃ p ∉ points U, ∃ q ∉ points U, p ≠ q

variable {U : Window} {K : Set ℂ}

/-- One small bump. -/
theorem one_bump (hU : ZBAdmissible U) (ho : Outside U) (hK : K ⊆ points U) (ht : Touch U K) :
    ∀ ε > 0, ∃ ψ : Test U, tsupport ψ ⊆ K ∧ ∫ w, ψ w = 1 ∧
      (∀ w ∈ tsupport ψ, ∃ y ∉ points U, dist w y < ε) ∧
      greenCov (points U) ψ ψ ≤ (2 * Real.pi) ^ 3 * (2500 * (64 * expNegInvGlue 1 / bumpMass)) := by
  intro ε hε
  obtain ⟨hc, p, hp, q, hq, hpq⟩ := ho
  have hd : 0 < dist p q := dist_pos.2 hpq
  obtain ⟨z, ρ, hρ, hρε, hb, y, hy, hyz⟩ := ht (min (ε / 10) (dist p q / 20)) (by positivity)
  have e1 : ρ < ε / 10 := hρε.trans_le (min_le_left _ _)
  have e2 : ρ < dist p q / 20 := hρε.trans_le (min_le_right _ _)
  have hr : 0 < ρ / 5 := by positivity
  have hB : closedBall z (2 * (ρ / 5)) ⊆ (U : Set ℂ) := (closedBall_subset_ball (by linarith)).trans (hb.trans hK)
  set ψ : Test U := annulusBump z (ρ / 5) hr hB
  have hs : ∀ w ∈ tsupport ψ, ρ / 10 < dist w z ∧ dist w z < 2 / 5 * ρ := fun w hw => by
    have h := tsupport_annulusBump z (ρ / 5) hr hB hw
    have h : ‖w - z‖ ∈ Ioo (ρ / 5 / 2) (2 * (ρ / 5)) := h
    rw [dist_eq_norm]; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hzy : ρ ≤ dist y z := by
    by_contra h; exact hy (hK (hb (mem_ball.2 (not_le.1 h))))
  have hwy : ∀ w ∈ tsupport ψ, ρ / 4 < dist w y ∧ dist w y < 5 * ρ := fun w hw => by
    have h1 := (hs w hw).2
    have h2 := dist_triangle y w z
    have h3 := dist_triangle w z y
    rw [dist_comm y w] at h2; rw [dist_comm z y] at h3
    constructor <;> linarith
  refine ⟨ψ, fun w hw => hb (mem_ball.2 (by linarith [(hs w hw).2])), integral_annulusBump z (ρ / 5) hr hB,
    fun w hw => ⟨y, hy, by linarith [(hwy w hw).2]⟩, ?_⟩
  have hfar : ∃ v ∈ (points U)ᶜ, 5 * ρ ≤ dist v y := by
    by_contra h
    push Not at h
    have a1 := h p hp; have a2 := h q hq
    have a3 := dist_triangle p y q
    rw [dist_comm y q] at a3; linarith
  refine (Lib.N30_2AnnulusPairing.ambient_cov_le_annulus hU (Subset.refl _) ψ (z := y) (a := ρ / 4) (b := 5 * ρ) (by positivity)
    (fun w hw => ?_) fun r hr => ?_).trans ?_
  · show ‖w - y‖ ∈ Ioo (ρ / 4) (5 * ρ)
    rw [← dist_eq_norm]; exact hwy w hw
  · obtain ⟨w, hw, hwK⟩ := P202.exists_sphere_mem hc (z := y) (a := ρ / 4) (b := 5 * ρ)
      ⟨y, hy, by rw [dist_self]; positivity⟩ hfar hr
    exact ⟨w, hw, hwK⟩
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have i1 : ∀ c : ℂ, Integrable fun w => (ψ w * ‖w - c‖) ^ 2 := fun c => by
      refine Continuous.integrable_of_hasCompactSupport ((ψ.continuous.mul (by fun_prop)).pow 2) ?_
      exact (ψ.hasCompactSupport.mul_right).comp_left (g := fun t : ℝ => t ^ 2) (by simp)
    have h1 : ∫ w, (ψ w * ‖w - y‖) ^ 2 ≤ ∫ w, 2500 * (ψ w * ‖w - z‖) ^ 2 := by
      refine integral_mono (i1 y) ((i1 z).const_mul _) fun w => ?_
      show (ψ w * ‖w - y‖) ^ 2 ≤ 2500 * (ψ w * ‖w - z‖) ^ 2
      by_cases hw : ψ w = 0
      · rw [hw]; simp
      · have hw := subset_tsupport _ hw
        have a1 := hs w hw; have a2 := hwy w hw
        rw [← dist_eq_norm, ← dist_eq_norm]
        have : dist w y ≤ 50 * dist w z := by linarith [a1.1, a2.2]
        have h3 := mul_self_le_mul_self dist_nonneg this
        nlinarith [sq_nonneg (ψ w)]
    refine h1.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (annulusBump_weighted_sq_le z (ρ / 5) hr hB) (by norm_num)

/-- **Tests of mass one with small variance.** -/
theorem small_test (hU : ZBAdmissible U) (ho : Outside U) (hK : K ⊆ points U) (ht : Touch U K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Test U, tsupport ψ ⊆ K ∧ ∫ w, ψ w = 1 ∧ greenCov (points U) ψ ψ < ε := by
  set T : Set (GradSpace (U : Set ℂ)) := {v | ∃ ψ : Test U, tsupport ψ ⊆ K ∧ ∫ w, ψ w = 1 ∧ ambientRiesz U ψ = v}
  have hconv : Convex ℝ T := by
    rintro _ ⟨φ, h1, h2, rfl⟩ _ ⟨ψ, h3, h4, rfl⟩ a b - - hab
    refine ⟨a • φ + b • ψ, ?_, ?_, ?_⟩
    · refine (tsupport_add (a • φ : ℂ → ℝ) (b • ψ : ℂ → ℝ)).trans (union_subset ?_ ?_)
      · exact (tsupport_smul_subset_right (fun _ : ℂ => a) (φ : ℂ → ℝ)).trans h1
      · exact (tsupport_smul_subset_right (fun _ : ℂ => b) (ψ : ℂ → ℝ)).trans h3
    · show ∫ w, (a * φ w + b * ψ w) = 1
      rw [integral_add ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul a)
        ((ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).const_mul b), integral_const_mul,
        integral_const_mul, h2, h4, mul_one, mul_one, hab]
    · rw [ambientRiesz_add hU le_rfl, ambientRiesz_smul hU le_rfl, ambientRiesz_smul hU le_rfl]
  have hne : T.Nonempty := by
    obtain ⟨ψ, h1, h2, -⟩ := one_bump hU ho hK ht 1 one_pos
    exact ⟨_, ψ, h1, h2, rfl⟩
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne.closure isClosed_closure.isComplete hconv.closure 0
  have hvv : ∀ w ∈ closure T, ‖v‖ ^ 2 ≤ ⟪v, w⟫ := fun w hw => by
    have h := (norm_eq_iInf_iff_real_inner_le_zero hconv.closure hv).1 hmin w hw
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
    linarith
  have hmem : closure T ⊆ (gradClosure (U : Set ℂ) (zeroSpace (U : Set ℂ)) : Set (GradSpace (U : Set ℂ))) := by
    refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨ψ, -, -, rfl⟩; exact ambientRiesz_mem U ψ
  set C := (2 * Real.pi) ^ 3 * (2500 * (64 * expNegInvGlue 1 / bumpMass))
  have hv0 : v = 0 := by
    by_contra h0
    have hpos : 0 < ‖v‖ ^ 2 := by positivity
    -- approximate `v` by the gradient of a function with compact support
    have hvc : v ∈ closure (Submodule.span ℝ (gradFeat (U : Set ℂ) '' zeroSpace (U : Set ℂ)) : Set (GradSpace (U : Set ℂ))) := by
      rw [← Submodule.topologicalClosure_coe]; exact hmem hv
    obtain ⟨w, hw, hwv⟩ := Metric.mem_closure_iff.1 hvc (‖v‖ ^ 2 / (2 * (Real.sqrt C + 1))) (by positivity)
    obtain ⟨f, hf, rfl⟩ := mem_image_of_mem_span (isDNSpace_zeroSpace (U : Set ℂ)) hw
    -- the support of `f` keeps a distance from the outside
    obtain ⟨δ, hδ, hsub⟩ : ∃ δ > 0, ∀ x ∈ tsupport f, ∀ y ∉ points U, δ ≤ dist x y := by
      obtain ⟨δ, hδ, h⟩ := hf.2.1.isCompact.exists_thickening_subset_open U.isOpen hf.2.2
      exact ⟨δ, hδ, fun x hx y hy => by
        by_contra hn
        exact hy (h (mem_thickening_iff.2 ⟨x, hx, by rw [dist_comm]; exact not_le.1 hn⟩))⟩
    obtain ⟨ψ, h1, h2, h3, h4⟩ := one_bump hU ho hK ht δ hδ
    have h5 : ⟪ambientRiesz U ψ, gradFeat (U : Set ℂ) f⟫ = 0 := by
      rw [inner_aR hU le_rfl ψ hf]
      refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (integral_zero _ _)
      show f x * ψ x = 0
      by_contra hx
      obtain ⟨y, hy, hxy⟩ := h3 x (subset_tsupport _ (right_ne_zero_of_mul hx))
      exact absurd (hsub x (subset_tsupport _ (left_ne_zero_of_mul hx)) y hy) (not_le.2 hxy)
    have h6 := hvv _ (subset_closure ⟨ψ, h1, h2, rfl⟩)
    have h7 : ‖ambientRiesz U ψ‖ ≤ Real.sqrt C := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← real_inner_self_eq_norm_sq, ← greenCov_eq hU le_rfl]; exact h4
    have h8 : ⟪v, ambientRiesz U ψ⟫ = ⟪v - gradFeat (U : Set ℂ) f, ambientRiesz U ψ⟫ := by
      rw [inner_sub_left, real_inner_comm (ambientRiesz U ψ) (gradFeat (U : Set ℂ) f), h5, sub_zero]
    have h9 := real_inner_le_norm (v - gradFeat (U : Set ℂ) f) (ambientRiesz U ψ)
    rw [← h8, ← dist_eq_norm] at h9
    have h10 : dist v (gradFeat (U : Set ℂ) f) * ‖ambientRiesz U ψ‖ ≤ ‖v‖ ^ 2 / (2 * (Real.sqrt C + 1)) * Real.sqrt C :=
      mul_le_mul hwv.le h7 (norm_nonneg _) (by positivity)
    have h11 : ‖v‖ ^ 2 / (2 * (Real.sqrt C + 1)) * Real.sqrt C < ‖v‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg C]
    linarith
  rw [hv0] at hv
  obtain ⟨_, ⟨ψ, h1, h2, rfl⟩, h3⟩ := Metric.mem_closure_iff.1 hv (Real.sqrt ε) (Real.sqrt_pos.2 hε)
  refine ⟨ψ, h1, h2, ?_⟩
  rw [greenCov_eq hU le_rfl, real_inner_self_eq_norm_sq]
  rw [dist_zero_left] at h3
  exact (Real.lt_sqrt (norm_nonneg _)).1 h3

end CriticalFK.P223
