import CriticalFK.P223Edge
import CriticalFK.P1187Flags
import IGBlueprint.Lib.N37_4FinGrpTl
import IGBlueprint.Lib.N79_1CmnHarZer

/-! P1236: in a nonempty bounded window there are tests of integral one with
arbitrarily small Green variance. The shortest vector of the closed convex hull
is orthogonal to all Laplacians, because Laplacians have integral zero. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovExt
  LQGMetric.MarkovGauss LQGMetric.MarkovHarm QuantumZipper.GermZeroOne InteractingSLE.GFF
open scoped RealInnerProductSpace
namespace CriticalFK.P1236
open Lib.N30_2AmbientCov Lib.N26_1Fin

theorem integral_lapOf {O : Window} {f : ℂ → ℝ} (hf : f ∈ zeroSpace (O : Set ℂ)) :
    ∫ z, Lib.N37_4Fin.lapOf O f z = 0 := by
  let φ : Test O := ⟨f, hf.1, hf.2.1, hf.2.2⟩
  have h := Lib.N79_1CmnHar.integral_lap (U := O) (m := fun _ => (1 : ℝ))
    (fun _ _ => InnerProductSpace.harmonicAt_const _) φ
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show Lib.N37_4Fin.lapOf O f z = 1 * Lib.N37_4Fin.lapT O φ z
  rw [one_mul, Lib.N37_4Fin.lapOf_apply hf, Lib.N37_4Fin.lapT_eq, coe_cmTestOn]
  rfl

/-- **Tests of integral one with small variance.** -/
theorem small_test {O : Window} (hb : Bornology.IsBounded (points O)) (hne : (points O).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Test O, ∫ w, ψ w = 1 ∧ greenCov (points O) ψ ψ < ε := by
  have hU : ZBAdmissible O := zbAdmissible_of_isBounded hb
  have hint : ∀ φ : Test O, Integrable (φ : ℂ → ℝ) := fun φ =>
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  set T : Set (GradSpace (O : Set ℂ)) := {v | ∃ ψ : Test O, ∫ w, ψ w = 1 ∧ ambientRiesz O ψ = v}
    with hT
  have hconv : Convex ℝ T := by
    rintro _ ⟨φ, h2, rfl⟩ _ ⟨ψ, h4, rfl⟩ a b - - hab
    refine ⟨a • φ + b • ψ, ?_, ?_⟩
    · show ∫ w, (a * φ w + b * ψ w) = 1
      rw [integral_add ((hint φ).const_mul a) ((hint ψ).const_mul b), integral_const_mul,
        integral_const_mul, h2, h4, mul_one, mul_one, hab]
    · rw [ambientRiesz_add hU le_rfl, ambientRiesz_smul hU le_rfl, ambientRiesz_smul hU le_rfl]
  obtain ⟨ψ₀, -, h0⟩ := P1187.exists_probe O.isOpen hne (O := O) subset_rfl
  have hTne : T.Nonempty := ⟨_, ψ₀, h0, rfl⟩
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hTne.closure
    isClosed_closure.isComplete hconv.closure 0
  have hvv : ∀ w ∈ closure T, ‖v‖ ^ 2 ≤ ⟪v, w⟫ := fun w hw => by
    have h := (norm_eq_iInf_iff_real_inner_le_zero hconv.closure hv).1 hmin w hw
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
    linarith
  have hmem : closure T ⊆ (gradClosure (O : Set ℂ) (zeroSpace (O : Set ℂ)) :
      Set (GradSpace (O : Set ℂ))) := by
    refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨ψ, -, rfl⟩; exact ambientRiesz_mem O ψ
  have horth : ∀ f ∈ zeroSpace (O : Set ℂ), ⟪v, gradFeat (O : Set ℂ) f⟫ = 0 := by
    intro f hf
    have key : ∀ s : ℝ, ‖v‖ ^ 2 ≤ ⟪v, ambientRiesz O ψ₀⟫ + s * ⟪v, gradFeat (O : Set ℂ) f⟫ := by
      intro s
      have h1 := hvv (ambientRiesz O (ψ₀ + s • Lib.N37_4Fin.lapOf O f))
        (subset_closure ⟨_, ?_, rfl⟩)
      · rwa [ambientRiesz_add hU le_rfl, ambientRiesz_smul hU le_rfl,
          Lib.N37_4Fin.riesz_lapOf hU le_rfl hf, inner_add_right, inner_smul_right] at h1
      · show ∫ w, (ψ₀ w + s * Lib.N37_4Fin.lapOf O f w) = 1
        rw [integral_add (hint ψ₀) ((hint _).const_mul s), integral_const_mul,
          integral_lapOf hf, h0, mul_zero, add_zero]
    by_contra hne
    have h1 := key ((‖v‖ ^ 2 - ⟪v, ambientRiesz O ψ₀⟫ - 1) / ⟪v, gradFeat (O : Set ℂ) f⟫)
    rw [div_mul_cancel₀ _ hne] at h1
    linarith
  have hv0 : v = 0 := LQGMetric.eq_of_mem_gradClosure (hmem hv) (Submodule.zero_mem _)
    fun f hf => by rw [horth f hf, inner_zero_left]
  rw [hv0] at hv
  obtain ⟨_, ⟨ψ, h2, rfl⟩, h3⟩ := Metric.mem_closure_iff.1 hv (Real.sqrt ε) (Real.sqrt_pos.2 hε)
  refine ⟨ψ, h2, ?_⟩
  rw [greenCov_eq hU le_rfl, real_inner_self_eq_norm_sq]
  rw [dist_zero_left] at h3
  exact (Real.lt_sqrt (norm_nonneg _)).1 h3

end CriticalFK.P1236
