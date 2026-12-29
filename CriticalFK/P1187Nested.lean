import CriticalFK.P1187Side
import CriticalFK.P1187Shift

/-! P1187: scalar conditional laws of a field on supported tests give the Gaussian
input of the comparison, with normalized bumps as tests. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open IGBlueprint hiding H
open scoped ENNReal
open QuantumZipper (H)
open InteractingSLE.GFF InteractingSLE.LocalSets
namespace CriticalFK.P1187
open P25 (Fr rd covJ)
open P1074 (ScalarLawOn)

theorem integral_bump {δ : ℝ} (hδ : 0 < δ) (y : ℂ) : ∫ z, bumpFun y δ z = δ ^ 2 * bumpMass := by
  have h : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => (1 : ℝ)) univ := fun z _ =>
    InnerProductSpace.harmonicAt_const (E := ℂ) (c := (1 : ℝ))
  have := integral_mul_bumpFun_of_harmonic isOpen_univ h hδ (x := y) (subset_univ _)
  simpa using this

variable {Ω : Type} {𝒢 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- The two scalar laws of one test. -/
structure Pair (𝒢 𝒥 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    {U : Window} (WA WC : Ω → Window) (v : Ω → ℂ → ℝ) (r : Ω → ℝ) (φ : Test U)
    (A C : Set Ω) (X X₂ m₀ m₂ v₀ v₂ : Ω → ℝ) : Prop where
  hA : MeasurableSet[𝒢] A
  hC : MeasurableSet[𝒥] C
  hX : Measurable X
  hX2 : Measurable X₂
  hm0 : Measurable[𝒥] m₀
  hm2 : Measurable[𝒢] m₂
  hv0 : Measurable[𝒥] v₀
  hv2 : Measurable[𝒢] v₂
  n0 : ∀ᵐ ω ∂P, ω ∈ C → 0 ≤ v₀ ω
  n2 : ∀ᵐ ω ∂P, ω ∈ A → 0 ≤ v₂ ω
  l0 : ScalarLawOn 𝒥 P C X m₀ v₀
  l2 : ScalarLawOn 𝒢 P A X₂ m₂ v₂
  agree : ∀ᵐ ω ∂P, tsupport φ ⊆ points (WC ω) → ω ∈ A ∧ ω ∈ C ∧ X ω = X₂ ω ∧
    WA ω ≤ U ∧ v₂ ω = greenCov (points (WA ω)) φ φ ∧ v₀ ω = greenCov (points (WC ω)) φ φ ∧
    m₀ ω - m₂ ω = (∫ z, v ω z * φ z) + r ω

theorem nested_of_pair (h𝒢 : 𝒢 ≤ mΩ) (h𝒥 : 𝒥 ≤ mΩ) {U : Window}
    (hU : Bornology.IsBounded (points U)) {a : ℂ} (ha : Lifts a U)
    {WA WC : Ω → Window} (hWC : ∀ ω, WC ω ≤ U) {v : Ω → ℂ → ℝ} {r : Ω → ℝ} {w : Ω × ℂ → ℝ}
    (hv : ∀ᵐ ω ∂P, Harmonic (points (WC ω)) (v ω))
    (hw : ∀ᵐ ω ∂P, ∀ y, y - a ∈ points (WC ω) → w (ω, y) = v ω (y - a) + r ω)
    (hs : ∀ φ : Test U, ∫ z, φ z = 1 → ∃ (A C : Set Ω) (X X₂ m₀ m₂ v₀ v₂ : Ω → ℝ),
      Pair 𝒢 𝒥 P WA WC v r φ A C X X₂ m₀ m₂ v₀ v₂) :
    Nested 𝒢 𝒥 P (fun ω => up a (WA ω)) (fun ω => up a (WC ω)) w := by
  intro δ hδ y
  by_cases hB : closedBall (y - a) δ ⊆ points U
  swap
  · exact Or.inl fun ω h => hB ((free_ball hδ h).trans (hWC ω))
  right
  have hadm := LQGMetric.zbAdmissible_of_isBounded hU
  set M : ℝ := δ ^ 2 * bumpMass with hM
  have hM0 : M ≠ 0 := by have := bumpMass_pos; positivity
  set β : Test U := bumpTest (y - a) hδ hB with hβ
  have hβc : ⇑β = bumpFun (y - a) δ := coe_bumpTest _ _ _
  set φ : Test U := M⁻¹ • β with hφ
  have hφc : ∀ z, φ z = M⁻¹ * bumpFun (y - a) δ z := fun z => by rw [← hβc]; rfl
  have hφ1 : ∫ z, φ z = 1 := by
    simp_rw [hφc]; rw [integral_const_mul, integral_bump hδ, inv_mul_cancel₀ hM0]
  have hsupp : tsupport φ ⊆ closedBall (y - a) δ := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    by_contra hc
    exact hz (by
      rw [hφc, bumpFun_eq_zero hδ (not_le.1 fun k => hc (mem_closedBall.2 k)).le, mul_zero])
  obtain ⟨A, C, X, X₂, m₀, m₂, v₀, v₂, hp⟩ := hs φ hφ1
  refine ⟨C.indicator X, A.indicator X₂, C.indicator m₀, A.indicator m₂,
    C.indicator (fun ω => max (v₀ ω) 0), A.indicator (fun ω => max (v₂ ω) 0),
    hp.hX.indicator (h𝒥 _ hp.hC), hp.hX2.indicator (h𝒢 _ hp.hA),
    condGauss_of_scalar h𝒢 hp.hA hp.hX2 hp.hm2 hp.hv2 hp.n2 hp.l2,
    condGauss_of_scalar h𝒥 hp.hC hp.hX hp.hm0 hp.hv0 hp.n0 hp.l0, ?_⟩
  filter_upwards [hp.agree, hp.n0, hp.n2, hv, hw] with ω hω n0 n2 hv hw hF
  have hball := free_ball hδ hF
  obtain ⟨hA, hC, hX, hAU, e2, e0, hm⟩ := hω (hsupp.trans hball)
  have hy : δ < y.im := by have := hF.1; linarith
  simp only [indicator_of_mem hA, indicator_of_mem hC, max_eq_left (n0 hC), max_eq_left (n2 hA)]
  refine ⟨hX, ?_, ?_⟩
  · rw [hm, hw y (hball (mem_closedBall_self hδ.le))]
    congr 1
    have h1 := integral_mul_bumpFun_of_harmonic (WC ω).isOpen hv hδ hball
    have h2 : (fun z => v ω z * φ z) = fun z => M⁻¹ * (v ω z * bumpFun (y - a) δ z) := by
      funext z; rw [hφc]; ring
    rw [h2, integral_const_mul, h1, ← hM]
    field_simp
  · have g : ∀ W : Window, W ≤ U → greenCov (points W) φ φ =
        covJ δ hδ (up a W) y y / M ^ 2 := fun W hW => by
      rw [hφ, P1131.greenCov_smul hadm hW, covJ_up (ha.mono hW) hδ hy hβc]
      field_simp
    rw [e2, e0, g _ hAU, g _ (hWC ω), rd, ← sub_div]

end CriticalFK.P1187
