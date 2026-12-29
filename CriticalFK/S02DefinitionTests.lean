import CriticalFK.S02DefsSphere
import CriticalFK.S02DefsScales
import CriticalFK.S02DefsTorusContinuous
import CriticalFK.S02DefsSelectors

/-! Small checks of totality, normalization, orientation, empty sets, and the
intended metric/measure objects. No analytical theorem is used as an axiom. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

example (U : Window) : Nonempty (CoordinateChange U U) := by
  exact ⟨{
    forward := id
    inverse := id
    conformal := ⟨differentiable_id.differentiableOn, Set.bijOn_id _⟩
    inverse_conformal := ⟨differentiable_id.differentiableOn, Set.bijOn_id _⟩
    left_inverse := fun _ _ => rfl
    right_inverse := fun _ _ => rfl }⟩

example (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (h : ∃ M, P02.LocalMetricSystem ξ D M) :
    P02.LocalMetricSystem ξ D (localMetric ξ D) := Classical.epsilon_spec h

example {U : Window} (γ : C(unitInterval, U)) :
    rawLength (fun _ : U × U => 0) γ = 0 := by simp [rawLength]

example (c p : ℂ) (r : ℝ) : normalizedMap (fun _ => c) p r = fun _ => 0 := by
  funext z
  simp [normalizedMap]

example (f g : ℂ → ℂ) (p z : ℂ) : normalizedInverse f g p 0 z = 0 := by
  simp [normalizedInverse]

example : (2 : ℂ) ∈ (annulusA : Set ℂ) := by
  change (1 : ℝ) / 2 < ‖(2 : ℂ)‖ ∧ ‖(2 : ℂ)‖ < 8
  norm_num

example : (2 : ℂ) ∈ (annulusB : Set ℂ) := by
  change (9 : ℝ) / 10 < ‖(2 : ℂ)‖ ∧ ‖(2 : ℂ)‖ < 13 / 2
  norm_num

example {U : Window} (d e : U × U → ℝ≥0∞) (δ C : ℝ) :
    AllPointSuccess d e ∅ δ C := by
  intro x hx
  exact False.elim hx

example {U : Window} (p : ℂ) (r a b : ℝ) (γ : C(unitInterval, U))
    (h : BandCrossing p r a b γ) : ‖(γ 0 : ℂ) - p‖ = a * r := h.1

example {U : Window} (p : ℂ) (r a b : ℝ) (γ : C(unitInterval, U))
    (h : RingLoop p r a b γ) : γ 0 = γ 1 := h.1.1

example {U : Window} (d : U × U → ℝ≥0∞) (p : ℂ) (r a b : ℝ)
    (γ : C(unitInterval, U)) (h : RingLoop p r a b γ) :
    loopCost d p r a b ≤ rawLength d γ :=
  iInf_le_of_le γ (iInf_le_of_le h le_rfl)

example {U : Window} (d : U × U → ℝ≥0∞) (x y : U) (a b : ℝ)
    (hx : ‖(x : ℂ)‖ = a) (hy : ‖(y : ℂ)‖ = b) :
    circleSeparation d a b ≤ d (x, y) :=
  iInf_le_of_le x (iInf_le_of_le y (iInf_le_of_le hx (iInf_le_of_le hy le_rfl)))

example (d e : P02.Distance annulusB) (ψ : ℂ → ℂ) (δ C : ℝ)
    (h : LocalTests d e ψ δ C) :
    ∃ γ : C(unitInterval, annulusB), RingLoop 0 1 (9 / 4) (11 / 4) γ ∧
      rawLength e γ < ⊤ ∧ rawLength e γ ≤ ENNReal.ofReal C * circleSeparation d 1 2 := h.2.2

example (h : Fld annulusA) (u : ℂ → ℝ) :
    oldAnnulusInput h u = restrictField annulusB (h + regular annulusA u) := rfl

example (h : Fld annulusA) (u : ℂ → ℝ) (f g : ℂ → ℂ) (p : ℂ) (r : ℝ) :
    newAnnulusInput h u f g p r =
      pullAdd annulusB (normalizedInverse f g p r)
        (fun z => 2 * Real.log ‖deriv (normalizedInverse f g p r) z‖)
        (h + regular annulusA u) := rfl

example {U : Window} (h : Fld U) (z : ℂ) : signedDensity h 0 z = 0 := by
  simp [signedDensity]

example {U : Window} (h : Fld U) : negativeApprox h 0 = 0 := by
  simp [negativeApprox, signedDensity]

example {U : Window} (h : Fld U) : variationApprox h 0 = 0 := by
  simp [variationApprox, signedDensity]

example {U : Window} (h : Fld U) (ε : ℝ) (φ : ℕ → C(ℂ, ℝ)) (μ : Measure ℂ) :
    compactTestError h ε ∅ φ μ = 0 := by
  simp [compactTestError, signedTest]

example (φ : ℕ → C(ℂ, ℝ)) : DeterminesCompact ∅ φ := by
  intro f ε hε
  exact ⟨0, fun z => False.elim z.2⟩

example (Λ : ℝ) (hΛ : 0 < Λ) (j : ℕ) : 0 < scaleRadius Λ j := by
  exact zpow_pos hΛ _

example {U : Window} (d : U × U → ℝ≥0∞) (L : ℝ) (γ : ℝ → U)
    (h : geodesic d L γ) : d (γ 0, γ L) = ENNReal.ofReal L := by
  simpa only [sub_zero, abs_of_pos h.1] using
    h.2.2 0 ⟨le_rfl, h.1.le⟩ L ⟨h.1.le, le_rfl⟩

example (f : ST2.Sphere ≃ₜ ST2.Sphere) (x : OrbitState) (i : Fin 3) :
    (orbitAction f x).2 i = f.symm (x.2 i) := rfl

example (f : ST2.Sphere ≃ₜ ST2.Sphere) (y : OrbitOutput) (x z : ST2.Sphere) :
    (outputAction f y).2 (x, z) = y.2 (f x, f z) := rfl

example (s : ST2.State) : (initialOrbitState s).2 = ST2.standardMarks := rfl

example (X : TorusContinuousSample) (z : ℂ) : torusCircleValue X 0 z = 0 :=
  torusCircleValue_nonpos X le_rfl z

example (ρ : Test annulusA) (h : AnnularPin ρ) : (∫ z : ℂ, ρ z) = 1 := h.1

example (Λ : ℝ) (p : ℂ) (m : ℕ) (ρ : Test annulusA)
    (h : ∃ H, ∃ X, AnnularDecomposition Λ p m ρ X H) :
    ∃ X, AnnularDecomposition Λ p m ρ X (harmonicProjection Λ p m ρ) :=
  Classical.epsilon_spec h

example (n : ℕ) : stateAndFiniteMarks n =
    (ST2.Pcrit : Measure ST2.State).bind
      (S01.sampleKernel n (fun s : ST2.State => (s.2 : Measure ST2.Sphere))) := rfl

example (ε : ℝ) (z : ℂ) : 0 ≤ torusCircleCovariance ε ε z z := by
  apply tsum_nonneg
  intro k
  split_ifs
  · exact le_rfl
  · simp only [sub_self, fourierFrequency, Complex.zero_re, Complex.zero_im,
      mul_zero, add_zero, Real.cos_zero, mul_one]
    exact div_nonneg (mul_self_nonneg _) (by positivity)

end CriticalFK.S02
