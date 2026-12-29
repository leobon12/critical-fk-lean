import CriticalFK.P210Chart
import CriticalFK.P210Green
import SupercriticalConformalCovariance.Reversal.Inverse
import IGBlueprint.Lib.N4_1NoiseTransport
import IGBlueprint.Lib.N80_5FinGrfHul

/-! P210 (Lemma 6.5): tests inside the image of a chart are tests of the field in the chart;
a test on a finite union of disjoint open pieces is the sum of its parts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib SupercriticalConformalCovariance SupercriticalConformalCovariance.Reversal
open IGBlueprint.Lib.N4_5K (gCF)

/-- Every test inside the image of a chart is read in the chart. -/
theorem pul_back {F : SphereMap} (hF : Cht F) {φ : HTest} (hs : tsupport φ ⊆ reg F) :
    ∃ ψ : HTest, (∀ h : HField, pul F h ψ = h φ) ∧ (∀ a : ℂ → ℝ, ∫ y, a y * φ y = ∫ z, a (localCoord F z) * ψ z) ∧
      (∀ D ⊆ H, IsOpen D → greenCov (localCoord F '' D) φ φ = greenCov D ψ ψ) ∧ ∀ z ∈ H, φ (localCoord F z) = 0 → ψ z = 0 := by
  let R : Window := ⟨reg F, hF.isOpen_reg⟩
  have hf : IsConformalBijection (localCoord F) hWin R := ⟨hF.hol, hF.coord_inj.bijOn_image⟩
  let φR : Test R := ⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩
  let ψ : HTest := confPushTest (inverse_conformal hf) φR
  have e1 : confPushTest hf ψ = φR := confPushTest_inverse_right hf φR
  obtain ⟨P, h0, h1, h2, h3⟩ := pul_rule hF
  have hne : ∀ z ∈ H, deriv (localCoord F) z ≠ 0 := fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn hWin.isOpen hF.hol hF.coord_inj hz
  have hj : ∀ z ∈ H, φ (localCoord F z) * ‖deriv (localCoord F) z‖ ^ 2 = ψ z := fun z hz => by
    have e2 : φ (localCoord F z) = confPushTest hf ψ (localCoord F z) := by rw [e1]; rfl
    have e3 : confPushTest hf ψ (localCoord F z) = ‖deriv (Function.invFunOn (localCoord F) H) (localCoord F z)‖ ^ 2 *
        ψ (Function.invFunOn (localCoord F) H (localCoord F z)) :=
      indicator_of_mem (s := (R : Set ℂ)) (show localCoord F z ∈ (R : Set ℂ) from ⟨z, hz, rfl⟩)
        (fun w => ‖deriv (Function.invFunOn (localCoord F) H) w‖ ^ 2 * ψ (Function.invFunOn (localCoord F) H w))
    have e4 := inverse_deriv_mul hf hz
    have e5 : ‖deriv (Function.invFunOn (localCoord F) H) (localCoord F z)‖ * ‖deriv (localCoord F) z‖ = 1 := by
      rw [← norm_mul]; exact (congrArg _ e4).trans norm_one
    rw [e2, e3, hF.coord_inj.leftInvOn_invFunOn hz]
    calc _ = (‖deriv (Function.invFunOn (localCoord F) H) (localCoord F z)‖ * ‖deriv (localCoord F) z‖) ^ 2 * ψ z := by ring
      _ = ψ z := by rw [e5]; ring
  have e6 : P ψ = φ := DFunLike.ext _ _ fun y => by
    by_cases hy : y ∈ reg F
    · obtain ⟨z, hz, rfl⟩ := hy
      exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 (hne z hz))) ((h3 ψ z hz).trans (hj z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (h0 ψ h), image_eq_zero_of_notMem_tsupport fun h => hy (hs h)]
  refine ⟨ψ, fun h => by rw [h1, e6], fun a => by rw [← h2, e6], fun D hD hDo => ?_, fun z hz h => by rw [← hj z hz, h, zero_mul]⟩
  have hE : IsOpen (localCoord F '' D) := SmallGammaGeodesics.CC.isOpen_image_conf hDo (hF.hol.mono hD) (hF.coord_inj.mono hD)
  have h4 := N4_1.greenCov_subdomain_transport hf (D := D) hD hDo hE rfl ψ ψ
  rw [e1] at h4
  exact h4

/-- The part of a test in an open and closed piece. -/
theorem part_test (φ : HTest) {W C : Set ℂ} (hW : tsupport φ ⊆ W) (hC : IsOpen C) (hWC : IsOpen (W \ C)) :
    ∃ ψ : HTest, (ψ : ℂ → ℝ) = C.indicator φ ∧ tsupport ψ ⊆ C ∧ tsupport ψ ⊆ tsupport φ := by
  have hc := InteractingSLE.LocalSets.indicator_mem_zeroSpace hC hWC ⟨φ.contDiff, φ.hasCompactSupport, hW⟩
  have hsub : tsupport (C.indicator (φ : ℂ → ℝ)) ⊆ tsupport φ := closure_mono InteractingSLE.LocalSets.support_indicator_subset'
  exact ⟨⟨_, hc.1, hc.2.1, hsub.trans φ.tsupport_subset⟩, rfl, hc.2.2, hsub⟩

/-- A test on a union of disjoint open pieces is a finite sum of parts. -/
theorem split_test {ι : Type} (φ : HTest) {D : ι → Set ℂ} (hD : ∀ i, IsOpen (D i)) (hdis : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hφ : tsupport φ ⊆ ⋃ i, D i) : ∃ (S : Finset ι) (ψ : ι → HTest), (∀ i, tsupport (ψ i) ⊆ D i) ∧ (∀ i, (ψ i : ℂ → ℝ) = (D i).indicator φ) ∧ φ = ∑ i ∈ S, ψ i := by
  have ho : ∀ i, IsOpen ((⋃ j, D j) \ D i) := fun i => by
    have : (⋃ j, D j) \ D i = ⋃ j, ⋃ (_ : j ≠ i), D j := by
      ext z
      simp only [Set.mem_sdiff, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨⟨j, hj⟩, hn⟩
        exact ⟨j, fun h => hn (h ▸ hj), hj⟩
      · rintro ⟨j, hj, hz⟩
        exact ⟨⟨j, hz⟩, fun h => disjoint_left.1 (hdis j i hj) hz h⟩
    rw [this]; exact isOpen_iUnion fun j => isOpen_iUnion fun _ => hD j
  choose ψ h1 h2 _ using fun i => part_test φ hφ (hD i) (ho i)
  obtain ⟨S, hS⟩ := φ.hasCompactSupport.isCompact.elim_finite_subcover D hD hφ
  refine ⟨S, ψ, h2, h1, DFunLike.ext _ _ fun z => ?_⟩
  have e : (∑ i ∈ S, ψ i) z = ∑ i ∈ S, (D i).indicator φ z := by
    have : ((∑ i ∈ S, ψ i : HTest) : ℂ → ℝ) = ∑ i ∈ S, (ψ i : ℂ → ℝ) := by
      clear hS
      induction S using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    rw [this, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [h1]
  rw [e]
  by_cases hz : z ∈ tsupport φ
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hS hz)
    rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => indicator_of_notMem (fun h => disjoint_left.1 (hdis j i hj) h hzi) _, indicator_of_mem hzi]
  · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
    rw [h0]
    exact (Finset.sum_eq_zero fun i _ => by
      by_cases hzi : z ∈ D i
      · rw [indicator_of_mem hzi, h0]
      · exact indicator_of_notMem hzi _).symm

end CriticalFK.P210
