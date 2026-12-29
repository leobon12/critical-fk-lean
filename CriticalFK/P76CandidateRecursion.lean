import CriticalFK.P76ScaledMoments
import CriticalFK.P76AnalyticCut

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology BigOperators

namespace CriticalFK.P76
open F03

lemma clamped_support {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (ha : f a = 0) (hb : f b = 0) :
    Function.support (fun y => f (clampInterval a b y)) ⊆ Ioo a b := by
  intro y hy
  by_contra h
  apply hy
  dsimp
  by_cases hmem : y ∈ Icc a b
  · rw [clampInterval_eq hmem]
    have he : y = a ∨ y = b := by
      simp only [mem_Ioo, not_and_or, not_lt] at h
      rcases h with h | h
      · exact Or.inl (le_antisymm h hmem.1)
      · exact Or.inr (le_antisymm hmem.2 h)
    rcases he with rfl | rfl <;> assumption
  · exact clamped_eq_zero_outside hab ha hb hmem

lemma splitResolvent_congr {a b q y : ℝ} {ρ τ : ℝ → ℝ}
    (hy : y ∈ Ioo a b) (he : EqOn ρ τ (Icc a b)) :
    splitResolvent a b q ρ y =ᶠ[𝓝[>] 0] splitResolvent a b q τ y := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (sub_pos.mpr hy.1)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (sub_pos.mpr hy.2)).filter_mono nhdsWithin_le_nhds]
    with ε hε hεa hεb
  change 0 < ε at hε
  unfold splitResolvent
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : a ≤ y-ε)]
    intro w hw
    dsimp
    rw [he ⟨hw.1, by linarith [hw.2, hy.2]⟩]
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : y+ε ≤ b)]
    intro w hw
    dsimp
    rw [he ⟨by linarith [hw.1, hy.1], hw.2⟩]

def candidateCoeff (A B q : ℝ) (p : ℕ) : ℝ := diskMoment A B q p/q^p

lemma candidateCoeff_zero {A B q : ℝ}
    (hn : densityMass A B (inversionDensity A B) = 1) : candidateCoeff A B q 0 = 1 := by
  simpa [candidateCoeff, diskMoment, densityMass] using hn

lemma c_reciprocal {q : ℝ} (hq : q ≠ 0) : S03.c (1/(2*q)) = q := by
  unfold S03.c
  field_simp

/-- Every normalized inversion density satisfies the disk recursion, with no
enumeration hypothesis. The coefficients here are still real and may be signed. -/
theorem candidateCoeff_recursion {A B q : ℝ} (hA : 0 < A) (hAB : A < B)
    (hq : 0 < q) (hmean : moment A B 1 = q)
    (hn : densityMass A B (inversionDensity A B) = 1) (p : ℕ) :
    candidateCoeff A B q (p+1) =
      (1/q^2)*(∑ i ∈ Finset.range p, candidateCoeff A B q i*
        candidateCoeff A B q (p-1-i)) +
      (2/q^2)*(∑' k, ∑' l, (F10.nbKernel k l : ℝ)*
        candidateCoeff A B q (p+k)*candidateCoeff A B q l) := by
  let a := q-sqrt B
  let b := q-sqrt A
  let ρ : ℝ → ℝ := fun y => inversionDensity A B ((q-y)^2)
  let τ : ℝ → ℝ := fun y => ρ (clampInterval a b y)
  have hg := explicitCut_analytic (x := 1/(2*q)) hA hAB
    (hmean.trans (c_reciprocal hq.ne').symm) hn
  rw [c_reciprocal hq.ne'] at hg
  change a < 0 ∧ 0 < b ∧ |a| ≤ b ∧ b < q ∧ ContinuousOn ρ (Icc a b) ∧
    ContDiffOn ℝ 1 ρ (Ioo a b) ∧ ρ a = 0 ∧ ρ b = 0 ∧
    (∀ y ∈ Ioo a b, 0 < ρ y) ∧ (∫ y in a..b, ρ y) = 1 ∧ _ at hg
  have hab : a < b := hg.1.trans hg.2.1
  have hρ : Continuous ρ := (inversionDensity_continuous hA hAB).comp (by fun_prop)
  have hτ : Continuous τ := hρ.comp (by unfold clampInterval; fun_prop)
  have he : EqOn τ ρ (Icc a b) := fun y hy => by dsimp [τ]; rw [clampInterval_eq hy]
  have hs := clamped_support hab.le hg.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.2.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hρ.continuousOn
  have hMb : ∀ y, ‖τ y‖ ≤ M := fun y => hM _ (clampInterval_mem hab.le y)
  obtain ⟨C, hC, hh⟩ := originalDensity_holder (q := q) hA hAB
  have hh' := holder_clamp hab.le hC hh
  have hpv : ∀ y ∈ Ioo a b, Tendsto (splitResolvent a b q τ y) (𝓝[>] 0) (𝓝 (y/2)) := by
    intro y hy
    have h := hg.2.2.2.2.2.2.2.2.2.2 y hy
    change Tendsto (S03.truncatedResolvent (1/(2*q)) (explicitCut q A B) y) _ _ at h
    unfold S03.truncatedResolvent at h
    rw [c_reciprocal hq.ne'] at h
    exact h.congr' (splitResolvent_congr hy he).symm
  have hm (n : ℕ) : normalizedMoment a b q τ n = candidateCoeff A B q n := by
    rw [normalizedMoment_eq]
    congr 1
    calc
      _ = ∫ y in Icc a b, y^n*ρ y :=
        setIntegral_congr_fun measurableSet_Icc (fun y hy => by rw [he hy])
      _ = ∫ y in a..b, y^n*ρ y := by
        rw [intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc]
      _ = _ := explicitCut_moments hA hAB hmean n
  simpa only [hm] using normalized_resolvent_recursion hab hg.2.2.1 hg.2.2.2.1 hq
    hτ hs hMb hC hh' hpv p

end CriticalFK.P76
