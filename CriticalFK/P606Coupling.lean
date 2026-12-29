import CriticalFK.P606Names
import CriticalFK.P606Within

/-! The measure-theoretic end of Q19b. A coupling which agrees on all
loops in the observation window gives the precise bounded-test estimate
of S49.E1_loops. Existence of those couplings is the outstanding P38 input,
not an assumption of a claimed final P606 proof. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal

namespace CriticalFK.P606
open ST3

/-- The elementary coupling inequality, with the error measured in the
sample space. No probability normalization is needed for this step. -/
theorem lintegral_le_of_agree_off {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {f g : Ω → ℝ≥0∞} {E : Set Ω}
    (hg : Measurable g) (hE : MeasurableSet E)
    (hf : ∀ ω, f ω ≤ 1) (he : ∀ ω ∉ E, f ω = g ω) :
    (∫⁻ ω, f ω ∂P) ≤ (∫⁻ ω, g ω ∂P) + P E := by
  calc
    (∫⁻ ω, f ω ∂P) ≤ ∫⁻ ω, g ω + E.indicator 1 ω ∂P := by
      apply lintegral_mono
      intro ω
      by_cases hω : ω ∈ E
      · simpa only [indicator_of_mem hω, Pi.one_apply] using
          (hf ω).trans (le_add_self : (1 : ℝ≥0∞) ≤ g ω + 1)
      · simp only [indicator_of_notMem hω, add_zero, he ω hω, le_refl]
    _ = (∫⁻ ω, g ω ∂P) + P E := by
      rw [lintegral_add_left hg, lintegral_indicator_one hE]

theorem within_of_local_coupling {A : Set Sphere} (hA : IsOpen A)
    (μ ν : ProbabilityMeasure LoopCollection)
    (P : ProbabilityMeasure (LoopCollection × LoopCollection))
    (hμ : P.map Prod.fst = μ) (hν : P.map Prod.snd = ν)
    (ε : ℝ)
    (herr : (P : Measure (LoopCollection × LoopCollection))
      {p | ∃ a : NonconstantLoop, a.val.trace ⊆ A ∧
        p.1.multiplicity a ≠ p.2.multiplicity a} ≤ ENNReal.ofReal ε)
    (F : LoopCollection → ℝ≥0∞) (hF : Measurable F) (hb : ∀ Γ, F Γ ≤ 1) :
    S41.Within
      (∫⁻ Γ, F (S49.within A Γ) ∂(μ : Measure LoopCollection))
      (∫⁻ Γ, F (S49.within A Γ) ∂(ν : Measure LoopCollection)) ε := by
  let E : Set (LoopCollection × LoopCollection) :=
    {p | ∃ a : NonconstantLoop, a.val.trace ⊆ A ∧
      p.1.multiplicity a ≠ p.2.multiplicity a}
  have hm := hF.comp (within_measurable hA)
  have hE : MeasurableSet E := measurableSet_local_disagreement hA
  have he (p : LoopCollection × LoopCollection) (hp : p ∉ E) :
      F (S49.within A p.1) = F (S49.within A p.2) := by
    apply congrArg F
    exact not_not.1 (fun hn => hp (within_ne_iff.1 hn))
  have hl := lintegral_le_of_agree_off (P : Measure _) (hm.comp measurable_snd)
    hE (fun p => hb (S49.within A p.1)) he
  have hr := lintegral_le_of_agree_off (P : Measure _) (hm.comp measurable_fst)
    hE (fun p => hb (S49.within A p.2)) (fun p hp => (he p hp).symm)
  have hμ' : (P : Measure (LoopCollection × LoopCollection)).map Prod.fst =
      (μ : Measure LoopCollection) :=
    congrArg (fun Q : ProbabilityMeasure LoopCollection => (Q : Measure LoopCollection)) hμ
  have hν' : (P : Measure (LoopCollection × LoopCollection)).map Prod.snd =
      (ν : Measure LoopCollection) :=
    congrArg (fun Q : ProbabilityMeasure LoopCollection => (Q : Measure LoopCollection)) hν
  have hiμ := lintegral_map (μ := (P : Measure (LoopCollection × LoopCollection)))
    hm measurable_fst
  have hiν := lintegral_map (μ := (P : Measure (LoopCollection × LoopCollection)))
    hm measurable_snd
  rw [hμ'] at hiμ
  rw [hν'] at hiν
  simp only [Function.comp_apply] at hl hr hiμ hiν
  rw [← hiμ, ← hiν] at hl hr
  exact ⟨hl.trans (add_le_add (le_refl _) herr), hr.trans (add_le_add (le_refl _) herr)⟩

/-- This proposition is not currently a named S43 statement and is not proved
here. The next theorem is only an assembly for its eventual proof. -/
def WholePlaneLocalCoupling : Prop :=
  ∀ ν : ProbabilityMeasure LoopCollection,
    S43.IsWholePlaneNestedCLE4 ν →
    ∀ r ε : ℝ, 0 < r → 0 < ε → ∃ R₀ > (0 : ℝ),
      ∀ R ≥ R₀, ∀ νR : ProbabilityMeasure LoopCollection,
        S43.IsNestedCLE4In (S43.disk R) νR →
        ∃ P : ProbabilityMeasure (LoopCollection × LoopCollection),
          P.map Prod.fst = νR ∧ P.map Prod.snd = ν ∧
          (P : Measure (LoopCollection × LoopCollection))
            {p | ∃ a : NonconstantLoop, a.val.trace ⊆ S43.disk r ∧
              p.1.multiplicity a ≠ p.2.multiplicity a}
            ≤ ENNReal.ofReal ε

/-- Reduction, not the final E1_loops theorem: the remaining construction
obligation is explicit on the left of the implication. -/
theorem local_coupling_reduction_of (h : S43.WholePlane) :
    WholePlaneLocalCoupling → S49.E1_loops := by
  intro hc K ε _hK hε
  obtain ⟨R₀, hR₀, hR⟩ := hc S49.wholeP (wholeP_spec_of h)
    (Real.exp K) ε (Real.exp_pos K) hε
  refine ⟨R₀, hR₀, fun R hRR ν hν F hF hb => ?_⟩
  obtain ⟨P, hP₁, hP₂, herr⟩ := hR R hRR ν hν
  exact within_of_local_coupling (disk_isOpen _) ν S49.wholeP P hP₁ hP₂ ε herr F hF hb

#print axioms within_of_local_coupling
#print axioms local_coupling_reduction_of

end CriticalFK.P606
