import CriticalFK.P284Points
import IGBlueprint.Lib.N79_1Standard

/-! P284: `Q3_laplace_unique` — the Laplace functionals determine the law of a pair of chains. No hypotheses. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical unitInterval
open CriticalFK.S41

namespace CriticalFK.P284

theorem std_chain : StandardBorelSpace (RawChain HField) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Option (ℝ × HField)) := Lib.N79_1Std.option_standard
  infer_instance

abbrev Ix : Type := ℕ × List Co

def readings (γ : ℝ) (s t : Side) (r : RawChain HField × RawChain HField) : Ix ⊕ Ix → I :=
  Sum.elim (fun j => ⟨laplace γ s (test j) r.1, laplace_mem _ _ _⟩) fun j => ⟨laplace γ t (test j) r.2, laplace_mem _ _ _⟩

/-- The sum of the tests of a list, on each side. -/
def lsum : List (Ix ⊕ Ix) → BeadTest × BeadTest
  | [] => (tzero, tzero)
  | .inl j :: l => (tadd (test j) (lsum l).1, (lsum l).2)
  | .inr j :: l => ((lsum l).1, tadd (test j) (lsum l).2)

theorem prod_readings {γ : ℝ} {s t : Side} {r : RawChain HField × RawChain HField} (h : Seen γ r.1) (h' : Seen γ r.2) (l : List (Ix ⊕ Ix)) :
    (l.map fun i => (readings γ s t r i : ℝ)).prod = laplace γ s (lsum l).1 r.1 * laplace γ t (lsum l).2 r.2 := by
  induction l with
  | nil => simp [lsum, laplace_zero]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    cases a with
    | inl j => rw [lsum, laplace_add h]; show laplace γ s (test j) r.1 * _ = _; ring
    | inr j => rw [lsum, laplace_add h']; show laplace γ t (test j) r.2 * _ = _; ring

theorem Q3_laplace_unique_of : S41.Q3_laplace_unique := by
  intro γ _ s t μ ν _ _ H E F hF
  have := std_chain
  have Hμ := H μ (by simp)
  have Hν := H ν (by simp)
  have aeY : AEMeasurable (readings γ s t) (μ + ν) := by
    refine aemeasurable_pi_iff.2 fun i => ?_
    cases i with
    | inl j => exact ((Hμ.2 (test j)).1.add_measure (Hν.2 (test j)).1).subtype_mk
    | inr j => exact ((Hμ.2 (test j)).2.add_measure (Hν.2 (test j)).2).subtype_mk
  have good : ∀ᵐ r ∂(μ + ν), Seen γ r.1 ∧ Seen γ r.2 ∧ readings γ s t r = aeY.mk _ r := by
    have h1 : ∀ᵐ r ∂(μ + ν), Seen γ r.1 ∧ Seen γ r.2 := ae_add_measure_iff.2 ⟨Hμ.1, Hν.1⟩
    filter_upwards [h1, aeY.ae_eq_mk] with r a b using ⟨a.1, a.2, b⟩
  obtain ⟨A, hA, mA, hA0⟩ := ae_iff_exists_measurableSet_conull good
  have gA : ∀ᵐ r ∂(μ + ν), r ∈ A := mem_ae_iff.2 hA0
  obtain ⟨gμ, gν⟩ := ae_add_measure_iff.1 gA
  have mY := aeY.measurable_mk
  refine lintegral_eq_of_factor (Y := aeY.mk _) mA gμ gν mY ?_ ?_ ?_
  · have : IsFiniteMeasure (μ.map (aeY.mk _)) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure (ν.map (aeY.mk _)) := Measure.isFiniteMeasure_map _ _
    refine cube_ext fun l => ?_
    have hc : Continuous fun x : Ix ⊕ Ix → I => (l.map fun i => (x i : ℝ)).prod := continuous_list_prod _ fun i _ => by fun_prop
    rw [integral_map mY.aemeasurable hc.measurable.aestronglyMeasurable, integral_map mY.aemeasurable hc.measurable.aestronglyMeasurable]
    have key : ∀ ρ : Measure (RawChain HField × RawChain HField), (∀ᵐ r ∂ρ, r ∈ A) →
        ∫ r, (l.map fun i => (aeY.mk _ r i : ℝ)).prod ∂ρ = ∫ r, laplace γ s (lsum l).1 r.1 * laplace γ t (lsum l).2 r.2 ∂ρ := fun ρ hρ =>
      integral_congr_ae (hρ.mono fun r hr => by
        obtain ⟨a, b, c⟩ := hA r hr
        show (l.map fun i => (aeY.mk _ r i : ℝ)).prod = _
        rw [← c]; exact prod_readings a b l)
    rw [key μ gμ, key ν gν]
    exact E _ _
  · exact hF.comp (((measurable_plainBeads γ).comp measurable_fst).prodMk ((measurable_plainBeads γ).comp measurable_snd))
  · intro x hx y hy hxy
    obtain ⟨a, b, c⟩ := hA x hx
    obtain ⟨a', b', c'⟩ := hA y hy
    rw [← c, ← c'] at hxy
    have e1 := plain_eq s a a' fun j => congrArg Subtype.val (congrFun hxy (.inl j))
    have e2 := plain_eq t b b' fun j => congrArg Subtype.val (congrFun hxy (.inr j))
    simp only [e1, e2]

end CriticalFK.P284
