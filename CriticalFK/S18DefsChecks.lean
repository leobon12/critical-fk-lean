import CriticalFK.S18DefsScale

noncomputable section
open Set MeasureTheory ProbabilityTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S18

theorem windingQuantile_zero_measure : windingQuantile 0 0 = ∞ := by
  simp [windingQuantile]

theorem windingQuantile_dirac_one : windingQuantile (Measure.dirac 1) 0 = 1 := by
  unfold windingQuantile
  have hs : {t : ℝ≥0∞ | ENNReal.ofReal (1 - (0 : ℝ)) ≤ Measure.dirac 1 (Iic t)} =
      Ici 1 := by
    ext t
    by_cases ht : 1 ≤ t <;> simp [Measure.dirac_apply', ht]
  rw [hs]
  exact csInf_Ici

/-- A bad quantile does not produce an invalid real scale. -/
theorem A_fallback (ν : ℕ → Measure ℝ≥0∞) (ε : ℝ) (N : ℕ)
    (h : ¬ (0 < windingQuantile (ν N) ε ∧ windingQuantile (ν N) ε < ∞)) :
    A ν ε N = 1 := by simp [A, h]

/-- The fallback is visibly not used on the valid branch. -/
theorem A_valid (ν : ℕ → Measure ℝ≥0∞) (ε : ℝ) (N : ℕ)
    (h : 0 < windingQuantile (ν N) ε ∧ windingQuantile (ν N) ε < ∞) :
    A ν ε N = (windingQuantile (ν N) ε).toReal := by simp [A, h]

theorem scale_constant (a P : ℝ) : scale (fun _ => a) P = a := rfl

theorem scale_clamped (a : ℕ → ℝ) (P : ℝ)
    (h : Int.floor (Real.log P / Real.log 2) ≤ 0) : scale a P = a 0 := by
  simp [scale, dyadicIndex, Int.toNat_of_nonpos h]

theorem throughout_empty {Ω : Type} [MeasurableSpace Ω]
    (f : ℝ≥0∞ → Ω → Prop) (a : ℝ≥0∞) : throughout ∅ f a := by
  simp [throughout]

example (μ : Measure Unit) :
    RetainedTransport μ μ univ id id (Kernel.id : Kernel Unit Unit) 1 univ := by
  refine ⟨inferInstance, ?_, ?_⟩
  · simp only [Measure.restrict_univ, one_smul]
    change μ.bind Measure.dirac ≤ μ
    simp
  · exact Filter.Eventually.of_forall (fun _ => Filter.Eventually.of_forall (fun _ =>
      ⟨Subsingleton.elim _ _, mem_univ _⟩))

theorem arcGeodesic_finite {O : Window} (d : P02.Distance O) (U : Set O)
    (p q : O) (L : ℝ) (γ : C(ℝ, O)) (h : ArcGeodesic d U p q L γ) :
    P02.internalDistance d U p q < ∞ := by
  rcases h with ⟨_, _, _, _, _, _, _, hlength⟩
  rw [hlength]
  exact ENNReal.ofReal_lt_top

theorem zeroRecipe_supported : zeroRecipe.Supported ∅ univ := by
  refine ⟨contDiff_const, contDiff_const, ?_, ?_, by simp, subset_univ _⟩
  all_goals simp [HasCompactSupport, zeroRecipe]

/-- Raw witness data are nonempty for every nonempty ordinary window. -/
def trivialWitness {O : Window} (p : O) : Witness O :=
  ⟨univ, univ, {p}, p, p, 1, 2, 2⟩

theorem trivialWitness_not_safe {O : Window} (p : O) :
    ¬ (trivialWitness p).Safe := by
  simp [Witness.Safe, trivialWitness]

/-- These are actual finite empty sums, not real infima with junk values. -/
theorem VisitInput.outputWeight_empty {Ω : Type} [MeasurableSpace Ω]
    (v : VisitInput Ω) (N : ℕ) (ω : Ω) (h : v.entries N = ∅) :
    v.outputWeight N ω = 0 := by simp [VisitInput.outputWeight, h]

/-- Nonempty data-only counting interface; no probability theorem is assumed. -/
def emptyVisits : VisitInput Unit :=
  ⟨0, 0, ∅, fun _ => ∅, fun _ => ∅, fun _ _ => 0,
    fun _ _ => ∅, fun _ _ => ∅, 1, 1, 1⟩

theorem emptyVisits_weight (N : ℕ) : emptyVisits.inputWeight N () = 0 := by
  simp [VisitInput.inputWeight, emptyVisits]

/-- The modification record has data witnesses without any convergence,
measurability, success or quasi-invariance assumption. -/
example {Ω I X : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (E : S17.PassageData Ω O W) (g : S15.ShellGeometry) (i : I) (x : X) :
    Nonempty (ModificationInput Ω I X O W) :=
  ⟨⟨0, E, fun _ => 0, fun _ => 0, g, fun _ => ∅,
    fun _ _ => i, fun _ _ => x, 1, 1, 0⟩⟩

/-- Strict retesting cannot be satisfied by zero traversal cost at a positive
threshold and positive required success probability. -/
theorem positive_threshold_excludes_zero (t : ℝ≥0∞) (h : 0 < t) :
    (0 : ℝ≥0∞) ∉ Ici t := by simpa using (not_le.mpr h)

theorem backwards_ratio_zero (a : ℕ → ℝ) (j : ℕ → ℕ) (ξ : ℝ)
    (h : ∀ n, 0 < a n) (k : ℕ) :
    a (j k - 0) / (a (j k) * weight ξ 0) = 1 := by
  simp [weight_zero, ne_of_gt (h (j k))]

theorem backwardLimits_constant :
    (fun _ : ℕ => (1 : ℝ)) ∈ BackwardLimits (fun _ => 1) 0 (fun _ => True) := by
  refine ⟨id, Filter.tendsto_id, ?_, ?_⟩
  · intro i
    filter_upwards [Filter.eventually_ge_atTop i] with k hk
    exact ⟨hk, trivial⟩
  · intro i
    simpa [weight] using
      (Filter.tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (1 : ℝ))
        Filter.atTop (nhds 1))

end CriticalFK.S18
