import CriticalFK.S05Statements5
import CriticalFK.P102Tail
import CriticalFK.P102Sums

/-! Lévy–Itô construction, p.40: `StableConstruction` without hypotheses. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory CriticalFK.S05
open scoped ENNReal NNReal Classical
namespace CriticalFK.P102

/-- compensated sum at the dyadic threshold `2^(-n)` -/
def approx (γ : ℝ) (j : RawJumps) (n : ℕ) (t : ℝ≥0) : ℝ := compensatedSum γ j ((1 / 2 : ℝ) ^ n) t

/-- the event on which the construction works -/
structure Regular (γ : ℝ) (j : RawJumps) : Prop where
  good : Good j
  lim : ∀ t, Tendsto (fun n => approx γ j n t) atTop (𝓝 (stableCoordinate γ j t))
  unif : ∀ T : ℕ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : ℝ≥0, (t : ℝ) ≤ T →
    dist (approx γ j n t) (stableCoordinate γ j t) < ε

theorem ae_regular {γ : ℝ} (h : Subcritical γ) : ∀ᵐ j ∂stableJumpsLaw γ, Regular γ j := by
  have h1 : ∀ᵐ j ∂stableJumpsLaw γ, ∀ T : ℕ, ∀ b : Bool, ∀ᶠ n in atTop,
      ∀ t ∈ Icc (0 : ℝ) ((T : ℝ) + 1),
        |mass b n j t - t * rate γ b n| ≤ (1 + ((T : ℝ) + 1) * rateA γ b) * ratio γ ^ n :=
    ae_all_iff.2 fun T => ae_all_iff.2 fun b => ae_osc h b (by positivity)
  filter_upwards [ae_good h, h1] with j hj hosc
  have h2 := uniform_of_geometric (F := approx γ j) (ρ := ratio γ)
    (by unfold ratio; positivity) (half_rpow_lt (by linarith [gap_pos h])) (fun T => by
      refine ⟨(1 + ((T : ℝ) + 1) * rateA γ true) + (1 + ((T : ℝ) + 1) * rateA γ false), ?_⟩
      filter_upwards [hosc T true, hosc T false] with n a1 a2 t ht
      have ht' : (t : ℝ) ∈ Icc (0 : ℝ) ((T : ℝ) + 1) := ⟨t.2, by linarith⟩
      rw [dist_comm, Real.dist_eq, approx, approx, compensatedSum_step γ hj n t, add_mul]
      exact (abs_sub _ _).trans (add_le_add (a1 t ht') (a2 t ht')))
  exact ⟨hj, h2.1, h2.2⟩

theorem Regular.isCadlag {γ : ℝ} {j : RawJumps} (h : Regular γ j) :
    IsCadlag (stableCoordinate γ j) :=
  isCadlag_of_uniform (fun n => isCadlag_compensatedSum γ h.good n) h.unif

theorem Regular.pair {γ : ℝ} {j : RawJumps × RawJumps} (h1 : Regular γ j.1)
    (h2 : Regular γ j.2) :
    IsCadlag fun t => (stableCoordinate γ j.1 t, stableCoordinate γ j.2 t) :=
  h1.isCadlag.continuous_comp₂ h2.isCadlag continuous_id

theorem stablePair_val {γ : ℝ} {j : RawJumps × RawJumps} (h1 : Regular γ j.1)
    (h2 : Regular γ j.2) :
    (stablePair γ j).val = fun t => (stableCoordinate γ j.1 t, stableCoordinate γ j.2 t) := by
  unfold stablePair
  simp only [dite_eq_left (h1.pair h2)]

theorem measurable_term (ε t : ℝ) (k : ℕ) : Measurable fun j : RawJumps => term j ε t k := by
  have : Measurable fun a : ℝ × ℝ => if a.1 ≤ t ∧ ε < |a.2| then a.2 else 0 :=
    Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const measurable_snd.abs)) measurable_snd measurable_const
  exact (MoT.S04J0.measurable_elim 0 this).comp (measurable_pi_apply k)

/-- One coordinate is measurable once it is set to zero off a measurable set of regular lists. -/
theorem measurable_coordinate {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ} {H : Ω → RawJumps}
    (hH : Measurable H) {A : Set Ω} (hA : MeasurableSet A) (hr : ∀ ω ∈ A, Regular γ (H ω))
    (t : ℝ≥0) : Measurable fun ω => if ω ∈ A then stableCoordinate γ (H ω) t else 0 := by
  have h1 : ∀ n, Measurable fun ω => if ω ∈ A then approx γ (H ω) n t else 0 := by
    intro n
    set c := (t : ℝ) * ((jumpCoefficient γ true - jumpCoefficient γ false) /
        (index γ - 1) * eps n ^ (1 - index γ)) with hc
    refine measurable_of_tendsto_metrizable
      (f := fun (m : ℕ) ω => if ω ∈ A then ∑ k ∈ Finset.range m, term (H ω) (eps n) t k - c else 0)
      (fun m => Measurable.ite hA ((Finset.measurable_fun_sum _ fun k _ =>
        (measurable_term (eps n) t k).comp hH).sub_const c) measurable_const) ?_
    refine tendsto_pi_nhds.2 fun ω => ?_
    by_cases hω : ω ∈ A
    · simp only [hω, ite_true]
      obtain ⟨T, hT⟩ := exists_nat_ge (t : ℝ)
      have hs : Summable (term (H ω) (eps n) t) :=
        summable_of_ne_finset_zero (s := ((hr ω hω).good T n).toFinset) fun k hk =>
          term_support hT fun h => hk (((hr ω hω).good T n).mem_toFinset.2 h)
      rw [approx, compensatedSum_eq]
      exact hs.hasSum.tendsto_sum_nat.sub_const c
    · simp [hω]
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun ω => ?_)
  by_cases hω : ω ∈ A
  · simp only [hω, ite_true]
    exact (hr ω hω).lim t
  · simp [hω]

theorem aemeasurable_stablePair {γ : ℝ} {μ : Measure (RawJumps × RawJumps)}
    (h : ∀ᵐ j ∂μ, Regular γ j.1 ∧ Regular γ j.2) : AEMeasurable (stablePair γ) μ := by
  obtain ⟨A, hA, hr, hae⟩ : ∃ A : Set (RawJumps × RawJumps), MeasurableSet A ∧
      (∀ j ∈ A, Regular γ j.1 ∧ Regular γ j.2) ∧ ∀ᵐ j ∂μ, j ∈ A := by
    refine ⟨(toMeasurable μ {j | ¬ (Regular γ j.1 ∧ Regular γ j.2)})ᶜ,
      (measurableSet_toMeasurable _ _).compl, fun j hj => ?_, ?_⟩
    · by_contra hc
      exact hj (subset_toMeasurable _ _ hc)
    · rw [ae_iff]
      simp only [mem_compl_iff, not_not]
      exact (measure_toMeasurable _).trans (ae_iff.1 h)
  refine ⟨fun j => if j ∈ A then stablePair γ j else constantLengths 0, ?_, ?_⟩
  · refine Measurable.subtype_mk (f := fun j =>
      (if j ∈ A then stablePair γ j else constantLengths 0).val) ?_
    refine measurable_pi_iff.2 fun t => ?_
    have : (fun j => (if j ∈ A then stablePair γ j else constantLengths 0).val t) = fun j =>
        ((if j ∈ A then stableCoordinate γ j.1 t else 0),
          (if j ∈ A then stableCoordinate γ j.2 t else 0)) := by
      funext j
      by_cases hj : j ∈ A
      · simp only [hj, ite_true]
        rw [stablePair_val (hr j hj).1 (hr j hj).2]
      · simp only [hj, ite_false]
        rfl
    rw [this]
    exact (measurable_coordinate measurable_fst hA (fun j hj => (hr j hj).1) t).prodMk
      (measurable_coordinate measurable_snd hA (fun j hj => (hr j hj).2) t)
  · filter_upwards [hae] with j hj
    simp [hj]

/-- **Lévy–Itô construction**, p.40. No hypotheses. -/
theorem StableConstruction_of : CriticalFK.S05.StableConstruction := by
  intro γ h
  have hr : ∀ᵐ j ∂(stableJumpsLaw γ).prod (stableJumpsLaw γ),
      Regular γ j.1 ∧ Regular γ j.2 := by
    have : IsProbabilityMeasure (stableJumpsLaw γ) := by unfold stableJumpsLaw; infer_instance
    exact (Measure.quasiMeasurePreserving_fst.ae (ae_regular h)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_regular h))
  refine ⟨aemeasurable_stablePair hr, ?_⟩
  filter_upwards [hr] with j hj
  refine ⟨hj.1.pair hj.2, fun M ε hε => ?_⟩
  obtain ⟨T, hT⟩ := exists_nat_ge (M : ℝ)
  filter_upwards [hj.1.unif T ε hε, hj.2.unif T ε hε] with n h1 h2 t ht
  have ht' : (t : ℝ) ≤ T := (NNReal.coe_le_coe.2 ht.2).trans hT
  rw [stablePair_val hj.1 hj.2, Prod.dist_eq]
  exact max_lt (h1 t ht') (h2 t ht')

end CriticalFK.P102
