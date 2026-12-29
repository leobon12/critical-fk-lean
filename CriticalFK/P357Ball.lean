import CriticalFK.S16StatementsReconstruction

/-! The log-mass reader is a Borel function of the measure. Nothing is assumed on the measure: the
mass of a ball is a supremum over finite unions of sets of a countable basis. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P357

theorem exists_basis_seq : ∃ b : ℕ → Set ℂ, (∀ n, IsOpen (b n)) ∧
    ∀ x : ℂ, ∀ U : Set ℂ, IsOpen U → x ∈ U → ∃ n, x ∈ b n ∧ b n ⊆ U := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis ℂ
  have hne : B.Nonempty := by
    obtain ⟨v, hv, -⟩ := hB.exists_subset_of_mem_open (mem_univ (0 : ℂ)) isOpen_univ
    exact ⟨v, hv⟩
  obtain ⟨b, rfl⟩ := hBc.exists_eq_range hne
  refine ⟨b, fun n => hB.isOpen ⟨n, rfl⟩, fun x U hU hx => ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, h1, h2⟩ := hB.exists_subset_of_mem_open hx hU
  exact ⟨n, h1, h2⟩

def pick (b : ℕ → Set ℂ) (r : ℝ) (N : ℕ) (x : ℂ) : Finset ℕ :=
  (Finset.range N).filter fun i => b i ⊆ Metric.closedBall x (r - 1 / ((N : ℝ) + 1))

theorem measurable_pick (b : ℕ → Set ℂ) (r : ℝ) (N : ℕ) :
    @Measurable ℂ (Finset ℕ) _ ⊤ (pick b r N) := by
  let _ : MeasurableSpace (Finset ℕ) := ⊤
  refine measurable_to_countable' fun s => ?_
  have h1 : ∀ i, MeasurableSet {x : ℂ | b i ⊆ Metric.closedBall x (r - 1 / ((N : ℝ) + 1))} := by
    intro i
    have h2 : {x : ℂ | b i ⊆ Metric.closedBall x (r - 1 / ((N : ℝ) + 1))} =
        ⋂ y ∈ b i, {x : ℂ | dist y x ≤ r - 1 / ((N : ℝ) + 1)} := by
      ext x; simp only [Set.mem_ofPred_eq, mem_iInter]; rfl
    rw [h2]
    exact (isClosed_biInter fun y _ =>
      isClosed_le (continuous_const.dist continuous_id) continuous_const).measurableSet
  have h3 : pick b r N ⁻¹' {s} = ⋂ i : ℕ, {x | i ∈ pick b r N x ↔ i ∈ s} := by
    ext x; simp only [mem_preimage, mem_singleton_iff, mem_iInter, Set.mem_ofPred_eq, Finset.ext_iff]
  rw [h3]
  refine MeasurableSet.iInter fun i => ?_
  have h4 : MeasurableSet {x | i ∈ pick b r N x} := by
    simp only [pick, Finset.mem_filter, Set.ofPred_and]
    exact (MeasurableSet.const _).inter (h1 i)
  by_cases h : i ∈ s
  · simpa only [h, iff_true] using h4
  · have h5 : {x | i ∈ pick b r N x ↔ i ∈ s} = {x | i ∈ pick b r N x}ᶜ := by
      ext x; simp only [Set.mem_ofPred_eq, mem_compl_iff, h, iff_false]
    rw [h5]; exact h4.compl

theorem ball_eq {b : ℕ → Set ℂ} (hb : ∀ x : ℂ, ∀ U : Set ℂ, IsOpen U → x ∈ U → ∃ n, x ∈ b n ∧ b n ⊆ U)
    (r : ℝ) (x : ℂ) : Metric.ball x r = ⋃ N, ⋃ i ∈ pick b r N x, b i := by
  ext y
  simp only [mem_iUnion, exists_prop, pick, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hy
    have hd : 0 < (r - dist y x) / 2 := by have := Metric.mem_ball.1 hy; linarith
    obtain ⟨i, hi, hiU⟩ := hb y (Metric.ball y ((r - dist y x) / 2)) Metric.isOpen_ball
      (Metric.mem_ball_self hd)
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hd
    refine ⟨max (i + 1) M, i, ⟨lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _), ?_⟩, hi⟩
    intro z hz
    have h1 := Metric.mem_ball.1 (hiU hz)
    have h2 : 1 / (((max (i + 1) M : ℕ) : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (M : ℝ) ≤ ((max (i + 1) M : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
      linarith
    rw [Metric.mem_closedBall]
    linarith [dist_triangle z y x]
  · rintro ⟨N, i, ⟨-, hi⟩, hy⟩
    have h1 := Metric.mem_closedBall.1 (hi hy)
    have h2 : 0 < 1 / ((N : ℝ) + 1) := by positivity
    rw [Metric.mem_ball]; linarith

theorem pick_mono (b : ℕ → Set ℂ) (r : ℝ) (x : ℂ) :
    Monotone fun N => ⋃ i ∈ pick b r N x, b i := by
  intro N M h
  refine biUnion_subset_biUnion_left fun i hi => ?_
  have hi' : i ∈ pick b r N x := hi
  show i ∈ pick b r M x
  rw [pick, Finset.mem_filter, Finset.mem_range] at hi' ⊢
  refine ⟨hi'.1.trans_le h, hi'.2.trans (Metric.closedBall_subset_closedBall ?_)⟩
  have : 1 / ((M : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (N : ℝ) ≤ M := by exact_mod_cast h
    linarith
  linarith

/-- The mass of a ball is jointly Borel in the measure and the centre, for all measures. -/
theorem measurable_ball_mass (r : ℝ) :
    Measurable fun p : Measure ℂ × ℂ => p.1 (Metric.ball p.2 r) := by
  obtain ⟨b, hbo, hb⟩ := exists_basis_seq
  have h1 : (fun p : Measure ℂ × ℂ => p.1 (Metric.ball p.2 r)) =
      fun p => ⨆ N, p.1 (⋃ i ∈ pick b r N p.2, b i) := by
    funext p
    rw [ball_eq hb r p.2, (pick_mono b r p.2).measure_iUnion]
  rw [h1]
  refine Measurable.iSup fun N => ?_
  let _ : MeasurableSpace (Finset ℕ) := ⊤
  have h2 : Measurable fun q : Measure ℂ × Finset ℕ => q.1 (⋃ i ∈ q.2, b i) := by
    refine measurable_from_prod_countable_left fun s => ?_
    exact Measure.measurable_coe (Finset.measurableSet_biUnion s fun i _ => (hbo i).measurableSet)
  exact h2.comp (measurable_fst.prodMk ((measurable_pick b r N).comp measurable_snd))

theorem measurable_logBall (m₀ η : ℝ) :
    Measurable fun p : Measure ℂ × ℂ => S16.logBallReader p.1 m₀ η p.2 := by
  unfold S16.logBallReader
  exact ((((measurable_ball_mass (η / 4)).ennreal_toReal.log).const_mul _).add_const _).sub_const _

theorem measurable_tested (m₀ η : ℝ) {φ : ℂ → ℝ} (hφ : Continuous φ) :
    Measurable fun μ : Measure ℂ => S16.testedLogBallReader μ m₀ η φ := by
  have h : Measurable fun p : Measure ℂ × ℂ => φ p.2 * S16.logBallReader p.1 m₀ η p.2 :=
    (hφ.measurable.comp measurable_snd).mul (measurable_logBall m₀ η)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

end CriticalFK.P357
