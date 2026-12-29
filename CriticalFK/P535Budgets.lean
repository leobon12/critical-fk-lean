import CriticalFK.P535Core
import CriticalFK.P502Observations

/-! Borel simultaneous budgets on the actual finite samples. -/
noncomputable section
open Set MeasureTheory Topology
open scoped ENNReal Classical
namespace CriticalFK.P535
open I01

theorem acceptsAt_open {X : Type*} [TopologicalSpace X] (t : S12.BufferedTest X)
    (hp : ∀ i, IsOpen (t.port i)) (hc : IsOpen t.confinement)
    (hs : ∀ q ∈ t.subpaths, IsOpen q.2.2) (visit : Fin t.ports → ℝ) :
    IsOpen {p : C(ℝ, X) | t.AcceptsAt p visit} := by
  have hport : IsOpen {p : C(ℝ, X) | ∀ i, visit i ∈ Icc 0 1 ∧ p (visit i) ∈ t.port i} := by
    simp only [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact (P502.isOpen_const_set _).inter ((hp i).preimage (continuous_eval_const _))
  have hconf : IsOpen {p : C(ℝ, X) | p '' Icc 0 1 ⊆ t.confinement} := by
    simpa only [mapsTo_iff_image_subset] using
      ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hc
  have hsub : IsOpen {p : C(ℝ, X) | ∀ q ∈ t.subpaths, q.1 ≤ q.2.1 ∧
      p '' Icc (visit q.1) (visit q.2.1) ⊆ q.2.2} := by
    have he : {p : C(ℝ, X) | ∀ q ∈ t.subpaths, q.1 ≤ q.2.1 ∧
        p '' Icc (visit q.1) (visit q.2.1) ⊆ q.2.2} =
        ⋂ q ∈ t.subpaths.toFinset, {p : C(ℝ, X) | q.1 ≤ q.2.1 ∧
          p '' Icc (visit q.1) (visit q.2.1) ⊆ q.2.2} := by
      ext p
      simp
    rw [he]
    apply isOpen_biInter_finset
    intro q hq
    have hr : IsOpen {p : C(ℝ, X) | p '' Icc (visit q.1) (visit q.2.1) ⊆ q.2.2} := by
      simpa only [mapsTo_iff_image_subset] using
        ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc (hs q (by simpa using hq))
    exact (P502.isOpen_const_set _).inter hr
  exact (P502.isOpen_const_set _).inter (hport.inter (hconf.inter hsub))

theorem budgeted_accepts_open {X W : Type*} [TopologicalSpace X]
    (t : S12.BudgetedTest X) (hp : ∀ i, IsOpen (t.spatial.port i))
    (hc : IsOpen t.spatial.confinement)
    (hs : ∀ q ∈ t.spatial.subpaths, IsOpen q.2.2)
    (cost : W → ℝ≥0∞) (subcost : W → ℝ → ℝ → ℝ≥0∞) (slack : ℚ) (w : W) :
    IsOpen {p : C(ℝ, X) | t.Accepts (fun _ => p) cost subcost slack w} := by
  unfold S12.BudgetedTest.Accepts
  simp only [ofPred_and, ofPred_exists]
  apply (P502.isOpen_const_set _).inter
  apply isOpen_iUnion
  intro visit
  exact (acceptsAt_open t.spatial hp hc hs visit).inter
    ((P502.isOpen_const_set _).inter (P502.isOpen_const_set _))

theorem bufferedTest_open (c : TestCode) (r : ℕ) :
    (∀ i, IsOpen ((bufferedTest c r).port i)) ∧
    IsOpen (bufferedTest c r).confinement ∧
    ∀ s ∈ (bufferedTest c r).subpaths, IsOpen s.2.2 := by
  refine ⟨fun _ => P502.region_open _ _, P502.region_open _ _, ?_⟩
  intro s hs
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hs
  split_ifs at ha with h
  · cases Option.some.inj ha
    exact P502.region_open _ _

theorem budget_marks_open {k : ℕ} (c : ST1.F (ST4.size k))
    (w : WalkCode) (b : BudgetCode) (r : ℕ) (T : ℝ) (u : Seeds) :
    IsOpen {m : ST1.MarkTriple (ST1.representative c).1.val |
      w.Valid (⟨⟨c,m⟩,u⟩ : FiniteSample k) ∧
        (budgetTest b r).Accepts (walkPoint (⟨⟨c,m⟩,u⟩ : FiniteSample k))
          (fun w => ENNReal.ofReal ((w.steps.length : ℝ) / T))
          (fun w => subpathCost w T) (1 / ((r : ℚ) + 1)) w} := by
  by_cases hv : ∃ m : ST1.MarkTriple (ST1.representative c).1.val,
      w.Valid (⟨⟨c,m⟩,u⟩ : FiniteSample k)
  · obtain ⟨m₀, hm₀⟩ := hv
    have hm (m : ST1.MarkTriple (ST1.representative c).1.val) :
        w.Valid (⟨⟨c,m⟩,u⟩ : FiniteSample k) :=
      (P502.valid_marks c w m₀ m u u).mp hm₀
    have hc := P502.liftWalk_continuous (⟨⟨c,m₀⟩,u⟩ : FiniteSample k) w hm₀
    let F : ST1.MarkTriple (ST1.representative c).1.val → C(ℝ,ST1.Sphere) :=
      fun m => (ST4.uniformization (ST1.representative c).1 m).comp ⟨_, hc⟩
    have hF : Continuous F :=
      (ContinuousMap.continuous_precomp ⟨_, hc⟩).comp (P266.family_continuous _)
    have hopen := budgeted_accepts_open (budgetTest b r)
      (bufferedTest_open b.1 r).1 (bufferedTest_open b.1 r).2.1
      (bufferedTest_open b.1 r).2.2
      (fun w : WalkCode => ENNReal.ofReal ((w.steps.length : ℝ) / T))
      (fun w => subpathCost w T) (1 / ((r : ℚ) + 1)) w
    convert hopen.preimage hF using 1
    ext m
    simp only [mem_ofPred_eq, hm, true_and, mem_preimage, S12.BudgetedTest.Accepts]
    have hf : walkPoint (⟨⟨c,m⟩,u⟩ : FiniteSample k) w = F m := by
      funext t
      exact P502.walkPoint_eq _ _ _
    rw [hf]
  · have he : {m : ST1.MarkTriple (ST1.representative c).1.val |
        w.Valid (⟨⟨c,m⟩,u⟩ : FiniteSample k) ∧
          (budgetTest b r).Accepts (walkPoint (⟨⟨c,m⟩,u⟩ : FiniteSample k))
            (fun w => ENNReal.ofReal ((w.steps.length : ℝ) / T))
            (fun w => subpathCost w T) (1 / ((r : ℚ) + 1)) w} = ∅ := by
      ext m
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun h => (hv ⟨m,h⟩).elim
    rw [he]
    exact isOpen_empty

theorem budget_measurableSet {k : ℕ} (w : WalkCode) (b : BudgetCode)
    (r : ℕ) (T : ℝ) :
    MeasurableSet {x : FiniteSample k | w.Valid x ∧
      (budgetTest b r).Accepts (walkPoint x)
        (fun w => ENNReal.ofReal ((w.steps.length : ℝ) / T))
        (fun w => subpathCost w T) (1 / ((r : ℚ) + 1)) w} := by
  have h : MeasurableSet {s : ST1.Sample (ST4.size k) |
      w.Valid (s, (fun _ => 0)) ∧
      (budgetTest b r).Accepts (walkPoint (s, (fun _ => 0)))
        (fun w => ENNReal.ofReal ((w.steps.length : ℝ) / T))
        (fun w => subpathCost w T) (1 / ((r : ℚ) + 1)) w} := by
    apply P502.sigma_measurableSet
    intro c
    exact (budget_marks_open c w b r T _).measurableSet
  exact h.preimage measurable_fst

theorem jointBudget_measurableSet (k : ℕ) (T : ℝ) (c : MultiBudgetCode) (r : ℕ) :
    MeasurableSet {x : FiniteSample k | jointBudget x T c r} := by
  simp only [jointBudget, ofPred_exists, ofPred_forall]
  exact MeasurableSet.iUnion fun w => MeasurableSet.iInter fun i =>
    budget_measurableSet (w i) (c.get i) r T

theorem D7_3_from_observations (h : I01.ObservationMeasurability) : I01.D7_3 := by
  intro Ω _ x hx T j
  exact ⟨observation_D7_3 h Ω x hx T j,
    budget_D7_3 x hx T j (fun k T q r => jointBudget_measurableSet k T _ r)⟩

theorem D7_3_of : I01.D7_3 :=
  D7_3_from_observations P502.ObservationMeasurability_of

end CriticalFK.P535
