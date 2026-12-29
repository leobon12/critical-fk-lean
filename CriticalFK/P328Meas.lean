import CriticalFK.P328Exits

/-! P328, part 3: the exit times, their number and the clock are measurable in the path. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P328
open CriticalFK.S15

theorem continuous_pathAt₂ : Continuous fun p : Curve ℂ × ℝ => pathAt p.1 p.2 := by
  unfold pathAt
  exact continuous_eval.comp (continuous_fst.prodMk (continuous_timeClamp.comp continuous_snd))

theorem measurable_pathAt {α : Type*} [MeasurableSpace α] {g : α → Curve ℂ} {τ : α → ℝ}
    (hg : Measurable g) (hτ : Measurable τ) : Measurable fun a => pathAt (g a) (τ a) :=
  continuous_pathAt₂.measurable.comp (hg.prodMk hτ)

theorem firstExit_le_iff (γ : Curve ℂ) {s a r : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hr : r < 1) :
    firstExit γ s a ≤ r ↔
      ∃ t : Icc (0:ℝ) r, a ≤ t ∧ s ≤ dist (pathAt γ a) (pathAt γ t) := by
  constructor
  · intro h
    have ha1 : a ≤ 1 := by
      by_contra hc
      have : firstExit γ s a = 1 := by
        rw [firstExit, if_neg]
        rintro ⟨t, ht, -⟩
        exact hc (ht.1.trans ht.2)
      linarith
    obtain ⟨h1, -, -, -, h5⟩ := firstExit_spec γ hs ha1
    exact ⟨⟨_, ha.trans h1, h⟩, h1, h5 (h.trans_lt hr)⟩
  · rintro ⟨t, h1, h2⟩
    by_contra hc
    exact absurd h2 (not_le.2 ((firstExit_spec γ hs (h1.trans (t.2.2.trans hr.le))).2.2.2.1 t
      ⟨h1, t.2.2.trans_lt (not_le.1 hc)⟩))

theorem firstExit_le_one (γ : Curve ℂ) {s a : ℝ} (hs : 0 < s) : firstExit γ s a ≤ 1 := by
  rcases le_or_gt a 1 with h | h
  · exact (firstExit_spec γ hs h).2.1
  · rw [firstExit, if_neg]
    rintro ⟨t, ht, -⟩
    exact absurd (ht.1.trans ht.2) (not_le.2 h)

theorem measurable_firstExit {s : ℝ} (hs : 0 < s) :
    Measurable fun p : Curve ℂ × ℝ => firstExit p.1 s (max 0 p.2) := by
  refine measurable_of_Iic fun r => ?_
  rcases lt_or_ge r 1 with hr | hr
  · have hc : IsClosed {q : Icc (0:ℝ) r × (Curve ℂ × ℝ) | max 0 q.2.2 ≤ (q.1 : ℝ) ∧
        s ≤ dist (pathAt q.2.1 (max 0 q.2.2)) (pathAt q.2.1 q.1)} := by
      have h1 : Continuous fun q : Icc (0:ℝ) r × (Curve ℂ × ℝ) =>
          pathAt q.2.1 (max 0 q.2.2) :=
        continuous_pathAt₂.comp (f := fun q : Icc (0:ℝ) r × (Curve ℂ × ℝ) =>
          (q.2.1, max 0 q.2.2)) (by fun_prop)
      have h2 : Continuous fun q : Icc (0:ℝ) r × (Curve ℂ × ℝ) => pathAt q.2.1 q.1 :=
        continuous_pathAt₂.comp (f := fun q : Icc (0:ℝ) r × (Curve ℂ × ℝ) =>
          (q.2.1, (q.1 : ℝ))) (by fun_prop)
      have h3 : Continuous fun q : Icc (0:ℝ) r × (Curve ℂ × ℝ) => max 0 q.2.2 := by fun_prop
      have h4 : Continuous fun q : Icc (0:ℝ) r × (Curve ℂ × ℝ) => (q.1 : ℝ) := by fun_prop
      exact (isClosed_le h3 h4).inter
        (isClosed_le continuous_const (h1.dist h2))
    have := (isClosedMap_snd_of_compactSpace _ hc).measurableSet
    convert this using 1
    ext p
    simp only [mem_preimage, mem_Iic, firstExit_le_iff p.1 hs (le_max_left 0 p.2) hr,
      mem_image, mem_setOf_eq, Prod.exists, exists_eq_right]
  · rw [show (fun p : Curve ℂ × ℝ => firstExit p.1 s (max 0 p.2)) ⁻¹' Iic r = univ from
      eq_univ_of_forall fun p => (firstExit_le_one p.1 hs).trans hr]
    exact MeasurableSet.univ

theorem measurable_greedy {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Measurable fun γ : Curve ℂ => greedyTime γ s n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h : (fun γ : Curve ℂ => greedyTime γ s (n+1)) = fun γ =>
        if greedyTime γ s n < 1 then firstExit γ s (max 0 (greedyTime γ s n)) else 1 := by
      funext γ
      rw [greedyTime, max_eq_right (greedy_mem γ hs n).1]
    rw [h]
    exact Measurable.ite (measurableSet_lt ih measurable_const)
      ((measurable_firstExit hs).comp (measurable_id.prodMk ih)) measurable_const

theorem measurable_terminal {s : ℝ} (hs : 0 < s) :
    Measurable fun γ : Curve ℂ => terminalExit γ s := by
  refine measurable_of_Ioi fun n => ?_
  have : (fun γ : Curve ℂ => terminalExit γ s) ⁻¹' Ioi n = {γ | greedyTime γ s n < 1} := by
    ext γ
    exact lt_terminal_iff γ hs n
  rw [this]
  exact measurableSet_lt (measurable_greedy hs n) measurable_const

/-- Sums over the complete exits are measurable. -/
theorem measurable_sum_complete {s : ℝ} (hs : 0 < s) (g : ℕ → Curve ℂ → ℝ)
    (hg : ∀ j, Measurable (g j)) :
    Measurable fun γ : Curve ℂ => ∑ j ∈ completeExits γ s, g j γ := by
  let H : Curve ℂ × ℕ → ℝ := fun p => ∑ j ∈ Finset.range p.2,
    if s ≤ dist (pathAt p.1 (greedyTime p.1 s j)) (pathAt p.1 (greedyTime p.1 s (j+1)))
      then g j p.1 else 0
  have hH : Measurable H := by
    refine measurable_from_prod_countable_left fun n => ?_
    change Measurable fun γ : Curve ℂ => ∑ j ∈ Finset.range n,
      if s ≤ dist (pathAt γ (greedyTime γ s j)) (pathAt γ (greedyTime γ s (j+1)))
        then g j γ else 0
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    exact Measurable.ite (measurableSet_le measurable_const
      ((measurable_pathAt measurable_id (measurable_greedy hs j)).dist
        (measurable_pathAt measurable_id (measurable_greedy hs (j+1))))) (hg j) measurable_const
  have : (fun γ : Curve ℂ => ∑ j ∈ completeExits γ s, g j γ) =
      fun γ => H (γ, terminalExit γ s) := by
    funext γ
    simp only [H, completeExits, if_pos hs, Finset.sum_filter]
  rw [this]
  exact hH.comp (measurable_id.prodMk (measurable_terminal hs))

theorem measurable_scaleClock {s : ℝ} (hs : 0 < s) (t : ℝ) :
    Measurable fun γ : Curve ℂ => scaleClock γ s t := by
  have h1 := measurable_sum_complete hs (fun _ _ => 1) fun _ => measurable_const
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  refine h1.inv.mul (measurable_sum_complete hs (fun j γ =>
    intervalClock (greedyTime γ s j) (greedyTime γ s (j+1)) t) fun j => ?_)
  have := measurable_greedy hs j
  have := measurable_greedy hs (j+1)
  unfold intervalClock
  fun_prop

end CriticalFK.P328
