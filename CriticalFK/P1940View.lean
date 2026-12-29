import CriticalFK.P650Plan
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! P1940, part 4: the value at any point of a map which is continuous on the closed disk, read from its values on the dense sequence, is a Borel function;
the maps of a step lead from the closed disk into itself. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1940
open P650

theorem dpt_dense : DenseRange dpt := by
  have : Nonempty S07.ClosedDisk := ⟨⟨0,by simp⟩⟩
  exact TopologicalSpace.denseRange_denseSeq _

theorem near_ex (k : ℕ) (y : ℂ) : ∃ i, dist (dpt i : ℂ) y < 1/((k : ℝ)+1) ∨ ∀ j, ¬ dist (dpt j : ℂ) y < 1/((k : ℝ)+1) := by
  by_cases h : ∃ i, dist (dpt i : ℂ) y < 1/((k : ℝ)+1)
  · exact h.imp fun i hi => .inl hi
  · exact ⟨0,.inr (not_exists.1 h)⟩

/-- A point of the sequence at distance less than 1/(k+1), if there is one. -/
def near (k : ℕ) (y : ℂ) : ℕ := Nat.find (near_ex k y)

theorem near_meas (k : ℕ) : Measurable (near k) := by
  have h : ∀ i, MeasurableSet {y : ℂ | dist (dpt i : ℂ) y < 1/((k : ℝ)+1)} := fun i => measurableSet_lt (measurable_const.dist measurable_id) measurable_const
  refine measurable_find (near_ex k) fun i => (h i).union ?_
  have e : {y : ℂ | ∀ j, ¬ dist (dpt j : ℂ) y < 1/((k : ℝ)+1)} = ⋂ j, {y : ℂ | dist (dpt j : ℂ) y < 1/((k : ℝ)+1)}ᶜ := by ext y; simp
  show MeasurableSet {y : ℂ | ∀ j, ¬ dist (dpt j : ℂ) y < 1/((k : ℝ)+1)}
  rw [e]
  exact .iInter fun j => (h j).compl

theorem near_spec (k : ℕ) {y : ℂ} (hy : y ∈ Metric.closedBall (0 : ℂ) 1) : dist (dpt (near k y) : ℂ) y < 1/((k : ℝ)+1) := by
  obtain ⟨i, hi⟩ := dpt_dense.exists_dist_lt (⟨y,hy⟩ : S07.ClosedDisk) (show (0 : ℝ) < 1/((k : ℝ)+1) by positivity)
  exact (Nat.find_spec (near_ex k y)).resolve_right fun h => h i (by rw [dist_comm]; exact hi)

/-- The value at y of the map with the values V on the sequence. -/
def ev (V : ℕ → ℂ) (y : ℂ) : ℂ := limUnder atTop fun k => V (near k y)

theorem ev_meas : Measurable fun q : (ℕ → ℂ) × ℂ => ev q.1 q.2 := by
  refine (StronglyMeasurable.limUnder (f := fun k (q : (ℕ → ℂ) × ℂ) => q.1 (near k q.2)) fun k => Measurable.stronglyMeasurable ?_).measurable
  have h : Measurable fun z : ℕ × (ℕ → ℂ) => z.2 z.1 := measurable_from_prod_countable_right fun i => measurable_pi_apply i
  exact h.comp (((near_meas k).comp measurable_snd).prodMk measurable_fst)

theorem ev_eq {f : ℂ → ℂ} (hf : ContinuousOn f (Metric.closedBall 0 1)) {y : ℂ} (hy : y ∈ Metric.closedBall (0 : ℂ) 1) :
    ev (fun i => f (dpt i)) y = f y := by
  refine Tendsto.limUnder_eq ((hf y hy).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k => (dpt (near k y)).2⟩))
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun k => dist_nonneg) (fun k => (near_spec k hy).le) tendsto_one_div_add_atTop_nhds_zero_nat

theorem map_shut (w : Smp) (n : ℕ) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : (step w).map n z = (step w).shut n ⟨z,hz⟩ := by
  show S48.ext ((step w).shut n) z = _
  unfold S48.ext
  exact dite_eq_left hz

theorem map_cont (w : Smp) (n : ℕ) : ContinuousOn ((step w).map n) (Metric.closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have e : (Metric.closedBall (0 : ℂ) 1).domRestrict ((step w).map n) = (step w).shut n := funext fun z => map_shut w n z.2
  rw [e]
  exact ((step w).shut n).continuous

theorem map_into {w : Smp} (hw : ∀ n c, pc w n = some c → Fits w n c) (n : ℕ) : MapsTo ((step w).map n) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
  intro z hz
  cases hc : pc w n with
  | none =>
    have e : cht w n = id := by unfold cht; rw [hc]
    have h : ContinuousOn (cht w n) (Metric.closedBall 0 1) := by rw [e]; exact continuousOn_id
    rw [step_map h hz, e]; exact hz
  | some c =>
    have h := (hw n c hc).cont
    rw [step_map h hz]
    have h1 : MapsTo (cht w n) (Metric.ball 0 1) (Metric.ball 0 1) := by
      have := (hw n c hc).conf.maps; rwa [P189.points_disk] at this
    have h2 := h1.closure_of_continuousOn (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    rw [closure_ball (0 : ℂ) one_ne_zero] at h2
    exact h2 hz

end CriticalFK.P1940
