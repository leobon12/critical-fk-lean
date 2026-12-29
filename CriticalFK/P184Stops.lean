import CriticalFK.P114HorizontalMain
import CriticalFK.S07DefsGood
import CriticalFK.P184Transfer

/-! P184, part 7. The negative aperture clause of L4.8 at every rational state and at every
state of a cut, for a good starting split. The time family is that of P114, built here at one
given split from its own regularity and clock clauses. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P184
open CriticalFK.S05 CriticalFK.P114

/-- Before every surviving time there are cuts in every interval. -/
theorem active_at {γ : ℝ} {z : ℝ × ℝ} (h2z : S07.RegularAt γ z) (hc : S07.ClockAt γ z) (L a b : ℝ≥0)
    (hab : a < b) (hbL : b ≤ L) : ∀ᵐ e ∂pinchExplorationLaw γ z, Survives e L →
      ∃ i, ∃ u ∈ Ioc a b, sideValue (jump e.lengths u) i ≠ 0 := by
  obtain ⟨hm, hprob, hreg⟩ := h2z
  have hc' := ae_of_ae_map hm hc
  have hset : MeasurableSet {e : E | Survives e L →
      ∃ i, ∃ u ∈ Ioc a b, sideValue (jump e.lengths u) i ≠ 0} := by
    have : {e : E | Survives e L → ∃ i, ∃ u ∈ Ioc a b, sideValue (jump e.lengths u) i ≠ 0} =
        (⋂ n : ℕ, quiet L a b (1 / ((n : ℝ) + 1)))ᶜ := by
      ext e
      simp only [mem_ofPred_eq, mem_compl_iff, mem_iInter]
      constructor
      · intro h hq
        obtain ⟨i, u, hu, hne⟩ := h (hq 0).1
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hne)
        exact (hq n).2 ⟨i, u, hu, hn⟩
      · intro h hs
        by_contra hno
        refine h fun n => ⟨hs, fun ⟨i, u, hu, hi⟩ => hno ⟨i, u, hu, ?_⟩⟩
        exact abs_pos.1 ((Nat.one_div_pos_of_nat (α := ℝ)).trans hi)
    rw [this]
    exact (MeasurableSet.iInter fun n =>
      measurableSet_quiet L a b Nat.one_div_pos_of_nat).compl
  refine (ae_map_iff hm hset).2 ?_
  filter_upwards [hc', hreg] with p hcp hrp hs
  obtain ⟨-, -, -, -, -, -, -, -, hoff⟩ := hrp
  have hsb : Survives (pinchRun γ p.1 p.2) b := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hbL) hs
  have hlim := hcp a b hab.le hsb
  have hpos : (0 : ℝ) < (b : ℝ) - a := sub_pos.2 (NNReal.coe_lt_coe.2 hab)
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hpos)).exists
  have hne : positiveCount (pinchRun γ p.1 p.2).offspring a b ((1 / 2 : ℝ) ^ n) ≠ 0 := by
    intro h0; rw [h0, zero_div] at hn; exact lt_irrefl _ hn
  have hne' : {k | ∃ d, (pinchRun γ p.1 p.2).offspring k = some d ∧ d.positive = true ∧
      InWindow a b ((1 / 2 : ℝ) ^ n) (2 * (1 / 2 : ℝ) ^ n) d}.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hne (by unfold positiveCount; rw [h]; simp)
  obtain ⟨k, d, hd, -, ht, hl⟩ := hne'
  refine ⟨d.side, d.time, ht, fun h0 => ?_⟩
  have h4 := (hoff k d hd).1
  rw [h0, abs_zero] at h4
  have : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  linarith [hl.1]

/-- A measurable time which is a jump of the lengths is the time of a cut. -/
theorem selected_at {γ : ℝ} {z : ℝ × ℝ} (h2z : S07.RegularAt γ z) (T : E → ℝ≥0) (hT : Measurable T)
    (hj : ∀ᵐ e ∂pinchExplorationLaw γ z, Survives e (T e) → ∃ i, sideValue (jump e.lengths (T e)) i ≠ 0) :
    ∀ᵐ e ∂pinchExplorationLaw γ z, Survives e (T e) → SelectedJump e (T e) := by
  obtain ⟨hm, hprob, hreg⟩ := h2z
  have hs1 : MeasurableSet {e : E | Survives e (T e)} :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp hT) measurable_lifetime
  have hset : MeasurableSet {e : E | Survives e (T e) → SelectedJump e (T e)} := by
    have : {e : E | Survives e (T e) → SelectedJump e (T e)} =
        {e : E | Survives e (T e)}ᶜ ∪ {e | SelectedJump e (T e)} := by
      ext e; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
    rw [this]
    exact hs1.compl.union (measurableSet_selected hT)
  refine (ae_map_iff hm hset).2 ?_
  filter_upwards [ae_of_ae_map hm hj, hreg] with p hjp hrp hs
  obtain ⟨-, -, -, -, -, -, -, hon, -⟩ := hrp
  obtain ⟨i, hi⟩ := hjp hs
  obtain ⟨d, ⟨⟨n, hn⟩, ht, -⟩, -⟩ := hon _ i hs hi
  exact ⟨n, d, hn, ht⟩

/-- One admissible family contains every time of a cut before death. -/
theorem jump_states_at {γ : ℝ} {z : ℝ × ℝ} (h2z : S07.RegularAt γ z) (hc : S07.ClockAt γ z) :
    ∃ S : ℕ → E → ℝ≥0, AdmissibleStates (pinchExplorationLaw γ z) S ∧
      ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)), ∀ k a,
        (pinchRun γ p.1 p.2).offspring k = some a → Survives (pinchRun γ p.1 p.2) a.time →
        0 < a.perimeter → ∃ n, S n (pinchRun γ p.1 p.2) = a.time := by
  have hprob := h2z.2.1
  have hreg := h2z.2.2
  have hstates := fun j : ℚ × ℕ × ℕ => exists_state (active_at h2z hc) (selected_at h2z)
    (j.1 : ℝ).toNNReal j.2.1 (Nat.one_div_pos_of_nat (α := ℝ) (n := j.2.2))
  choose T hadm hfirst using hstates
  set S : ℕ → E → ℝ≥0 := fun n => T ((Encodable.decode (α := ℚ × ℕ × ℕ) n).getD (0, 0, 0)) with hS
  refine ⟨S, fun n => hadm _, ?_⟩
  filter_upwards [hreg] with p hrp k a ha hs hper
  obtain ⟨-, -, -, -, hpos, hrem, -, -, hoff⟩ := hrp
  have hj := (hoff k a ha).1
  obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hper
  have ht0 : 0 < a.time := by
    rcases eq_or_ne a.time 0 with h | h
    · rw [h, jump_at_zero, abs_zero] at hj
      exact absurd hj hper.ne'
    · exact pos_iff_ne_zero.2 h
  obtain ⟨N, hN⟩ := exists_nat_ge a.time
  obtain ⟨q, hq, hmin⟩ := exists_rat_before (pinchRun γ p.1 p.2).lengths ht0 N
    (Nat.one_div_pos_of_nat (α := ℝ) (n := m))
  have hf := hfirst (q, N, m) (hq.trans_le hN)
  refine ⟨Encodable.encode ((q, N, m) : ℚ × ℕ × ℕ), ?_⟩
  simp only [hS, Encodable.encodek, Option.getD_some]
  refine hf.2 _ a.time a.side ⟨hq, hN⟩ ?_ hmin
  rw [← hj]; exact hm'

/-- What is used at a state of an approximating branch. -/
def StateGood (e : E) (s : ℝ≥0) : Prop :=
  NegAt e s ∧ ∀ c, e.remaining s = some c → ContinuousOn c.chart (Metric.closedBall 0 1)

theorem stateGood_of {e : E} {S : ℕ → ℝ≥0} (h : StackRule e S) (n : ℕ) : StateGood e (S n) := by
  refine ⟨fun k c a h' hk hs hneg hlt ha h0 h1 h2 h3 => ?_, fun c hc => (h.1.1 n c hc).1⟩
  exact ((h.2.2.1 k c hk hs).2.2.2.2.2.2.2.2.2.2 hneg n a h' hlt ha h0 h1 h2 h3).1

theorem states_good {γ : ℝ} {z : ℝ × ℝ} (hz : S07.GoodSplit γ z) :
    ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)), let e : E := pinchRun γ p.1 p.2
      (∀ q : ℚ, StateGood e (Real.toNNReal q)) ∧
      (∀ k c, e.offspring k = some c → Survives e c.time ∧ StateGood e c.time ∧
        ContinuousOn c.chart (Metric.closedBall 0 1)) := by
  obtain ⟨-, -, -, -, hclock, hstack, -, hreg, hread, -⟩ := hz
  obtain ⟨S, hS, hall⟩ := jump_states_at hreg hclock
  set S' : ℕ → E → ℝ≥0 := fun n => (Encodable.decode (α := ℚ) n).elim (fun _ => 0) fun q _ => Real.toNNReal q
    with hS'
  have hadm : AdmissibleStates (pinchExplorationLaw γ z) S' := by
    intro n
    left
    rcases h : Encodable.decode (α := ℚ) n with _ | q
    · exact ⟨0, by simp only [hS', h]; rfl⟩
    · exact ⟨Real.toNNReal q, by simp only [hS', h]; rfl⟩
  filter_upwards [hstack S hS, hstack S' hadm, hall, hread] with p h1 h2 h3 h4
  refine ⟨fun q => ?_, fun k c hk => ?_⟩
  · have := stateGood_of h2 (Encodable.encode q)
    simp only [hS', Encodable.encodek] at this
    exact this
  · obtain ⟨-, hs, hper, -⟩ := h4.2 k c hk
    obtain ⟨n, hn⟩ := h3 k c hk hs hper
    exact ⟨hs, hn ▸ stateGood_of h1 n, (h1.1.2.1 k c hk).1⟩

end CriticalFK.P184
