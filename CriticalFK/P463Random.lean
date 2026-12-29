import CriticalFK.P212Layer
import CriticalFK.P106Region
import CriticalFK.P106Exc

/-! P463: random continuous paths and random closed sets. Hitting events of a piece of a path between two random times, equality of
two random closed sets, the frontier of a random open set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P463

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A countable dense set of times. -/
def tq (n : ℕ) : ℝ≥0 := S05.rationalTime n

theorem tq_between {a b : ℝ≥0} (h : a < b) : ∃ n, tq n ∈ Ioo a b := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  refine ⟨Encodable.encode q, ?_⟩
  unfold tq S05.rationalTime
  rw [Encodable.encodek]
  have hq : (0 : ℝ) ≤ q := a.coe_nonneg.trans h1.le
  constructor <;> rw [← NNReal.coe_lt_coe] <;> simp only [Option.getD_some, Real.coe_toNNReal _ hq] <;> assumption

/-- A continuous path which is random at each time is random at random times. -/
theorem path_at {Y : Type*} [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : Ω → ℝ≥0 → Y} (hc : ∀ ω, Continuous (T ω)) (hm : ∀ t, Measurable fun ω => T ω t) {S : Ω → ℝ≥0} (hS : Measurable S) :
    Measurable fun ω => T ω (S ω) := by
  have h : Measurable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) => T ω s) := measurable_uncurry_of_continuous_of_measurable hc hm
  exact h.comp (hS.prodMk measurable_id)

/-- The piece of a path between two random times hits an open set. -/
theorem hit_piece {T : Ω → ℝ≥0 → ℂ} (hc : ∀ ω, Continuous (T ω)) (hm : ∀ t, Measurable fun ω => T ω t) {A B : Ω → ℝ≥0}
    (hA : Measurable A) (hB : Measurable B) {O : Set ℂ} (hO : IsOpen O) :
    MeasurableSet {ω | (T ω '' Icc (A ω) (B ω) ∩ O).Nonempty} := by
  have e : {ω | (T ω '' Icc (A ω) (B ω) ∩ O).Nonempty} =
      ({ω | A ω ≤ B ω} ∩ {ω | T ω (A ω) ∈ O}) ∪ ⋃ n, ({ω | A ω ≤ tq n} ∩ {ω | tq n ≤ B ω} ∩ {ω | T ω (tq n) ∈ O}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, hsO⟩
      rcases hs.1.eq_or_lt with h | h
      · exact Or.inl ⟨hs.1.trans hs.2, h ▸ hsO⟩
      · right
        obtain ⟨l, hl, hl2⟩ := exists_Ioc_subset_of_mem_nhds ((hO.preimage (hc ω)).mem_nhds hsO) ⟨A ω, h⟩
        obtain ⟨n, hn⟩ := tq_between (max_lt h hl)
        exact ⟨n, ⟨((le_max_left _ _).trans_lt hn.1).le, hn.2.le.trans hs.2⟩, hl2 ⟨(le_max_right _ _).trans_lt hn.1, hn.2.le⟩⟩
    · rintro (⟨h1, h2⟩ | ⟨n, ⟨h1, h2⟩, h3⟩)
      · exact ⟨_, ⟨_, ⟨le_rfl, h1⟩, rfl⟩, h2⟩
      · exact ⟨_, ⟨_, ⟨h1, h2⟩, rfl⟩, h3⟩
  rw [e]
  refine ((measurableSet_le hA hB).inter (path_at hc hm hA hO.measurableSet)).union (MeasurableSet.iUnion fun n => ?_)
  exact ((measurableSet_le hA measurable_const).inter (measurableSet_le measurable_const hB)).inter (hm _ hO.measurableSet)

/-- A random closed set, by its hitting events. -/
def Hits (F : Ω → Set ℂ) : Prop := ∀ O : Set ℂ, IsOpen O → MeasurableSet {ω | (F ω ∩ O).Nonempty}

theorem Hits.closure {F : Ω → Set ℂ} (h : Hits F) : Hits fun ω => _root_.closure (F ω) := fun O hO => by
  have : {ω | (_root_.closure (F ω) ∩ O).Nonempty} = {ω | (F ω ∩ O).Nonempty} := by
    ext ω; exact closure_inter_open_nonempty_iff hO
  rw [this]; exact h O hO

theorem Hits.union {F G : Ω → Set ℂ} (h : Hits F) (h' : Hits G) : Hits fun ω => F ω ∪ G ω := fun O hO => by
  have : {ω | ((F ω ∪ G ω) ∩ O).Nonempty} = {ω | (F ω ∩ O).Nonempty} ∪ {ω | (G ω ∩ O).Nonempty} := by
    ext ω
    show ((F ω ∪ G ω) ∩ O).Nonempty ↔ (F ω ∩ O).Nonempty ∨ (G ω ∩ O).Nonempty
    rw [union_inter_distrib_right, union_nonempty]
  rw [this]; exact (h O hO).union (h' O hO)

theorem hits_const (F : Set ℂ) : Hits fun _ : Ω => F := fun _ _ => MeasurableSet.const _

theorem sub_of_hits {A B : Set ℂ} (hB : IsClosed B) (h : ∀ n, (A ∩ (P201.bl n : Set ℂ)).Nonempty → (B ∩ (P201.bl n : Set ℂ)).Nonempty) :
    A ⊆ B := fun z hz => by
  by_contra hn
  obtain ⟨n, hn1, hn2⟩ := P201.exists_bl hB.isOpen_compl hn
  obtain ⟨w, hw, hw2⟩ := h n ⟨z, hz, hn1⟩
  exact hn2 hw2 hw

/-- Two random closed sets agree on a measurable set. -/
theorem Hits.eq {F G : Ω → Set ℂ} (h : Hits F) (h' : Hits G) (hF : ∀ ω, IsClosed (F ω)) (hG : ∀ ω, IsClosed (G ω)) :
    MeasurableSet {ω | F ω = G ω} := by
  have e : {ω | F ω = G ω} = ⋂ n, {ω | (F ω ∩ (P201.bl n : Set ℂ)).Nonempty ↔ (G ω ∩ (P201.bl n : Set ℂ)).Nonempty} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h n => by rw [h], fun h => (sub_of_hits (hG ω) fun n => (h n).1).antisymm (sub_of_hits (hF ω) fun n => (h n).2)⟩
  rw [e]
  exact MeasurableSet.iInter fun n => (h _ (P201.bl n).isOpen).iff (h' _ (P201.bl n).isOpen)

theorem frontier_ball_iff {U : Set ℂ} (hU : IsOpen U) (c : ℂ) (r : ℝ) :
    (frontier U ∩ ball c r).Nonempty ↔ (U ∩ ball c r).Nonempty ∧ ¬ ball c r ⊆ U := by
  constructor
  · rintro ⟨z, hz, hb⟩
    refine ⟨?_, fun h => ?_⟩
    · obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 (frontier_subset_closure hz) _ isOpen_ball hb
      exact ⟨w, hw', hw⟩
    · rw [hU.frontier_eq] at hz; exact hz.2 (h hb)
  · rintro ⟨h1, h2⟩
    by_contra h
    rw [not_nonempty_iff_eq_empty, inter_comm] at h
    have hp := (convex_ball c r).isPreconnected
    refine h2 ((isPreconnected_iff_subset_of_disjoint.1 hp) U (closure U)ᶜ hU isClosed_closure.isOpen_compl (fun z hz => ?_) ?_ |>.resolve_right ?_)
    · by_cases hz' : z ∈ closure U
      · left
        by_contra hz2
        have : z ∈ ball c r ∩ frontier U := ⟨hz, by rw [hU.frontier_eq]; exact ⟨hz', hz2⟩⟩
        rw [h] at this; exact this
      · exact Or.inr hz'
    · rw [eq_empty_iff_forall_notMem]; rintro z ⟨-, h3, h4⟩; exact h4 (subset_closure h3)
    · intro h3
      obtain ⟨w, hw, hw'⟩ := h1
      exact h3 hw' (subset_closure hw)

/-- The frontier of a random open set is a random closed set. -/
theorem hits_frontier {U : Ω → Window} (hU : Measurable U) : Hits fun ω => frontier (points (U ω)) := by
  have hb : ∀ c r, MeasurableSet {ω | (frontier (points (U ω)) ∩ ball c r).Nonempty} := fun c r => by
    have e : {ω | (frontier (points (U ω)) ∩ ball c r).Nonempty} =
        (⋃ n, {ω | S10.rationalPoint n ∈ points (U ω)} ∩ {_ω | S10.rationalPoint n ∈ ball c r}) ∩
          (⋂ n : ℕ, {ω | closedBall c (r - 1 / ((n : ℝ) + 1)) ⊆ points (U ω)})ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_compl_iff, mem_iInter]
      rw [frontier_ball_iff (U := points (U ω)) (U ω).isOpen]
      refine and_congr ⟨fun h => ?_, fun ⟨n, h1, h2⟩ => ⟨_, h1, h2⟩⟩ (not_congr ⟨fun h n => ?_, fun h z hz => ?_⟩)
      · obtain ⟨n, hn⟩ := P202.denseRange_rationalPoint.exists_mem_open ((U ω).isOpen.inter isOpen_ball) h
        exact ⟨n, hn.1, hn.2⟩
      · refine (closedBall_subset_ball ?_).trans h
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball.1 hz))
        exact h n (mem_closedBall.2 (by linarith))
    rw [e]
    refine (MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ (MeasurableSet.const _)).inter (MeasurableSet.iInter fun n => ?_).compl
    · exact (hU.prodMk measurable_const) MoT.S05M2.meas_mem
    · exact MoT.S05M2.meas_ball hU _ _
  intro O hO
  have e : {ω | (frontier (points (U ω)) ∩ O).Nonempty} = ⋃ k : ℕ, ⋃ _ : ball (InteractingSLE.ratDiscCenter k) (InteractingSLE.ratDiscRadius k) ⊆ O,
      {ω | (frontier (points (U ω)) ∩ ball (InteractingSLE.ratDiscCenter k) (InteractingSLE.ratDiscRadius k)).Nonempty} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨z, hz, hzO⟩
      obtain ⟨k, hk, hkO⟩ := InteractingSLE.exists_ratDisc hO hzO
      exact ⟨k, ball_subset_closedBall.trans hkO, z, hz, hk⟩
    · rintro ⟨k, hk, z, hz, hz'⟩
      exact ⟨z, hz, hk hz'⟩
  rw [e]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hb _ _

end CriticalFK.P463
