import CriticalFK.P896Gap1
import CriticalFK.F13VertexGeometry

/-! P898: concatenation of two finite primal walks (`P502.Gap3`). If one list of edges is
empty the other walk is the answer; otherwise the lists are appended. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P898
open I01 P502 P896

/-- Two walks with equal lifted points have equal chart points. -/
theorem draw_eq_iff {k : ℕ} {x : FiniteSample k} {q : WalkChart} {u v : WalkCode}
    (hu : walkAvailable x u q) (hv : walkAvailable x v q) (s t : unitInterval) :
    walkDraw x u q s = walkDraw x v q t ↔ liftWalk x.1.1 u s = liftWalk x.1.1 v t := by
  obtain ⟨e, he⟩ := uniformization_homeomorph (ST1.representative x.1.1).1 x.1.2
  rw [← (chartEmbedding_open q).injective.eq_iff, walkDraw_embedded, walkDraw_embedded,
    dite_eq_left hu.2, dite_eq_left hv.2, walkPoint_eq, walkPoint_eq, he, he,
    e.injective.eq_iff]

theorem time_eq {N i : ℕ} (hi : i ≤ N) :
    max (0:ℝ) (min 1 ((i:ℝ) / N)) = (i:ℝ) / N := by
  have h1 : (i:ℝ) / N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hi) (Nat.cast_nonneg _)
  rw [min_eq_right h1, max_eq_right (by positivity)]

theorem vertex_eq_iff {k : ℕ} {x : FiniteSample k} {q : WalkChart} {u v : WalkCode}
    (hu : walkAvailable x u q) (hv : walkAvailable x v q) {a b : ℕ}
    (ha : a ≤ u.steps.length) (hb : b ≤ v.steps.length) :
    walkVertex x u q a = walkVertex x v q b ↔
      liftVertex x.1.1 (u.at a) = liftVertex x.1.1 (v.at b) := by
  unfold walkVertex
  rw [draw_eq_iff hu hv]
  simp only [time_eq ha, time_eq hb]
  rw [liftWalk_vertex hu.1 ha, liftWalk_vertex hv.1 hb]

theorem lift_zero {k : ℕ} {x : FiniteSample k} {w : WalkCode} (hw : w.Valid x) :
    liftWalk x.1.1 w 0 = liftVertex x.1.1 (w.at 0) := by
  simpa using liftWalk_vertex hw (Nat.zero_le _)

theorem lift_one {k : ℕ} {x : FiniteSample k} {w : WalkCode} (hw : w.Valid x) :
    liftWalk x.1.1 w 1 = liftVertex x.1.1 (w.at w.steps.length) := by
  rcases Nat.eq_zero_or_pos w.steps.length with h | h
  · rw [liftWalk_empty _ w h, at_empty w h]
  · have hN : (w.steps.length:ℝ) ≠ 0 := by exact_mod_cast h.ne'
    simpa [div_self hN] using liftWalk_vertex hw le_rfl

/-- The endpoint hypothesis is an incidence of primal vertices. -/
theorem join_cls {k : ℕ} {x : FiniteSample k} {q : WalkChart} {u v : WalkCode}
    (hu : walkAvailable x u q) (hv : walkAvailable x v q)
    (h : walkDraw x u q 1 = walkDraw x v q 0) :
    cls x (u.at u.steps.length) = cls x (v.at 0) := by
  rw [draw_eq_iff hu hv] at h
  have h' : liftWalk x.1.1 u 1 = liftWalk x.1.1 v 0 := h
  rw [lift_one hu.1, lift_zero hv.1] at h'
  exact F13.vertexPoint_injective (ST1.representative x.1.1).1.val h'

def join (u v : WalkCode) : WalkCode := ⟨u.start, u.steps ++ v.steps⟩

theorem join_length (u v : WalkCode) :
    (join u v).steps.length = u.steps.length + v.steps.length := by simp [join]

theorem join_left (u v : WalkCode) {i : ℕ} (hi : i < u.steps.length) :
    (join u v).at i = u.at i := by
  rw [at_lt _ (by rw [join_length]; omega), at_lt _ hi]
  simp [join, hi]

theorem join_right (u v : WalkCode) (hv : 0 < v.steps.length) {i : ℕ}
    (hi : i ≤ v.steps.length) : (join u v).at (u.steps.length + i) = v.at i := by
  have key : ∀ j < v.steps.length, (join u v).at (u.steps.length + j) = v.at j := by
    intro j hj
    rw [at_lt _ (by rw [join_length]; omega), at_lt _ hj]
    simp [join]
  rcases hi.lt_or_eq with h | rfl
  · exact key i h
  · have h := at_length (join u v) (by rw [join_length]; omega)
    rw [join_length, show u.steps.length + v.steps.length - 1 =
      u.steps.length + (v.steps.length - 1) by omega, key (v.steps.length - 1) (by omega)] at h
    rw [h, at_length v hv]

theorem join_valid {k : ℕ} {x : FiniteSample k} {u v : WalkCode} (hu : u.Valid x)
    (hv : v.Valid x) (h0 : 0 < u.steps.length) (h1 : 0 < v.steps.length)
    (hj : cls x (u.at u.steps.length) = cls x (v.at 0)) : (join u v).Valid x := by
  refine ⟨hu.1, ?_, ?_, ?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact hu.2.1 d h
    · exact hv.2.1 d h
  · rw [join_left u v h0]
    exact hu.2.2.1
  · intro i hi
    rw [join_length] at hi
    by_cases h : i < u.steps.length
    · rw [join_left u v h]
      by_cases h' : i + 1 < u.steps.length
      · rw [join_left u v h']
        exact hu.2.2.2 i h
      · have he : i + 1 = u.steps.length := by omega
        have hs := hu.2.2.2 i h
        rw [he] at hs ⊢
        rw [← add_zero u.steps.length, join_right u v h1 (Nat.zero_le _)]
        exact hs.trans hj
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
      rw [add_assoc, join_right u v h1 (by omega), join_right u v h1 (by omega)]
      exact hv.2.2.2 j (by omega)

/-- Every time of a nonempty walk lies on one of its edges. -/
theorem time_split {N : ℕ} (hN : 0 < N) (t : unitInterval) :
    ∃ (i : ℕ) (s : ℝ), i < N ∧ 0 ≤ s ∧ s ≤ 1 ∧ (t:ℝ) = (i + s) / N := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  rcases t.2.2.lt_or_eq with ht | ht
  · have hu : 0 ≤ (t:ℝ) * N := mul_nonneg t.2.1 hNr.le
    refine ⟨⌊(t:ℝ) * N⌋₊, t * N - ⌊(t:ℝ) * N⌋₊, (Nat.floor_lt hu).mpr (by nlinarith),
      sub_nonneg.mpr (Nat.floor_le hu), ?_, ?_⟩
    · linarith [Nat.lt_floor_add_one ((t:ℝ) * N)]
    · rw [eq_div_iff hNr.ne']; ring
  · refine ⟨N - 1, 1, by omega, zero_le_one, le_rfl, ?_⟩
    have hc : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel hN
    rw [hc, ht, div_self hNr.ne']

/-- The points of an edge of an available walk lie in the chart. -/
theorem edge_mem {k : ℕ} {x : FiniteSample k} {q : WalkChart} {w : WalkCode}
    (hw : walkAvailable x w q) {i : ℕ} (hi : i < w.steps.length) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ST4.uniformization (ST1.representative x.1.1).1 x.1.2 (liftEdge x.1.1 (w.at i) s) ∈
      range (chartEmbedding q) := by
  have hN : (0:ℝ) < w.steps.length := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have hiN : (i:ℝ) + 1 ≤ w.steps.length := by exact_mod_cast hi
  obtain ⟨hv, γ, hγ⟩ := hw
  refine ⟨γ ⟨(i + s) / w.steps.length, by positivity,
    (div_le_one hN).mpr (by linarith)⟩, ?_⟩
  rw [← liftWalk_edge hv hi h0 h1, ← walkPoint_eq]
  exact hγ _

theorem join_available {k : ℕ} {x : FiniteSample k} {q : WalkChart} {u v : WalkCode}
    (hu : walkAvailable x u q) (hv : walkAvailable x v q)
    (h0 : 0 < u.steps.length) (h1 : 0 < v.steps.length)
    (hj : cls x (u.at u.steps.length) = cls x (v.at 0)) :
    walkAvailable x (join u v) q := by
  have hw := join_valid hu.1 hv.1 h0 h1 hj
  refine ⟨hw, (draws_iff x _ q).mpr ⟨(walkPoint_continuous_iff x _).mpr
    ((liftWalk_continuous x _ hw).comp continuous_subtype_val), ?_⟩⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨i, s, hi, hs0, hs1, ht⟩ := time_split (N := (join u v).steps.length)
    (by rw [join_length]; omega) t
  change walkPoint x (join u v) t ∈ _
  rw [walkPoint_eq, ht, liftWalk_edge hw hi hs0 hs1]
  rw [join_length] at hi
  by_cases h : i < u.steps.length
  · rw [join_left u v h]
    exact edge_mem hu h hs0 hs1
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    rw [join_right u v h1 (by omega)]
    exact edge_mem hv (by omega) hs0 hs1

/-- A one-edge cut of the joined walk is literally the cut of the first walk. -/
theorem join_part_left (u v : WalkCode) {a : ℕ} (ha : a < u.steps.length) :
    (join u v).part a (a+1) = u.part a (a+1) := by
  unfold WalkCode.part
  rw [join_left u v ha]
  congr 1
  simp only [join, add_tsub_cancel_left]
  rw [List.drop_append_of_le_length ha.le, List.take_append_of_le_length (by simp; omega)]

theorem join_part_right (u v : WalkCode) {b : ℕ} (hb : b < v.steps.length) :
    (join u v).part (u.steps.length + b) (u.steps.length + b + 1) = v.part b (b+1) := by
  unfold WalkCode.part
  rw [join_right u v (by omega) hb.le]
  congr 1
  have hd : List.drop (u.steps.length + b) u.steps = [] :=
    List.drop_eq_nil_iff.mpr (by omega)
  simp [join, List.drop_append, hd]

theorem Gap3_of : P502.Gap3 := by
  intro k x q u v hu hv h
  have hj := join_cls hu hv h
  rcases Nat.eq_zero_or_pos u.steps.length with h0 | h0
  · refine ⟨v, hv, by omega, ?_, ?_, by omega, ?_⟩
    · intro a ha
      obtain rfl : a = 0 := by omega
      rw [vertex_eq_iff hv hu (Nat.zero_le _) (Nat.zero_le _)]
      rw [h0] at hj
      exact liftVertex_congr x hj.symm
    · intro b _
      rw [h0, zero_add]
    · intro b _
      rw [h0, zero_add]
  rcases Nat.eq_zero_or_pos v.steps.length with h1 | h1
  · refine ⟨u, hu, by omega, fun _ _ => rfl, ?_, fun _ _ => rfl, by omega⟩
    intro b hb
    obtain rfl : b = 0 := by omega
    rw [add_zero, vertex_eq_iff hu hv le_rfl (Nat.zero_le _)]
    exact liftVertex_congr x hj
  have hw := join_available hu hv h0 h1 hj
  refine ⟨join u v, hw, join_length u v, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [vertex_eq_iff hw hu (by rw [join_length]; omega) ha]
    rcases ha.lt_or_eq with h' | rfl
    · rw [join_left u v h']
    · have := join_right u v h1 (Nat.zero_le _)
      rw [add_zero] at this
      rw [this]
      exact liftVertex_congr x hj.symm
  · intro b hb
    rw [vertex_eq_iff hw hv (by rw [join_length]; omega) hb, join_right u v h1 hb]
  · intro a ha
    rw [join_part_left u v ha]
  · intro b hb
    rw [join_part_right u v hb]

#print axioms Gap3_of
#print axioms P502.Gap3
end CriticalFK.P898
