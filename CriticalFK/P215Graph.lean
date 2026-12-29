import CriticalFK.S10StatementsGraph
import Mathlib.Data.ENat.Lattice

/-! Deterministic graph-distance facts, including the empty-walk and
unreachable cases. No geometric or probabilistic assertion is assumed. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P215
open S10

theorem adjacent_symm {G : WallGraph} {L M : ST3.Loop}
    (h : G.adjacent L M) : G.adjacent M L :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by simpa only [inter_comm] using h.2.2.2⟩

theorem walk_start_vertex {G : WallGraph} {L M : ST3.Loop} {n : ℕ}
    (h : WallWalk G L M n) : G.vertex L := by
  cases h with
  | nil _ hL => exact hL
  | cons h _ => exact h.1

theorem walk_end_vertex {G : WallGraph} {L M : ST3.Loop} {n : ℕ}
    (h : WallWalk G L M n) : G.vertex M := by
  induction h with
  | nil _ hL => exact hL
  | cons _ _ ih => exact ih

theorem walk_zero_iff (G : WallGraph) (L M : ST3.Loop) :
    WallWalk G L M 0 ↔ L = M ∧ G.vertex L := by
  constructor
  · intro h
    cases h with
    | nil _ hL => exact ⟨rfl, hL⟩
  · rintro ⟨rfl, hL⟩
    exact .nil _ hL

theorem walk_append {G : WallGraph} {L M N : ST3.Loop} {m n : ℕ}
    (h : WallWalk G L M m) (k : WallWalk G M N n) : WallWalk G L N (m + n) := by
  induction h with
  | nil => simpa using k
  | cons h _ ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      WallWalk.cons h (ih k)

theorem walk_reverse {G : WallGraph} {L M : ST3.Loop} {n : ℕ}
    (h : WallWalk G L M n) : WallWalk G M L n := by
  induction h with
  | nil L hL => exact .nil L hL
  | cons h _ ih =>
      exact walk_append ih (.cons (adjacent_symm h) (.nil _ h.1))

theorem graphDistance_le_of_walk {G : WallGraph} {L : ST3.Loop} {n : ℕ}
    (h : WallWalk G G.base.loop L n) : graphDistance G L ≤ n :=
  sInf_le ⟨n, rfl, h⟩

theorem graphDistance_eq_top_iff (G : WallGraph) (L : ST3.Loop) :
    graphDistance G L = ⊤ ↔ ¬ ∃ n, WallWalk G G.base.loop L n := by
  constructor
  · intro h ⟨n, hn⟩
    have := graphDistance_le_of_walk hn
    rw [h] at this
    exact (not_le_of_gt (ENat.natCast_lt_top n)) this
  · intro h
    have he : {d : ℕ∞ | ∃ n : ℕ, d = n ∧ WallWalk G G.base.loop L n} = ∅ := by
      ext d
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨n, _, hn⟩
      exact h ⟨n, hn⟩
    simp [graphDistance, he]

theorem graphDistance_lt_top_iff (G : WallGraph) (L : ST3.Loop) :
    graphDistance G L < ⊤ ↔ ∃ n, WallWalk G G.base.loop L n := by
  simp only [lt_top_iff_ne_top, Ne, graphDistance_eq_top_iff, not_not]

theorem graphDistance_le_iff (G : WallGraph) (L : ST3.Loop) (j : ℕ) :
    graphDistance G L ≤ j ↔ ∃ n ≤ j, WallWalk G G.base.loop L n := by
  constructor
  · intro hj
    obtain ⟨n, hn⟩ := (graphDistance_lt_top_iff G L).mp
      (hj.trans_lt (ENat.natCast_lt_top j))
    have hs : ({d : ℕ∞ | ∃ n : ℕ, d = n ∧ WallWalk G G.base.loop L n}).Nonempty :=
      ⟨n, n, rfl, hn⟩
    obtain ⟨m, hm, hwalk⟩ := csInf_mem hs
    refine ⟨m, ?_, hwalk⟩
    exact_mod_cast (show (m : ℕ∞) ≤ j by rw [← hm]; exact hj)
  · rintro ⟨n, hn, hw⟩
    exact (graphDistance_le_of_walk hw).trans (by exact_mod_cast hn)

theorem graphDistance_zero_iff (G : WallGraph) (L : ST3.Loop) :
    graphDistance G L = 0 ↔ L = G.base.loop := by
  rw [← nonpos_iff_eq_zero]
  change graphDistance G L ≤ (0 : ℕ) ↔ _
  rw [graphDistance_le_iff]
  simp only [Nat.le_zero, exists_eq_left, walk_zero_iff]
  constructor
  · exact fun h => h.1.symm
  · rintro rfl
    exact ⟨rfl, Or.inl rfl⟩

theorem graphDistance_base (G : WallGraph) : graphDistance G G.base.loop = 0 :=
  (graphDistance_zero_iff G _).mpr rfl

theorem mem_graphBall_iff (G : WallGraph) (j : ℕ) (x : Sph) :
    x ∈ graphBall G j ↔ ∃ L, G.vertex L ∧ graphDistance G L ≤ j ∧ x ∈ L.trace := by
  simp only [graphBall, mem_iUnion]
  constructor
  · rintro ⟨L, ⟨hv, hd⟩, hx⟩
    exact ⟨L, hv, hd, hx⟩
  · rintro ⟨L, hv, hd, hx⟩
    exact ⟨L, ⟨hv, hd⟩, hx⟩

theorem graphBall_zero (G : WallGraph) : graphBall G 0 = G.base.loop.trace := by
  ext x
  rw [mem_graphBall_iff]
  simp only [Nat.cast_zero, nonpos_iff_eq_zero, graphDistance_zero_iff]
  constructor
  · rintro ⟨L, _, rfl, hx⟩
    exact hx
  · intro hx
    exact ⟨G.base.loop, Or.inl rfl, rfl, hx⟩

theorem graphBall_mono (G : WallGraph) : Monotone (graphBall G) := by
  intro i j hij x hx
  obtain ⟨L, hv, hd, hx⟩ := (mem_graphBall_iff G i x).mp hx
  exact (mem_graphBall_iff G j x).mpr
    ⟨L, hv, hd.trans (by exact_mod_cast hij), hx⟩

theorem base_subset_graphBall (G : WallGraph) (j : ℕ) :
    G.base.loop.trace ⊆ graphBall G j := by
  rw [← graphBall_zero G]
  exact graphBall_mono G (Nat.zero_le j)

theorem drawnHalfLayers_zero (U : Window) (c : ℝ) (h : Fld U) :
    drawnHalfLayers U c h 0 = frontier (points U) := by
  simp [drawnHalfLayers, isClosed_frontier.closure_eq]

theorem drawnHalfLayers_mono (U : Window) (c : ℝ) (h : Fld U) :
    Monotone (drawnHalfLayers U c h) := by
  intro i j hij
  apply closure_mono
  apply union_subset_union_right
  intro z hz
  simp only [mem_iUnion] at hz ⊢
  obtain ⟨a, ha, hp, hz⟩ := hz
  exact ⟨a, ha.trans_le hij, hp, hz⟩

/-- Every reached nonbase loop has a preceding neighbor. -/
theorem reached_successor {G : WallGraph} {L : ST3.Loop} {j : ℕ}
    (hd : graphDistance G L ≤ (j + 1 : ℕ)) :
    L = G.base.loop ∨ ∃ M, G.adjacent L M ∧ graphDistance G M ≤ j := by
  obtain ⟨n, hn, hw⟩ := (graphDistance_le_iff G L (j + 1)).mp hd
  cases walk_reverse hw with
  | nil => exact Or.inl rfl
  | @cons _ M _ n ha ht =>
    exact Or.inr ⟨M, ha, (graphDistance_le_of_walk (walk_reverse ht)).trans
      (by exact_mod_cast (show n ≤ j by omega))⟩

/-- An added loop meets the preceding graph ball. -/
theorem reached_loop_attachment {G : WallGraph} {L : ST3.Loop} {j : ℕ}
    (hd : graphDistance G L ≤ (j + 1 : ℕ)) :
    (L.trace ∩ graphBall G j).Nonempty := by
  rcases reached_successor hd with rfl | ⟨M, ha, hm⟩
  · obtain ⟨x, hx⟩ := Set.range_nonempty (Quot.out G.base.loop : ST3.ParametrizedLoop)
    exact ⟨x, hx, base_subset_graphBall G j hx⟩
  · obtain ⟨x, hx, hxm⟩ := ha.2.2.2
    exact ⟨x, hx, (mem_graphBall_iff G j x).mpr ⟨M, ha.2.1, hm, hxm⟩⟩

end CriticalFK.P215
