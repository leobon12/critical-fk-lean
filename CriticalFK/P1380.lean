import CriticalFK.P1178Plan
import CriticalFK.P910Trace

/-! P1380: a fixed child of the limit fan is eventually a disk detached by a step, not the terminal
survivor: the perimeter of the survivor is small against the parent, that of the child is not. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1380
open S48 S08 I01

/-- Every address except `[0]` which ends with `i` is a child in the sense of `P873.child`. -/
theorem append_child (a : S12.Address) (i : ℕ) (h : a ++ [i] ≠ [0]) : ∃ i', a ++ [i] = P873.child a i' := by
  unfold P873.child
  split_ifs with ha
  · subst ha
    cases i with
    | zero => exact absurd rfl h
    | succ i => exact ⟨i, rfl⟩
  · exact ⟨i, rfl⟩

/-- The late clause of `PathNearLate`, read at the end of the word. -/
theorem terminal_small {k : ℕ} {x : FiniteSample k} {c d : FanCaller (ST1.representative x.1.1)}
    {ε : ℝ} {v : S07.CornerPath} (h : S48.PathNearLate ε c.disk.filling.1 (callerSplit x c) (callerSteps x c) v)
    (hε : ε ≤ v.1.toReal) (hd : terminalCaller x c = some d) :
    (d.disk.filling.1 : ℝ) < ε * c.disk.filling.1 := by
  obtain ⟨⟨t, -, -, -, l, -, hlate⟩, hlen⟩ := h
  have hne : callerTrace x c ≠ [] := by
    intro h0
    rw [P910.steps_length, h0] at hlen
    have := (abs_lt.mp hlen).1
    simp only [List.length_nil, Nat.cast_zero, zero_div] at this
    linarith
  let i := max (callerSteps x c).length ⌈(l t : ℝ) * F05.peelingTime c.disk.filling.1⌉₊
  have htake : (callerSteps x c).take i = callerSteps x c := List.take_of_length_le (le_max_left _ _)
  have hrun := P661.callerSides_run x c i
  have hsmall := hlate i _ ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)) hrun
  have hp := P910.terminal_perimeter hd hne
  rw [htake] at hrun
  rw [hrun] at hp
  rw [← hp]
  exact hsmall

/-- A child larger than the survivor is detached by a step. -/
theorem from_trace {x : PalmSample} {a : S12.Address} {i : ℕ} {c d} (hc : finiteCaller x a = some c)
    (hd : finiteCaller x (P873.child a i) = some d) (hn : terminalCaller x.2.1 c ≠ some d) :
    ∃ (s : ℕ), ∃ e c', (requestTrace x a)[s]? = some e ∧ finiteCaller x a = some c' ∧
      finiteCaller x (P873.child a i) = some (detachedCaller x.2.1 c' e) := by
  have htr : requestTrace x a = callerTrace x.2.1 c := by simp [requestTrace, hc]
  have hm := hd
  rw [P873.finiteCaller_child, hc, Option.bind_some] at hm
  have hm := List.mem_of_getElem? hm
  rw [callerChildren, List.mem_mergeSort] at hm
  rcases List.mem_append.mp hm with h | h
  · obtain ⟨e, he, hde⟩ := List.mem_map.mp h
    obtain ⟨s, hs⟩ := List.getElem?_of_mem he
    exact ⟨s, e, c, htr ▸ hs, hc, by rw [hd, hde]⟩
  · exact absurd (Option.mem_toList.mp h) hn

theorem Gap2_of : CriticalFK.P1178.Gap2 := by
  intro Ω Z _ _ _ _ T Φ _ _ P x q e H L hseen hq a i hai
  obtain ⟨hP, -, hr, -, hp, -, -⟩ := hseen
  change ∀ᶠ j in atTop, ∃ (s : ℕ), ∃ e c, (requestTrace (x j) a)[s]? = some e ∧
    finiteCaller (x j) a = some c ∧ finiteCaller (x j) (a ++ [i]) = some (detachedCaller (x j).2.1 c e)
  obtain ⟨i', hi'⟩ := append_child a i hai
  rw [hi']
  -- the parent
  obtain ⟨side, a', ha⟩ : ∃ side a', sideAddress side a' = a := ⟨_, _, P661.sideAddress_sideOf a⟩
  obtain ⟨side', b, hb⟩ : ∃ side b, sideAddress side b = P873.child a i' := ⟨_, _, P661.sideAddress_sideOf _⟩
  have hA := P660.perAt_tendsto hp side a'
  have hB := P660.perAt_tendsto hp side' b
  rw [ha] at hA
  rw [hb] at hB
  have hR : 0 < q.1 * Φ.size (q.2 side) a' := mul_pos hr (P660.size_pos (hq side).2.1 a' [])
  have hS : 0 < q.1 * Φ.size (q.2 side') b := mul_pos hr (P660.size_pos (hq side').2.1 b [])
  set R := q.1 * Φ.size (q.2 side) a'
  set S := q.1 * Φ.size (q.2 side') b
  have hreg := (hq side).1.regular a'
  have hlife : 0 < (Φ.path (q.2 side) a').1.toReal := ENNReal.toReal_pos hreg.1.ne' hreg.2.1.ne
  set ε := min (Φ.path (q.2 side) a').1.toReal (S / 2 / (R + 1))
  have hε : 0 < ε := lt_min hlife (by positivity)
  have hε2 : ε * (R + 1) ≤ S / 2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [(hp ε hε).2 side a', (hp 1 one_pos).2 side' b, hA.eventually_lt_const (lt_add_one R),
    hB.eventually_const_lt (half_lt_self hS)] with j ⟨c, hc, hnear⟩ ⟨d, hd, _⟩ h1 h2
  rw [ha] at hc
  rw [hb] at hd
  refine from_trace hc hd fun ht => ?_
  have h3 := terminal_small (hnear.2.2.2.2.2.2.2.2.2 trivial) (min_le_left _ _) ht
  rw [P660.perAt_eq hc, div_lt_iff₀ (hP j)] at h1
  rw [P660.perAt_eq hd, lt_div_iff₀ (hP j)] at h2
  have h4 := mul_lt_mul_of_pos_left h1 hε
  have h5 := mul_le_mul_of_nonneg_right hε2 (hP j).le
  linarith

end CriticalFK.P1380
#print axioms CriticalFK.P1380.Gap2_of
