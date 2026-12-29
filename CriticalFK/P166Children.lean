import CriticalFK.P166Keys
import CriticalFK.P165Tree

/-! Data of the children at a fork: exact discrete relations, validity, convergence. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S08 F14 P165

variable {k : ℕ}

/-! ### Discrete relations -/

/-- Starts of the group at one fork are redirections of each other. -/
lemma fork_shift {b : SideLengths} {w : PeelingSequence} {a : Side} {h h' i j : ℕ}
    {d c c' : SideLengths} (F : ForkAt b w a h i d j c) (F' : ForkAt b w a h' i d j c') :
    (h < h' → h' - h - 1 < c.get a ∧ redirectStart c a (h' - h - 1) = c') ∧
    (h' < h → h - h' - 1 < c.get a.other ∧ redirectStart c a.other (h - h' - 1) = c') ∧
    (h' = h → c = c') := by
  obtain ⟨-, -, -, s1, s2, s3, s4, s5⟩ := F
  obtain ⟨-, -, -, -, t2, t3, t4, t5⟩ := F'
  have ho : a.other.other = a := by cases a <;> rfl
  refine ⟨fun hh => ⟨by omega, ext_get a ?_ ?_⟩, fun hh => ⟨by omega, ext_get a ?_ ?_⟩,
    fun hh => ext_get a ?_ ?_⟩
  · rw [redirect_get]; omega
  · rw [redirect_get_other]; omega
  · have := redirect_get_other c a.other (h - h' - 1)
    rw [ho] at this; rw [this]; omega
  · rw [redirect_get]; omega
  · omega
  · omega

lemma childStart_eq {b : SideLengths} {w : PeelingSequence} {a : Side} {h i : ℕ} {c : SideLengths}
    {s : Step} (H : forkData b w a h = some (i, c, s)) : childDiscreteStart b w (some ⟨a, h⟩) = c := by
  simp [childDiscreteStart, H]

/-- In the child, the redirected start of a request of the group is its own fork start. -/
lemma requestStart_child {b : SideLengths} {w : PeelingSequence} {r : Fin k → DiscreteRequest}
    {l i : Fin k} (hl : (discreteForkKey b w (r l)).isSome)
    (h : discreteForkKey b w (r i) = discreteForkKey b w (r l)) :
    requestStart (childDiscreteStart b w (r l)) (childDiscreteRequests b w r l i) =
      childDiscreteStart b w (r i) := by
  obtain ⟨⟨a, m⟩, hm⟩ := Option.isSome_iff_exists.1 hl
  rcases hrl : r l with _ | ⟨a1, h1⟩
  · rw [hrl] at hm; simp [discreteForkKey] at hm
  rcases hri : r i with _ | ⟨a2, h2⟩
  · rw [hri, hm] at h; simp [discreteForkKey] at h
  rw [hm, hri] at h
  rw [hrl] at hm
  obtain ⟨e1, c1, s1, f1⟩ := key_discrete' hm
  obtain ⟨e2, c2, s2, f2⟩ := key_discrete' h
  simp only at e1 e2 f1 f2
  subst e1; subst e2
  obtain ⟨d, j, F, -⟩ := fork_spec f1
  obtain ⟨d', j', F', -⟩ := fork_spec f2
  obtain ⟨rfl, -, rfl⟩ := F.same F'
  obtain ⟨g1, g2, g3⟩ := fork_shift F F'
  have hk : discreteForkKey b w (r i) = discreteForkKey b w (r l) := by rw [hri, hrl, h, hm]
  unfold childDiscreteRequests
  rw [ite_eq_left hk, childStart_eq f1, childStart_eq f2, hrl, hri]
  simp only
  split_ifs with h3 h4
  · exact g3 h3.symm
  · exact (g1 h4).2
  · exact (g2 (by omega)).2

/-! ### Validity of the real data -/

lemma childReal_none {v : S07.CornerPath} {q : Fin k → RealRequest} {l i : Fin k}
    (h : q i = none) : childRealRequests v q l i = none := by
  unfold childRealRequests
  split_ifs
  · rw [h]; cases q l <;> rfl
  · rfl

lemma childReal_self (v : S07.CornerPath) (q : Fin k → RealRequest) (l : Fin k) :
    childRealRequests v q l l = none := by
  unfold childRealRequests
  rcases q l with _ | ⟨a, u⟩ <;> simp

/-- Every child has fewer requests. -/
lemma child_card {v : S07.CornerPath} {q : Fin k → RealRequest} {l : Fin k} (hl : q l ≠ none) :
    (Finset.univ.filter fun i => childRealRequests v q l i ≠ none).card <
      (Finset.univ.filter fun i => q i ≠ none).card := by
  refine Finset.card_lt_card ⟨fun i hi => ?_, fun h => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun h => hi (childReal_none h)
  · have := h (Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this (childReal_self v q l)

/-- The two sides of the child at a strict fork. -/
lemma split_pos {v : S07.CornerPath} {a : Side} {u : ℝ} (h : StrictSwallow v (continuumSide a) u) :
    forkSplit v a u ∈ F04.positiveQuadrant := by
  obtain ⟨-, -, h1, h2, -⟩ := h
  cases a
  · exact ⟨sub_pos.2 h1, sub_pos.2 h2⟩
  · exact ⟨sub_pos.2 h2, sub_pos.2 h1⟩

lemma child_valid {v : S07.CornerPath} {q : Fin k → RealRequest}
    (hv : ∀ i a u, q i = some (a, u) → StrictSwallow v (continuumSide a) u) {l : Fin k}
    (hl : q l ≠ none) : childRealStart v (q l) ∈ F04.positiveQuadrant ∧
      ValidRequests (childRealStart v (q l)) (childRealRequests v q l) := by
  obtain ⟨⟨a, u⟩, hql⟩ := Option.ne_none_iff_exists'.1 hl
  have hS := hv l a u hql
  refine ⟨by rw [hql]; exact split_pos hS, fun i a' x hi => ?_⟩
  unfold childRealRequests at hi
  split_ifs at hi with hk
  rcases hqi : q i with _ | ⟨e, y⟩
  · rw [hql, hqi] at hi; simp at hi
  have hS' := hv i e y hqi
  rw [hql, hqi, key_real hS, key_real hS'] at hk
  simp only [Option.some.injEq, Prod.mk.injEq] at hk
  obtain ⟨rfl, hτ⟩ := hk
  rw [hql, hqi] at hi
  simp only at hi
  have h1 := hS'.2.2.1
  have h2 := hS'.2.2.2.1
  rw [hτ] at h1 h2
  split_ifs at hi with e1 e2
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hi)
    rw [hql]
    refine ⟨sub_pos.2 e2, ?_⟩
    change _ < S07.coordinate _ (forkSplit v e u)
    cases e <;> simp only [forkSplit, S07.coordinate, continuumSide] at * <;> linarith
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hi)
    rw [hql]
    have e3 : y < u := lt_of_le_of_ne (not_lt.1 e2) (Ne.symm e1)
    refine ⟨sub_pos.2 e3, ?_⟩
    change _ < S07.coordinate _ (forkSplit v e u)
    cases e <;> simp only [forkSplit, S07.coordinate, continuumSide, Side.other] at * <;> linarith

/-! ### Convergence -/

variable {P : ℕ → ℝ} {b : ℕ → SideLengths} {w : ℕ → PeelingSequence} {v : S07.CornerPath}
  {z : ℝ × ℝ} {r : ℕ → Fin k → DiscreteRequest} {q : Fin k → RealRequest}

/-- **The data of a child converge.** -/
theorem child_conv (hc : TreeConv P b z r q) (hm : MarkedPreterminal P b w v)
    (hv : GoodParent q v) {l : Fin k} (hl : (realForkKey v (q l)).isSome) :
    TreeConv P (fun n => childDiscreteStart (b n) (w n) (r n l)) (childRealStart v (q l))
      (fun n => childDiscreteRequests (b n) (w n) (r n) l) (childRealRequests v q l) := by
  obtain ⟨a, u, hql⟩ : ∃ a u, q l = some (a, u) := by
    cases hq : q l with
    | none => rw [hq] at hl; simp [realForkKey] at hl
    | some x => exact ⟨x.1, x.2, rfl⟩
  obtain ⟨h, τ, hr, S⟩ := exists_swallows hc hm hv hql
  obtain ⟨m, d, j, c, hF, -, hc1, hc2, -, -⟩ := S.exists_fork
  have hval := child_valid hv.strict (l := l) (by rw [hql]; simp)
  have hstart : ∀ᶠ n in atTop, childDiscreteStart (b n) (w n) (r n l) = c n := by
    filter_upwards [hF, hr] with n F g
    rw [g]; exact childStart_eq F.2
  refine ⟨⟨S.one, S.top, hval.1.1, hval.1.2, ?_, ?_⟩, hval.2, fun i => ?_⟩
  · rw [hql]
    exact hc1.congr' (hstart.mono fun n hn => by simp only [hn])
  · rw [hql]
    exact hc2.congr' (hstart.mono fun n hn => by simp only [hn])
  have hkeys := keys hc hm hv hl
  by_cases hk : realForkKey v (q i) = realForkKey v (q l)
  swap
  · have : childRealRequests v q l i = none := by unfold childRealRequests; rw [ite_eq_right hk]
    rw [this]
    intro ε _
    filter_upwards [hkeys] with n hn o ho
    unfold childDiscreteRequests at ho
    rw [ite_eq_right (fun e => hk ((hn.2 i).1 e))] at ho
    simp at ho
  -- a request of the group
  obtain ⟨a', u', hqi⟩ : ∃ a u, q i = some (a, u) := by
    cases hq : q i with
    | none => rw [← hk, hq] at hl; simp [realForkKey] at hl
    | some x => exact ⟨x.1, x.2, rfl⟩
  obtain ⟨h', τ', hr', S'⟩ := exists_swallows hc hm hv hqi
  have haτ := hk
  rw [hql, hqi, key_real S.strict, key_real S'.strict] at haτ
  simp only [Option.some.injEq, Prod.mk.injEq] at haτ
  obtain ⟨rfl, -⟩ := haτ
  -- exact form of the discrete request
  have hform : ∀ᶠ n in atTop,
      childDiscreteRequests (b n) (w n) (r n) l i =
        (if h n = h' n then none else if h n < h' n then some ⟨a', h' n - h n - 1⟩
          else some ⟨a'.other, h n - h' n - 1⟩) ∧
      (h n < h' n → h' n - h n - 1 < (childDiscreteStart (b n) (w n) (r n l)).get a') ∧
      (h' n < h n → h n - h' n - 1 < (childDiscreteStart (b n) (w n) (r n l)).get a'.other) := by
    filter_upwards [hkeys, hr, hr', hF, hstart] with n g1 g2 g3 F g4
    have g5 := (g1.2 i).2 hk
    refine ⟨?_, ?_⟩
    · unfold childDiscreteRequests
      rw [ite_eq_left g5, g2, g3]
    · rw [g2, g3, key_discrete F.2] at g5
      obtain ⟨-, c', s, hf⟩ := key_discrete' g5
      obtain ⟨d', j', F', -⟩ := fork_spec hf
      obtain ⟨rfl, -, rfl⟩ := F.1.same F'
      obtain ⟨x1, x2, -⟩ := fork_shift F.1 F'
      rw [g4]
      exact ⟨fun hh => (x1 hh).1, fun hh => (x2 hh).1⟩
  have hreal : childRealRequests v q l i = if u = u' then none else
      if u < u' then some (a', u' - u) else some (a'.other, u - u') := by
    unfold childRealRequests
    rw [ite_eq_left hk, hql, hqi]
  rw [hreal]
  have hP : ∀ n, 0 < P n := fun n => by linarith [S.one n]
  have h1P := P164.tendsto_const_div S.top 1
  rcases lt_trichotomy u u' with hu | hu | hu
  · rw [ite_eq_right hu.ne, ite_eq_left hu]
    have hlt : ∀ᶠ n in atTop, h n < h' n := by
      filter_upwards [S.lim.eventually_lt S'.lim hu] with n hn
      exact_mod_cast (div_lt_div_iff_of_pos_right (hP n)).1 hn
    refine ⟨fun n => h' n - h n - 1, ?_, ?_⟩
    · filter_upwards [hform, hlt] with n g1 g2
      exact ⟨by rw [g1.1, ite_eq_right g2.ne, ite_eq_left g2], g1.2.1 g2⟩
    · have := (S'.lim.sub S.lim).sub h1P
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [hlt] with n hn
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  · subst hu
    rw [ite_eq_left rfl]
    intro ε hε
    have hlim := (S'.lim.sub S.lim).abs
    rw [sub_self, abs_zero] at hlim
    filter_upwards [hform, hlim.eventually_lt_const hε] with n g1 g2 o ho
    rw [g1.1] at ho
    rw [← sub_div, abs_div, abs_of_pos (hP n)] at g2
    split_ifs at ho with e1 e2
    · obtain rfl := Option.some.inj ho
      refine ⟨g1.2.1 e2, lt_of_le_of_lt ?_ g2⟩
      have := hP n
      gcongr
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast
      exact le_trans (by linarith) (le_abs_self _)
    · obtain rfl := Option.some.inj ho
      have e3 : h' n < h n := by omega
      refine ⟨g1.2.2 e3, lt_of_le_of_lt ?_ g2⟩
      have := hP n
      gcongr
      rw [Nat.sub_sub, Nat.cast_sub (by omega), abs_sub_comm]; push_cast
      exact le_trans (by linarith) (le_abs_self _)
  · rw [ite_eq_right hu.ne', ite_eq_right hu.not_gt]
    have hlt : ∀ᶠ n in atTop, h' n < h n := by
      filter_upwards [S'.lim.eventually_lt S.lim hu] with n hn
      exact_mod_cast (div_lt_div_iff_of_pos_right (hP n)).1 hn
    refine ⟨fun n => h n - h' n - 1, ?_, ?_⟩
    · filter_upwards [hform, hlt] with n g1 g2
      exact ⟨by rw [g1.1, ite_eq_right g2.ne', ite_eq_right g2.not_gt], g1.2.2 g2⟩
    · have := (S.lim.sub S'.lim).sub h1P
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [hlt] with n hn
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring

end CriticalFK.P166
