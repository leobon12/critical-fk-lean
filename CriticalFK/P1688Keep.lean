import CriticalFK.P1688Law
import CriticalFK.P1404Agree
import CriticalFK.P952Law
import CriticalFK.P964Pool

/-! P1688: what a source or target seed of the birth with the key `K` cannot change: every caller which has no ancestor with the pool `K`, with its
target and its trace; and the disk of the birth itself. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1688
open I01 P562 P873 P564

variable {x : PalmSample} {ch : Fin 6} {K : List ℕ} {i : ℕ} {r : ℝ}

abbrev other (ch : Fin 6) (K : List ℕ) (i : ℕ) (x : PalmSample) (r : ℝ) : PalmSample := redraw (ch, K, i) x r

theorem seed_keep {q : SeedKey} (h : q ≠ (ch, K, i)) : (other ch K i x r).2.1.2 q = x.2.1.2 q := Function.update_of_ne h ..

theorem fresh_keep {D : EmbeddedDisk (ST1.representative x.2.1.1.1)} (h : D.key ≠ K) (b : Bool) :
    freshCaller (other ch K i x r).2.1 D b = freshCaller x.2.1 D b := by
  have h1 : sourceSeed (other ch K i x r).2.1.2 D.key = sourceSeed x.2.1.2 D.key := seed_keep fun h' => h (by simp at h'; exact h'.2.1)
  change (⟨D, D.key, D.boundary.rotate (((cyclicSlot D.filling.1 (sourceSeed (other ch K i x r).2.1.2 D.key)).map Fin.val).getD 0), D.boundary,
    ((cyclicSlot D.filling.1 (sourceSeed (other ch K i x r).2.1.2 D.key)).map Fin.val).getD 0, true, b⟩ : FanCaller (ST1.representative x.2.1.1.1)) = _
  rw [h1]; rfl

theorem targetAt_keep {c : FanCaller (ST1.representative x.2.1.1.1)} (h : c.poolKey ≠ K) : c.targetAt (other ch K i x r).2.1 = c.targetAt x.2.1 := by
  funext j
  have h1 : targetSeed (other ch K i x r).2.1.2 c.poolKey j = targetSeed x.2.1.2 c.poolKey j := seed_keep fun h' => h (by simp at h'; exact h'.2.1)
  unfold FanCaller.targetAt
  rw [h1]

theorem target_keep {c : FanCaller (ST1.representative x.2.1.1.1)} (h : c.poolKey ≠ K) : c.target (other ch K i x r).2.1 = c.target x.2.1 := by
  unfold FanCaller.target; rw [targetAt_keep h]; rfl

theorem trace_keep (hch : ch ≠ 0) {c : FanCaller (ST1.representative x.2.1.1.1)} (h : c.poolKey ≠ K) :
    callerTrace (other ch K i x r).2.1 c = callerTrace x.2.1 c := by
  unfold callerTrace
  rw [target_keep h]
  cases c.target x.2.1 with
  | none => rfl
  | some t =>
    refine (P952.trace_agree (y := x.2.1.1) (u := (other ch K i x r).2.1.2) (u' := x.2.1.2) _ _ fun d t _ => ?_)
    exact seed_keep fun h' => hch (by simp at h'; exact h'.1.symm)

theorem detached_keep {c : FanCaller (ST1.representative x.2.1.1.1)} {e} (h : (detachedCaller x.2.1 c e).poolKey ≠ K) :
    detachedCaller (other ch K i x r).2.1 c e = detachedCaller x.2.1 c e := by
  rcases P1404.detached_cases (k := x.1) x.2.1.1 c e with ⟨D, b, h1⟩ | ⟨d, h1, -⟩
  · have h2 := h1 x.2.1.2
    rw [show detachedCaller x.2.1 c e = _ from h2] at h ⊢
    exact (h1 _).trans (fresh_keep h b)
  · exact (h1 (other ch K i x r).2.1.2).trans (h1 x.2.1.2).symm

/-- The event of a trace which the name `s` picks. -/
def pick {n : ℕ+} {M : ST1.Decorated n} (tr : List (PeelEvent M)) (p s : ℕ) : Option (PeelEvent M) :=
  (Encodable.decode (α := Bool × ℚ × ℕ) s).bind fun q => if q.2.1 ≤ 0 then none else
    (((List.range tr.length).filter fun j => match ((tr[j]?).map (·.step) : Option F14.Step) with
      | some (.bridge _ k) => !q.1 ∧ (q.2.1:ℝ) * p < k
      | some (.face _ runs) => q.1 ∧ (q.2.1:ℝ) * p < max runs.length runs.sum
      | none => false)[q.2.2]?).bind fun j => tr[j]?

theorem descend_form (y : PalmSample) (c : FanCaller (ST1.representative y.2.1.1.1)) (s : ℕ) :
    descendMosaicCaller y c [s] = (pick (callerTrace y.2.1 c) (palmBlue y) s).map (detachedCaller y.2.1 c) := by
  simp only [descendMosaicCaller, bind, pick]
  cases (Encodable.decode (α := Bool × ℚ × ℕ) s) with
  | none => rfl
  | some q =>
    obtain ⟨f, κ, ρ⟩ := q
    simp only [Option.bind_some]
    by_cases hκ : κ ≤ 0
    · rw [ite_eq_left hκ, ite_eq_left hκ]; rfl
    · rw [ite_eq_right hκ, ite_eq_right hκ, Option.map_bind]
      refine Option.bind_congr fun j _ => ?_
      change _ = Option.map (detachedCaller y.2.1 c) ((callerTrace y.2.1 c)[j]?)
      cases (callerTrace y.2.1 c)[j]? <;> rfl

/-- The step from a caller to a child: the event is the same. -/
theorem descend_keep (hch : ch ≠ 0) {c : FanCaller (ST1.representative x.2.1.1.1)} (h : c.poolKey ≠ K) (s : ℕ) :
    (descendMosaicCaller x c [s] = none ∧ descendMosaicCaller (other ch K i x r) c [s] = none) ∨
      ∃ e, descendMosaicCaller x c [s] = some (detachedCaller x.2.1 c e) ∧
        descendMosaicCaller (other ch K i x r) c [s] = some (detachedCaller (other ch K i x r).2.1 c e) := by
  have h1 := descend_form x c s
  have h2 := descend_form (other ch K i x r) c s
  rw [trace_keep (i := i) (r := r) hch h] at h2
  have h2' : descendMosaicCaller (other ch K i x r) c [s] =
    (pick (callerTrace x.2.1 c) (palmBlue x) s).map (detachedCaller (other ch K i x r).2.1 c) := h2
  cases hp : pick (callerTrace x.2.1 c) (palmBlue x) s with
  | none => rw [hp] at h1 h2'; exact .inl ⟨h1, h2'⟩
  | some e => rw [hp] at h1 h2'; exact .inr ⟨e, h1, h2'⟩

/-- **Callers without an ancestor of the pool `K` are kept.** -/
theorem caller_keep (hch : ch ≠ 0) (n : S12.Address) : (∀ j ≤ n.length, ∀ c, mosaicCaller x (n.take j) = some c → c.poolKey ≠ K) →
    mosaicCaller (other ch K i x r) n = mosaicCaller x n := by
  have root : ∀ n, n = [] ∨ n = [0] → (∀ c, mosaicCaller x n = some c → c.poolKey ≠ K) → mosaicCaller (other ch K i x r) n = mosaicCaller x n := by
    intro n hn h
    cases hp : embeddedCut (markedLoop x) with
    | none =>
      have hp' : embeddedCut (markedLoop (other ch K i x r)) = none := hp
      unfold mosaicCaller; rw [hp, hp']; rfl
    | some pair =>
      have hp' : embeddedCut (markedLoop (other ch K i x r)) = some pair := hp
      rcases hn with rfl | rfl
      · have h1 : mosaicCaller x [] = some (freshCaller x.2.1 pair.1 true) := by unfold mosaicCaller; rw [hp]; rfl
        rw [h1]; unfold mosaicCaller; rw [hp']
        exact congrArg some (fresh_keep (h _ h1) true)
      · have h1 : mosaicCaller x [0] = some (freshCaller x.2.1 pair.2 true) := by unfold mosaicCaller; rw [hp]; rfl
        rw [h1]; unfold mosaicCaller; rw [hp']
        exact congrArg some (fresh_keep (h _ h1) true)
  induction n using P964.name_induction with
  | h0 => exact fun h => root _ (.inl rfl) fun c hc => h 0 le_rfl c (by simpa using hc)
  | h1 => exact fun h => root _ (.inr rfl) fun c hc => h 1 le_rfl c (by simpa using hc)
  | h2 n s ih =>
    intro h
    obtain ⟨q1, q2⟩ := P1311.child_take n s
    have hn := ih fun j hj c hc => h j (by omega) c (by rw [← hc, ← q2, List.take_take, min_eq_left hj, q2])
    rw [mosaicCaller_child, mosaicCaller_child, hn]
    cases hc : mosaicCaller x n with
    | none => rfl
    | some c =>
      have hK := h n.length (by omega) c (by rw [q2, hc])
      simp only [Option.bind_some]
      rcases descend_keep (i := i) (r := r) hch hK s with ⟨h1, h2⟩ | ⟨e, h1, h2⟩
      · exact h2.trans h1.symm
      · refine h2.trans (Eq.trans (congrArg some (detached_keep ?_)) h1.symm)
        exact h _ le_rfl _ (by rw [List.take_length, mosaicCaller_child, hc]; exact h1)

/-- **The birth with the key `K`** keeps its disk. -/
theorem birth_keep (hch : ch ≠ 0) {b : S12.Address} {D pos} (hb : mosaicCaller x b = some (freshCaller x.2.1 D pos))
    (h : ∀ j < b.length, ∀ c, mosaicCaller x (b.take j) = some c → c.poolKey ≠ K) :
    mosaicCaller (other ch K i x r) b = some (freshCaller (other ch K i x r).2.1 D pos) := by
  rcases P1311.address_cases b with rfl | rfl | ⟨n, s, rfl⟩
  · obtain ⟨pair, hp, h1⟩ := Option.bind_eq_some_iff.mp hb
    have hp' : embeddedCut (markedLoop (other ch K i x r)) = some pair := hp
    have h2 : freshCaller x.2.1 pair.1 true = freshCaller x.2.1 D pos := Option.some.inj h1
    obtain rfl : pair.1 = D := congrArg FanCaller.disk h2
    obtain rfl : true = pos := congrArg FanCaller.positive h2
    unfold mosaicCaller; rw [hp']; rfl
  · obtain ⟨pair, hp, h1⟩ := Option.bind_eq_some_iff.mp hb
    have hp' : embeddedCut (markedLoop (other ch K i x r)) = some pair := hp
    have h2 : freshCaller x.2.1 pair.2 true = freshCaller x.2.1 D pos := Option.some.inj h1
    obtain rfl : pair.2 = D := congrArg FanCaller.disk h2
    obtain rfl : true = pos := congrArg FanCaller.positive h2
    unfold mosaicCaller; rw [hp']; rfl
  · obtain ⟨q1, q2⟩ := P1311.child_take n s
    have hn := caller_keep (i := i) (r := r) hch n fun j hj c hc => h j (by omega) c (by rw [← hc, ← q2, List.take_take, min_eq_left hj, q2])
    rw [mosaicCaller_child] at hb ⊢
    rw [hn]
    cases hc : mosaicCaller x n with
    | none => rw [hc] at hb; cases hb
    | some c =>
      have hK := h n.length (by omega) c (by rw [q2, hc])
      rw [hc] at hb
      simp only [Option.bind_some] at hb ⊢
      rcases descend_keep (i := i) (r := r) hch hK s with ⟨h1, -⟩ | ⟨e, h1, h2⟩
      · cases h1.symm.trans hb
      · refine h2.trans (congrArg some ?_)
        have h3 : detachedCaller x.2.1 c e = freshCaller x.2.1 D pos := Option.some.inj (h1.symm.trans hb)
        rcases P1404.detached_cases (k := x.1) x.2.1.1 c e with ⟨D', b, h4⟩ | ⟨d, h4, h5, -⟩
        · have h6 : freshCaller x.2.1 D' b = freshCaller x.2.1 D pos := (h4 x.2.1.2).symm.trans h3
          obtain rfl : D' = D := congrArg FanCaller.disk h6
          obtain rfl : b = pos := congrArg FanCaller.positive h6
          exact h4 _
        · have h6 : d = freshCaller x.2.1 D pos := (h4 x.2.1.2).symm.trans h3
          have h7 : D.key ≠ K := fun h8 => hK (by rw [← h5, h6]; exact h8)
          exact (h4 (other ch K i x r).2.1.2).trans (h6.trans (fresh_keep (ch := ch) (i := i) (r := r) h7 pos).symm)

/-- What a piece reads at a kept caller. -/
theorem data_keep (hch : ch ≠ 0) (n : S12.Address) (h : ∀ j ≤ n.length, ∀ c, mosaicCaller x (n.take j) = some c → c.poolKey ≠ K) :
    callerData x.2.1.1.1 x.2.2 n (x.2.1.1.2, x.2.1.2) = callerData x.2.1.1.1 x.2.2 n (x.2.1.1.2, (other ch K i x r).2.1.2) := by
  have h1 := caller_keep (i := i) (r := r) hch n h
  have h2 : ∀ c, mosaicCaller x n = some c → c.poolKey ≠ K := fun c hc => h _ le_rfl c (by rw [List.take_length, hc])
  refine Prod.ext h1.symm (Prod.ext ?_ ?_)
  · change (mosaicCaller x n).bind (fun c => c.target x.2.1) = (mosaicCaller (other ch K i x r) n).bind fun c => c.target (other ch K i x r).2.1
    rw [h1]
    cases hc : mosaicCaller x n with
    | none => rfl
    | some c => exact (target_keep (h2 c hc)).symm
  · change ((mosaicCaller x n).map (callerTrace x.2.1)).getD [] = ((mosaicCaller (other ch K i x r) n).map (callerTrace (other ch K i x r).2.1)).getD []
    rw [h1]
    cases hc : mosaicCaller x n with
    | none => rfl
    | some c => exact (trace_keep hch (h2 c hc)).symm

end CriticalFK.P1688
