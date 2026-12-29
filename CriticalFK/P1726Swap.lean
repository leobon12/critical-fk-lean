import CriticalFK.P1726Run
import CriticalFK.P956Geometry

/-! P1726: on one map the list of the root may be replaced by the list of its eligible entries, and all numbers under the name
of the root disk may be changed; the paths stay the same. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1726
open I01 S03 S08 S48 P656 P657 P659 P843

variable {k : ℕ} {s : ST1.Sample (ST4.size k)}

/-- The entries of `τ` which lie in `E`. -/
def sieve (E : ℕ → Prop) (τ : ℕ → Option ℕ) (m : ℕ) : Option ℕ := τ (Nat.nth (fun j => ∃ t, τ j = some t ∧ E t) m)

/-- First hits of a smaller set are the same. -/
theorem sieve_first (E : ℕ → Prop) (τ : ℕ → Option ℕ) {Q : ℕ → Prop} (hQ : ∀ t, Q t → E t) :
    (if h : ∃ j, ∃ t, sieve E τ j = some t ∧ Q t then sieve E τ (Nat.find h) else none) =
      if h : ∃ j, ∃ t, τ j = some t ∧ Q t then τ (Nat.find h) else none := by
  let p := fun j => ∃ t, τ j = some t ∧ E t
  by_cases h : ∃ j, ∃ t, τ j = some t ∧ Q t
  · have hp : p (Nat.find h) := by obtain ⟨t, h1, h2⟩ := Nat.find_spec h; exact ⟨t, h1, hQ t h2⟩
    have hn : Nat.nth p (Nat.count p (Nat.find h)) = Nat.find h := Nat.nth_count hp
    have h' : ∃ j, ∃ t, sieve E τ j = some t ∧ Q t := ⟨Nat.count p (Nat.find h), by
      change ∃ t, τ (Nat.nth p _) = some t ∧ Q t
      rw [hn]; exact Nat.find_spec h⟩
    rw [dite_eq_left h, dite_eq_left h']
    have hf : Nat.find h' = Nat.count p (Nat.find h) := by
      refine (Nat.find_eq_iff h').2 ⟨?_, fun m hm hh => ?_⟩
      · change ∃ t, τ (Nat.nth p _) = some t ∧ Q t
        rw [hn]; exact Nat.find_spec h
      · have h1 : Nat.nth p m < Nat.find h := Nat.nth_lt_of_lt_count hm
        exact Nat.find_min h h1 hh
    rw [hf]
    exact congrArg τ hn
  · have h' : ¬ ∃ j, ∃ t, sieve E τ j = some t ∧ Q t := fun ⟨j, hj⟩ => h ⟨_, hj⟩
    rw [dite_eq_right h, dite_eq_right h']

/-- The two callers read the same disk; the lists are the same, or the second one is the sieved list. -/
structure Swap (w w' : Seeds) (E : ℕ → Prop) (τ : ℕ → Option ℕ) (D₀ : EmbeddedDisk (ST1.representative s.1))
    (e f : FanCaller (ST1.representative s.1)) : Prop where
  disk : f.disk = e.disk
  eligible : f.eligible = e.eligible
  source : f.sourceIndex = e.sourceIndex
  lists : (f.poolKey = e.poolKey ∧ f.originalRim = e.originalRim ∧ e.poolKey ≠ D₀.key ∧ e.poolKey ≠ [2]) ∨
    ((∀ t ∈ e.eligible, E t) ∧ (∀ j, e.targetAt (k := k) (s, w) j = τ j) ∧ ∀ j, f.targetAt (k := k) (s, w') j = sieve E τ j)
  lost : e.disk = D₀ ∨ Lost D₀ e.disk

variable {w w' : Seeds} {E : ℕ → Prop} {τ : ℕ → Option ℕ} {D₀ : EmbeddedDisk (ST1.representative s.1)}
  (hw : ∀ q : SeedKey, q.2.1 ≠ D₀.key → ¬ (q.1 = 2 ∧ q.2.1 = [2]) → w q = w' q)

theorem Swap.active {e f : FanCaller (ST1.representative s.1)} (h : Swap w w' E τ D₀ e f) : f.active = e.active := by
  unfold FanCaller.active; rw [h.disk, h.source]

include hw in
theorem Swap.target {e f : FanCaller (ST1.representative s.1)} (h : Swap w w' E τ D₀ e f) :
    f.target (k := k) (s, w') = e.target (k := k) (s, w) := by
  rcases h.lists with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · have ht : ∀ j, f.targetAt (k := k) (s, w') j = e.targetAt (k := k) (s, w) j := fun j => by
      have h5 : targetSeed w' e.poolKey j = targetSeed w e.poolKey j := (hw (2, e.poolKey, j) h3 (fun h => h4 h.2)).symm
      unfold FanCaller.targetAt
      rw [h1, h2]
      dsimp only
      rw [h5]
    unfold FanCaller.target
    simp only [ht, h.eligible, h.active]
  · unfold FanCaller.target
    simp only [h2, h3, h.eligible, h.active]
    convert sieve_first E τ (Q := fun t => t ∈ e.eligible ∧ t ≠ e.active) fun t ht => h1 t ht.1

theorem key_ne_nil (D : EmbeddedDisk (ST1.representative s.1)) : D.key ≠ [] := by simp [EmbeddedDisk.key]
theorem key_ne_two (D : EmbeddedDisk (ST1.representative s.1)) : D.key ≠ [2] := by simp [EmbeddedDisk.key]

include hw in
theorem Swap.trace {e f : FanCaller (ST1.representative s.1)} (h : Swap w w' E τ D₀ e f) :
    callerTrace (k := k) (s, w') f = callerTrace (k := k) (s, w) e := by
  unfold callerTrace
  rw [h.target hw]
  cases e.target (k := k) (s, w) with
  | none => rfl
  | some t =>
    dsimp only
    rw [h.disk, h.source]
    exact (P956.route_congr (fun l => hw (0, [], l) (key_ne_nil D₀).symm (by simp)) _ _ _).symm

include hw in
theorem Swap.path {e f : FanCaller (ST1.representative s.1)} (h : Swap w w' E τ D₀ e f) :
    callerPath (k := k) (s, w) e 2 = callerPath (k := k) (s, w') f 2 := by
  refine path_eq ?_ ?_ 2
  · unfold callerSplit; rw [h.target hw, h.disk, h.source, h.active]
  · unfold callerSteps; rw [h.trace hw]

include hw in
theorem Swap.fresh {D : EmbeddedDisk (ST1.representative s.1)} (hD : Lost D₀ D) (b : Bool) :
    Swap w w' E τ D₀ (freshCaller (k := k) (s, w) D b) (freshCaller (k := k) (s, w') D b) := by
  have hs : sourceSeed w' D.key = sourceSeed w D.key := (hw (1, D.key, 0) hD.key_ne (by simp)).symm
  refine ⟨rfl, rfl, ?_, .inl ⟨rfl, ?_, hD.key_ne, key_ne_two D⟩, .inr hD⟩
  · simp only [freshCaller, hs]
  · simp only [freshCaller, hs]

/-- Fewer eligible slots on a smaller disk. -/
theorem Swap.pass {e f : FanCaller (ST1.representative s.1)} (h : Swap w w' E τ D₀ e f)
    {D : EmbeddedDisk (ST1.representative s.1)} (hD : D = D₀ ∨ Lost D₀ D) (p : ℕ → Prop) [DecidablePred p] (i : ℕ) :
    Swap w w' E τ D₀ ⟨D, e.poolKey, e.originalRim, e.eligible.filter (fun t => decide (p t)), i, false, false⟩
      ⟨D, f.poolKey, f.originalRim, f.eligible.filter (fun t => decide (p t)), i, false, false⟩ := by
  refine ⟨rfl, by dsimp only; rw [h.eligible], rfl, ?_, hD⟩
  rcases h.lists with h1 | ⟨h1, h2, h3⟩
  · exact .inl h1
  · exact .inr ⟨fun t ht => h1 t (List.mem_filter.1 ht).1, h2, h3⟩

include hw in
theorem Swap.children {e f : FanCaller (ST1.representative s.1)} (h : Swap w w' E τ D₀ e f) :
    List.Forall₂ (Swap w w' E τ D₀) (callerChildren (k := k) (s, w) e) (callerChildren (k := k) (s, w') f) := by
  have hdet : List.Forall₂ (Swap w w' E τ D₀) ((callerTrace (k := k) (s, w) e).map (detachedCaller (k := k) (s, w) e))
      ((callerTrace (k := k) (s, w') f).map (detachedCaller (k := k) (s, w') f)) := by
    rw [h.trace hw]
    have h0 : List.Forall₂ (fun a b => a ∈ callerTrace (k := k) (s, w) e ∧ a = b) (callerTrace (k := k) (s, w) e)
        (callerTrace (k := k) (s, w) e) := List.forall₂_same.2 fun a ha => ⟨ha, rfl⟩
    refine forall₂_map h0 _ _ ?_
    rintro a _ ⟨ha, rfl⟩
    have hl := (caller_trace_lost h.lost ha).1
    rcases a with ⟨step, inst, C, Z⟩
    cases step with
    | face s' runs => exact Swap.fresh hw hl true
    | bridge s' j =>
      simp only [detachedCaller, h.eligible]
      split_ifs
      · exact Swap.fresh hw hl false
      · have := h.pass (.inr hl) (· ∈ C.boundary) 0
        rw [h.eligible] at this
        exact this
  have hterm : Option.Rel (Swap w w' E τ D₀) (terminalCaller (k := k) (s, w) e) (terminalCaller (k := k) (s, w') f) := by
    unfold terminalCaller
    rw [h.target hw, h.trace hw]
    cases e.target (k := k) (s, w) with
    | none => exact .none
    | some t =>
      simp only [Option.bind_eq_bind, Option.bind_some, h.eligible, h.disk, h.active]
      have hl : ∀ D, D = (((callerTrace (k := k) (s, w) e).getLast?).map (·.after.disk)).getD e.disk → D = D₀ ∨ Lost D₀ D := by
        rintro D rfl
        cases hq : (callerTrace (k := k) (s, w) e).getLast? with
        | none => exact h.lost
        | some a => exact .inr (caller_trace_lost h.lost (List.mem_of_getLast? hq)).2
      split_ifs
      · exact .none
      · have := h.pass (hl _ rfl) (fun u => u ≠ t ∧ u ∈ ((((callerTrace (k := k) (s, w) e).getLast?).map (·.after.disk)).getD e.disk).boundary)
          (List.idxOf ((((callerTrace (k := k) (s, w) e).getLast?).map (·.after.frame.active)).getD e.active)
            ((((callerTrace (k := k) (s, w) e).getLast?).map (·.after.disk)).getD e.disk).boundary)
        rw [h.eligible] at this
        exact .some this
  refine forall₂_sort (forall₂_append hdet (option_rel_list hterm)) _ _ ?_
  intro a b a' b' h1 h2
  rw [h1.disk, h2.disk]

include hw in
/-- **The sieved list gives the same paths.** -/
theorem run_swap {e f : FanCaller (ST1.representative s.1)} (h : Swap w w' E τ D₀ e f) :
    run (k := k) (s, w) e = run (k := k) (s, w') f :=
  funext fun a => run_rel (x := ((s, w) : FiniteSample k)) (y := ((s, w') : FiniteSample k)) (Swap w w' E τ D₀)
    (fun _ _ h => h.path hw) (fun _ _ h => h.children hw) a e f h

end CriticalFK.P1726
