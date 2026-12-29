import CriticalFK.P580Transfer
import CriticalFK.P587Place

noncomputable section
open scoped Classical BigOperators
namespace CriticalFK.P580
open I01 F14 S19 P587

/-- Contribution of one step to coordinate `a`. -/
def part (x : Step) (a : Fin 2) : ℤ :=
  if (S08.forgetStep x).1 = (if a = 0 then .left else .right) then (S08.forgetStep x).2 else 0

theorem part_add (x : Step) : part x 0 + part x 1 = x.increment := by
  cases x with
  | bridge s j => cases s <;> simp [part, S08.forgetStep, Step.side]
  | face s runs => cases s <;> simp [part, S08.forgetStep, Step.side]

theorem trace_path_nat (T : SegmentTrace) (u : ℕ) (a : Fin 2) :
    T.path u a = (((T.steps.map Prod.fst).take u).map fun x => part x a).sum := by
  rw [← List.map_take, List.map_map]; rfl

theorem trace_path_add (T : SegmentTrace) (u m : ℕ) (a : Fin 2) :
    T.path ((u+m : ℕ) : ℤ) a = T.path u a +
      ((((T.steps.map Prod.fst).drop u).take m).map fun x => part x a).sum := by
  rw [trace_path_nat, trace_path_nat, List.take_add, List.map_append, List.sum_append]

theorem trace_path_succ (T : SegmentTrace) {u : ℕ} {x : Step} (h : T.steps[u]?.map Prod.fst = some x)
    (a : Fin 2) : T.path ((u+1 : ℕ) : ℤ) a = T.path u a + part x a := by
  rw [← List.getElem?_map] at h
  obtain ⟨hu,hx⟩ := List.getElem?_eq_some_iff.1 h
  rw [trace_path_nat, trace_path_nat, List.take_succ_eq_append_getElem hu, hx]
  simp

theorem sum_moves (w : Word) (inc : ℕ → S08.RawMove)
    (h : ∀ i x, w[i]? = some x → inc i = S08.forgetStep x) (a : Fin 2) (n : ℕ) (hn : n ≤ w.length) :
    ∑ i ∈ Finset.range n, (if (inc i).1 = (if a = 0 then .left else .right) then (inc i).2 else 0) =
      ((w.take n).map fun x => part x a).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : n < w.length := hn
    rw [Finset.sum_range_succ, ih hn'.le, List.take_succ_eq_append_getElem hn',
      h n _ (List.getElem?_eq_getElem hn'), List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    rfl

theorem main_length (z : FiniteBalancedSample) :
    (balancedTrace z.code).steps.length = z.word.length := P574.trace_length _

/-- The path of the sample and the path of its trace agree up to the stopping time. -/
theorem main_path (z : FiniteBalancedSample) {u : ℤ} (hu : u ≤ z.word.length) (a : Fin 2) :
    (balancedTrace z.code).path u a = z.path u a := by
  have h1 : (balancedTrace z.code).path u a = (balancedTrace z.code).path (u.toNat : ℤ) a := by
    unfold SegmentTrace.path; rw [Int.toNat_natCast]
  rw [h1, trace_path_nat, P574.main_word]
  refine (sum_moves z.word z.increment (fun i x hx => ?_) a u.toNat (by omega)).symm
  simp only [FiniteBalancedSample.increment, hx]

theorem run_path (q : HelperRun) (tail : List S08.RawMove) {u : ℕ} (hu : u ≤ q.trace.steps.length)
    (a : Fin 2) : q.path tail u a = q.trace.path u a := by
  rw [trace_path_nat]
  refine sum_moves _ (q.increment tail) (fun i x hx => ?_) a u (by simpa using hu)
  rw [List.getElem?_map, Option.map_eq_some_iff] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  simp only [HelperRun.increment, hy]

theorem movesSum_take (T : SegmentTrace) {lo n i : ℕ} (hi : i ≤ n) (first : ℤ) (a : Fin 2) :
    movesSum ((T.block lo n first).moves.take i) a = T.path ((lo+i : ℕ) : ℤ) a - T.path lo a := by
  rw [trace_path_add, add_sub_cancel_left]
  unfold movesSum SegmentTrace.block
  dsimp only
  rw [← List.map_take, List.take_take, min_eq_left hi, List.map_map, ← List.map_drop, ← List.map_take,
    List.map_map]
  rfl

theorem movesSum_append (l l' : List (S20.RetainedMove S20.DiskPayload)) (a : Fin 2) :
    movesSum (l ++ l') a = movesSum l a + movesSum l' a := by
  unfold movesSum; rw [List.map_append, List.sum_append]

theorem block_length (T : SegmentTrace) {lo n : ℕ} (h : lo + n ≤ T.steps.length) (first : ℤ) :
    (T.block lo n first).moves.length = n := by
  unfold SegmentTrace.block
  dsimp only
  rw [List.length_map, List.length_take, List.length_drop]; omega

theorem movesSum_last (T : SegmentTrace) {lo n i : ℕ} (hi : i ≤ n) (first : ℤ) (a : Fin 2)
    (h : lo + n ≤ T.steps.length) :
    movesSum ((T.block lo n first).moves.drop ((T.block lo n first).moves.length - i)) a =
      T.path ((lo+n : ℕ) : ℤ) a - T.path ((lo+n-i : ℕ) : ℤ) a := by
  rw [block_length T h]
  have h1 := movesSum_append ((T.block lo n first).moves.take (n-i)) ((T.block lo n first).moves.drop (n-i)) a
  rw [List.take_append_drop] at h1
  have h2 := movesSum_take T (le_refl n) first a (lo := lo)
  rw [List.take_of_length_le (block_length T h first).le] at h2
  have h3 := movesSum_take T (Nat.sub_le n i) first a (lo := lo)
  rw [show lo+n-i = lo+(n-i) by omega]
  linarith


theorem end_take (w : Word) : ∀ (p u : ℕ), ValidWord p w → u ≤ w.length →
    (endPerimeter p (w.take u) : ℤ) = p + ((w.take u).map Step.increment).sum := by
  induction w with
  | nil => intro p u _ _; simp [endPerimeter]
  | cons x w ih =>
    intro p u hv hu
    cases u with
    | zero => simp [endPerimeter]
    | succ u =>
      simp only [List.take_succ_cons, endPerimeter, List.map_cons, List.sum_cons]
      rw [ih _ u hv.2 (by simpa using hu), increment_exact hv.1]
      ring

/-- Upper minus lower end is the perimeter minus one. -/
theorem width (T : SegmentTrace) (hv : ValidWord T.perimeter (T.steps.map Prod.fst)) {u : ℕ}
    (hu : u ≤ T.steps.length) : T.height u - T.floor u =
      (endPerimeter T.perimeter ((T.steps.map Prod.fst).take u) : ℤ) - 1 := by
  rw [end_take _ _ _ hv (by simpa using hu)]
  unfold SegmentTrace.height SegmentTrace.floor
  rw [trace_path_nat, trace_path_nat]
  have h : ∀ l : Word, (l.map fun x => part x 0).sum + (l.map fun x => part x 1).sum =
      (l.map Step.increment).sum := fun l => by
    rw [← List.sum_map_add]; simp only [part_add]
  linarith [h ((T.steps.map Prod.fst).take u)]

theorem run_band (p n : ℕ) (d : DiskCode) (hd : d.WellFormed) : ∀ u < (runSegment p n d).word.length,
    InBand p (endPerimeter d.perimeter ((runSegment p n d).word.take u)) := by
  induction n generalizing d with
  | zero => intro u hu; simp [runSegment] at hu
  | succ n ih =>
    intro u hu
    simp only [runSegment] at hu ⊢
    split_ifs at hu ⊢ with h
    · cases u with
      | zero => exact h.1
      | succ u =>
        simp only [SegmentOutput.prepend, List.length_cons] at hu ⊢
        rw [List.take_succ_cons, endPerimeter, ← retained_perimeter d hd]
        exact ih d.retained (retained_wf d hd) u (by omega)
    · simp at hu

theorem trace_width {c : DiskCode} (hc : c.WellFormed) {u : ℕ}
    (hu : u < (balancedTrace c).steps.length) :
    (c.perimeter : ℤ) ≤ 2 * ((balancedTrace c).height u - (balancedTrace c).floor u + 1) := by
  have hv : ValidWord (balancedTrace c).perimeter ((balancedTrace c).steps.map Prod.fst) := by
    rw [P574.trace_word]; exact run_valid _ _ _ hc
  rw [width _ hv hu.le, P574.trace_word]
  rw [P574.trace_length] at hu
  have := (run_band _ _ _ hc u hu).1
  change c.perimeter ≤ 2 * endPerimeter c.perimeter ((balancedSegment c).word.take u) at this
  change _ ≤ 2 * ((endPerimeter c.perimeter ((balancedSegment c).word.take u) : ℤ) - 1 + 1)
  omega

theorem main_width (z : FiniteBalancedSample) {u : ℕ} (hu : u < (balancedTrace z.code).steps.length) :
    (z.1 : ℤ) ≤ 2 * ((balancedTrace z.code).height u - (balancedTrace z.code).floor u + 1) := by
  obtain ⟨h1,h2,-⟩ := code_facts z.disk.1 z.disk.2
  have := trace_width h1 hu
  rwa [h2] at this

theorem helper_width {F : S08.Filling} {i : ℕ} {coins : List Bool} {T : SegmentTrace}
    (h : segmentFrom F i coins = some T) {u : ℕ} (hu : u < T.steps.length) :
    (F.1 : ℤ) ≤ 2 * (T.height u - T.floor u + 1) := by
  unfold segmentFrom at h
  split_ifs at h with h0
  obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h1,h2,-⟩ := code_facts E (fun k => coins[k]?.getD false)
  have := trace_width h1 hu
  rwa [h2] at this

end CriticalFK.P580
