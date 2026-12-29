import CriticalFK.P587Perimeter

/-! Two samples with the same words of the earlier runs have the same polygons (names, perimeters
and places of the original slots) before a run, the same start of the run and the same readings. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P587
open I01 F14 S19

structure Same (P P' : PolygonState) : Prop where
  size : ∀ q, (P.polygon q).map Sigma.fst = (P'.polygon q).map Sigma.fst
  place : P.place = P'.place

def runKey (r : HelperRun) : List ℕ × ℕ × ℕ := (r.key,r.filling.1,r.slot)
def runWord (r : HelperRun) : Word := r.trace.steps.map Prod.fst

lemma run_key (P : PolygonState) (seed : Option ℕ) (c : List Bool) :
    (P.run seed c).map runKey = (seed.bind P.place).bind fun x =>
      ((P.polygon x.1).map Sigma.fst).bind fun q => if q = 0 then none else some (x.1,q,x.2) := by
  unfold PolygonState.run
  cases hx : seed.bind P.place with
  | none => simp [hx]
  | some x =>
    cases hF : P.polygon x.1 with
    | none => simp [hx, hF]
    | some F =>
      have h := segment_isSome F x.2 c
      cases hT : segmentFrom F x.2 c with
      | none =>
        have h0 : F.1 = 0 := by simpa [hT] using h
        simp [hx, hF, hT, h0]
      | some T =>
        have h0 : F.1 ≠ 0 := by simpa [hT] using h
        simp [hx, hF, hT, h0, runKey]

lemma same_run {P P' : PolygonState} (h : Same P P') (seed : Option ℕ) (c c' : List Bool) :
    (P.run seed c).map runKey = (P'.run seed c').map runKey := by
  rw [run_key, run_key, h.place]
  congr 1
  funext x
  rw [h.size]

lemma same_after {P P' : PolygonState} (h : Same P P') (k : ℕ) {r r' : HelperRun}
    (hk : runKey r = runKey r') (hw : runWord r = runWord r')
    {seed : Option ℕ} {c c' : List Bool} (hr : P.run seed c = some r)
    (hr' : P'.run seed c' = some r') : Same (P.after k r) (P'.after k r') := by
  have h1 : r.key = r'.key := congrArg Prod.fst hk
  have h2 : r.filling.1 = r'.filling.1 := congrArg (fun x => x.2.1) hk
  have h3 : r.slot = r'.slot := congrArg (fun x => x.2.2) hk
  have hl : r.trace.steps.length = r'.trace.steps.length := by
    have := congrArg List.length hw
    simpa [runWord] using this
  have hw' : r.trace.steps.map Prod.fst = r'.trace.steps.map Prod.fst := hw
  constructor
  · intro q
    simp only [PolygonState.after, ← h1, ← hl]
    by_cases hq : q = r.key
    · simp [hq]
    · simp only [hq, if_false]
      by_cases he : ∃ v ≤ r.trace.steps.length, q = r.key ++ [k,v]
      · simp only [he, dite_true, Option.map_some]
        rw [(segment_facts (P574.run_some hr).2).2.1, (segment_facts (P574.run_some hr').2).2.1,
          h2, hw']
      · simp only [he, dite_false]
        exact h.size q
  · funext y
    simp only [PolygonState.after, h.place, h1, h2, h3, hw']

section Induction
variable {J J' : S08.Filling} (seed : ℕ → Option ℕ) (c c' : ℕ → List Bool)

def words (J : S08.Filling) (seed : ℕ → Option ℕ) (c : ℕ → List Bool) (i : ℕ) : Option Word :=
  (helperRun J seed c i).map runWord

theorem same_before (hJ : J.1 = J'.1) (k : ℕ)
    (hw : ∀ i < k, words J seed c i = words J' seed c' i) :
    Same (polygonsBefore J seed c k) (polygonsBefore J' seed c' k) := by
  induction k with
  | zero =>
    constructor
    · intro q
      simp only [polygonsBefore, initialPolygons]
      split_ifs <;> simp [hJ]
    · funext y
      simp only [polygonsBefore, initialPolygons, hJ]
  | succ k ih =>
    have h := ih fun i hi => hw i (by omega)
    have h1 := same_run h (seed k) (c k) (c' k)
    have h2 := hw k (by omega)
    unfold words helperRun at h2
    simp only [polygonsBefore]
    cases hr : (polygonsBefore J seed c k).run (seed k) (c k) with
    | none =>
      cases hr' : (polygonsBefore J' seed c' k).run (seed k) (c' k) with
      | none => exact h
      | some r' => simp [hr, hr'] at h1
    | some r =>
      cases hr' : (polygonsBefore J' seed c' k).run (seed k) (c' k) with
      | none => simp [hr, hr'] at h1
      | some r' =>
        rw [hr, hr'] at h1 h2
        exact same_after h k (Option.some.inj h1) (Option.some.inj h2) hr hr'

theorem same_words (hJ : J.1 = J'.1) (k : ℕ)
    (hl : (List.range k).filterMap (words J seed c) = (List.range k).filterMap (words J' seed c')) :
    ∀ i < k, words J seed c i = words J' seed c' i := by
  have key : ∀ i ≤ k, ∀ j < i, words J seed c j = words J' seed c' j := by
    intro i
    induction i with
    | zero => intro _ j hj; omega
    | succ i ih =>
      intro hi j hj
      have h0 := ih (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h0 j hj
      have h1 := same_run (same_before seed c c' hJ j h0) (seed j) (c j) (c' j)
      obtain ⟨m,rfl⟩ : ∃ m, k = j + (m+1) := ⟨k-j-1, by omega⟩
      rw [List.range_add, List.filterMap_append, List.filterMap_append,
        List.filterMap_congr (g := words J' seed c') fun a ha => h0 a (List.mem_range.1 ha)] at hl
      have h2 := List.append_cancel_left hl
      rw [List.range_succ_eq_map, List.map_cons, List.filterMap_cons, List.filterMap_cons,
        Nat.add_zero] at h2
      have h3 : (words J seed c j).isSome = (words J' seed c' j).isSome := by
        have := congrArg Option.isSome h1
        simpa [words, helperRun] using this
      cases h4 : words J seed c j with
      | none =>
        cases h5 : words J' seed c' j with
        | none => rfl
        | some b => simp [h4, h5] at h3
      | some a =>
        cases h5 : words J' seed c' j with
        | none => simp [h4, h5] at h3
        | some b =>
          rw [h4, h5] at h2
          exact congrArg some (List.cons.inj h2).1
  exact key k le_rfl

end Induction

/-! ### Two samples -/

variable {d : ℕ} {x x' : HelperSample} {t : Fin d → ℤ}

/-- The word of run `i` in child `u`. -/
def earlier (x : HelperSample) (t : Fin d → ℤ) (u i : ℕ) : Option Word :=
  (scheduledRun x t u i).map runWord

lemma steps_word (x : HelperSample) : x.trace.steps.map Prod.fst = x.main.word :=
  P574.main_word x.main

lemma seed_eq (hp : x.main.1 = x'.main.1) (hw : x.main.word = x'.main.word) (u : ℕ) :
    seedSlot x t u = seedSlot x' t u := by
  have hper : x.trace.perimeter = x'.trace.perimeter := by
    change (balancedTrace x.main.code).perimeter = (balancedTrace x'.main.code).perimeter
    rw [P574.main_perimeter, P574.main_perimeter, hp]
  have hst : x.trace.steps.map Prod.fst = x'.trace.steps.map Prod.fst := by
    rw [steps_word, steps_word, hw]
  funext i
  simp only [seedSlot, P574.slot_congr hper hst, (P574.label_congr hper hst).2.2]

lemma child_eq (hp : x.main.1 = x'.main.1) (hw : x.main.word = x'.main.word) (u : ℕ) :
    (x.trace.fillingAt u).1 = (x'.trace.fillingAt u).1 := by
  obtain ⟨h1,h2,-⟩ := code_facts x.main.disk.1 x.main.disk.2
  obtain ⟨h1',h2',-⟩ := code_facts x'.main.disk.1 x'.main.disk.2
  have h3 := trace_child h1 u
  have h4 := trace_child h1' u
  have e1 := steps_word x
  have e2 := steps_word x'
  change (balancedTrace x.main.code).steps.map Prod.fst = _ at e1
  change (balancedTrace x'.main.code).steps.map Prod.fst = _ at e2
  change ((balancedTrace x.main.code).fillingAt u).1 = _ at h3
  change ((balancedTrace x'.main.code).fillingAt u).1 = _ at h4
  change ((balancedTrace x.main.code).fillingAt u).1 = ((balancedTrace x'.main.code).fillingAt u).1
  rw [h3, h4, h2, h2']
  change childPerimeter _ ((balancedTrace x.main.code).steps.map Prod.fst) u =
    childPerimeter _ ((balancedTrace x'.main.code).steps.map Prod.fst) u
  rw [e1, e2, hw, hp]

/-- Everything which is read at the start of run `k` agrees. -/
theorem same_polygons (hp : x.main.1 = x'.main.1) (hw : x.main.word = x'.main.word) {u k : ℕ}
    (he : ∀ i < k, earlier x t u i = earlier x' t u i) :
    Same (helperPolygons x t u k) (helperPolygons x' t u k) := by
  unfold helperPolygons
  rw [seed_eq hp hw]
  refine same_before _ _ _ (child_eq hp hw u) k fun i hi => ?_
  have := he i hi
  unfold earlier scheduledRun at this
  rwa [seed_eq hp hw] at this

theorem same_start (hp : x.main.1 = x'.main.1) (hw : x.main.word = x'.main.word) {u k : ℕ}
    (he : ∀ i < k, earlier x t u i = earlier x' t u i) :
    (scheduledRun x t u k).map runKey = (scheduledRun x' t u k).map runKey := by
  have h := same_polygons hp hw he
  unfold scheduledRun helperRun
  unfold helperPolygons at h
  rw [seed_eq hp hw] at h ⊢
  exact same_run h _ _ _

/-- The history determines the word and the words of the earlier runs in the same disk. -/
theorem history_words (hp : x.main.1 = x'.main.1) {u k : ℕ}
    (h : helperHistory x t u k = helperHistory x' t u k) :
    x.main.word = x'.main.word ∧ ∀ i < k, earlier x t u i = earlier x' t u i := by
  have hw : x.main.word = x'.main.word := by
    rw [← steps_word, ← steps_word]
    exact congrArg S20.HelperHistory.mainWord h
  refine ⟨hw, ?_⟩
  have h1 : (List.range k).filterMap (earlier x t u) = (List.range k).filterMap (earlier x' t u) :=
    congrArg S20.HelperHistory.earlierWords h
  unfold earlier scheduledRun at h1 ⊢
  rw [seed_eq hp hw] at h1 ⊢
  exact same_words _ _ _ (child_eq hp hw u) k h1

end CriticalFK.P587
