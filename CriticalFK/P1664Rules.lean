import CriticalFK.P1664Seeds
import CriticalFK.P1295Root
import CriticalFK.P874Trace

/-! P1664: the clocks and the jump selectors of a mosaic are rules on the word of the caller. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1664
open I01 S48

/-- The test of a selector: a bridge or a ring of more than `L` edges. -/
def big (L : ℝ) (f : Bool) (o : Option F14.Step) : Bool :=
  match o with
  | some (.bridge _ j) => !f ∧ L < j
  | some (.face _ runs) => f ∧ L < max runs.length runs.sum
  | none => false

def jumps (L : ℝ) (f : Bool) (w : List F14.Step) : List ℕ :=
  (List.range w.length).filter fun i => big L f w[i]?

/-- The place of the `r`-th large jump. -/
def jumpRule (L : ℝ) (f : Bool) (r : ℕ) : Rule := fun w => (jumps L f w)[r]?

theorem jumps_split (L : ℝ) (f : Bool) (w : List F14.Step) {l : ℕ} (h : l ≤ w.length) :
    ∃ t, (∀ i ∈ t, l ≤ i) ∧ jumps L f w = jumps L f (w.take l) ++ t := by
  refine ⟨((List.range (w.length - l)).map (l + ·)).filter fun i => big L f w[i]?, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hi).1
    omega
  · unfold jumps
    rw [List.length_take, min_eq_left h]
    conv_lhs => rw [show w.length = l + (w.length - l) by omega, List.range_add, List.filter_append]
    congr 1
    refine List.filter_congr fun i hi => ?_
    rw [List.getElem?_take_of_lt (List.mem_range.1 hi)]

theorem jump_stops (L : ℝ) (f : Bool) (r : ℕ) : Stops fun w => (jumpRule L f r w).map (· + 1) := by
  intro w l h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_getElem? hj
  have hl : j + 1 ≤ w.length := List.mem_range.1 (List.mem_filter.1 hm).1
  refine ⟨hl, fun w' hw' he => ?_⟩
  obtain ⟨t, ht, h1⟩ := jumps_split L f w hl
  obtain ⟨t', -, h2⟩ := jumps_split L f w' hw'
  have hr : r < (jumps L f (w.take (j+1))).length := by
    by_contra! hc
    have h3 : (jumps L f w)[r]? = some j := hj
    rw [h1, List.getElem?_append_right hc] at h3
    have := ht _ (List.mem_of_getElem? h3)
    omega
  have h4 : (jumps L f w')[r]? = some j := by
    rw [h2, he, List.getElem?_append_left hr, ← List.getElem?_append_left (l₂ := t) hr, ← h1]
    exact hj
  change ((jumps L f w')[r]?).map (· + 1) = some (j+1)
  rw [h4]; rfl

/-- A clock. -/
def clock (l : ℕ) : Rule := fun w => if l ≤ w.length then some l else none

theorem clock_stops (l : ℕ) : Stops (clock l) := by
  intro w l' h
  unfold clock at h ⊢
  split_ifs at h with hl
  obtain rfl := Option.some.inj h
  exact ⟨hl, fun w' hw' _ => ite_eq_left hw'⟩

/-- The selector of request `i`, if it is a jump of the caller `a`. -/
def chosen (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (a : S12.Address) (i : ℕ) : Rule :=
  match q[i]? with
  | some (.bridge b ε) => if b = a then jumpRule (ε*P) false (m.2[i]?.getD 0) else fun _ => none
  | some (.face b ε) | some (.chunk b ε _ _) =>
      if b = a then jumpRule (ε*P) true (m.2[i]?.getD 0) else fun _ => none
  | _ => fun _ => none

theorem chosen_stops (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (a : S12.Address) (i : ℕ) :
    Stops fun w => (chosen P q m a i w).map (· + 1) := by
  have h0 : Stops fun _ => ((none : Option ℕ)).map (· + 1) := fun _ _ h => by cases h
  unfold chosen
  cases q[i]? with
  | none => exact h0
  | some r =>
    cases r <;> dsimp only <;> try split_ifs
    all_goals first | exact jump_stops _ _ _ | exact h0

def word (x : PalmSample) (a : S12.Address) : List F14.Step := (mosaicTrace x a).map (·.step)

theorem mosaicJumps_eq (x : PalmSample) (a : S12.Address) (P : ℝ) (ε : ℚ) (f : Bool) :
    mosaicJumpIndices x a P ε f = jumps (ε*P) f (word x a) := by
  unfold mosaicJumpIndices jumps word
  rw [List.length_map]
  refine List.filter_congr fun i _ => ?_
  rw [List.getElem?_map]
  rfl

theorem designated_eq (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks)
    (a : S12.Address) (i : ℕ) : designatedStep x P q m a i = chosen P q m a i (word x a) := by
  unfold designatedStep chosen
  cases q[i]? with
  | none => rfl
  | some r =>
    cases r <;> dsimp only <;> try split_ifs
    all_goals first | rfl | (rw [mosaicJumps_eq]; rfl)

/-- The step number of a cut, read from the word. -/
def stepOf (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (a : S12.Address) (t : MosaicTime)
    (w : List F14.Step) : ℕ :=
  match t with
  | .start => 0
  | .stop => w.length
  | .beforeJump i => (chosen P q m a i w).getD 0
  | .afterJump i => ((chosen P q m a i w).map (· + 1)).getD 0
  | t => ⌊F05.peelingTime P * mosaicTime m t⌋₊

theorem requestStep_eq (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks)
    (a : S12.Address) (t : MosaicTime) : requestStep x P q m a t = stepOf P q m a t (word x a) := by
  cases t <;> simp only [requestStep, stepOf, designated_eq, word, List.length_map]

/-- The rule of a terminal. -/
def frontRule (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (a : S12.Address) : MosaicTime → Rule
  | .afterJump i => fun w => (chosen P q m a i w).map (· + 1)
  | t => clock (stepOf P q m a t [])

theorem front_stops (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (a : S12.Address) (t : MosaicTime) :
    Stops (frontRule P q m a t) := by
  cases t <;> first | exact chosen_stops P q m a _ | exact clock_stops _

/-- `j` comes before `i` in the order by size, ties by time. -/
def Ahead (s : ℕ → ℕ) (j i : ℕ) : Prop := s i < s j ∨ s j = s i ∧ j < i

/-- The number of steps of `[l,r)` ahead of `i`. -/
def ahead (s : ℕ → ℕ) (l r i : ℕ) : ℕ := ((Finset.Ico l r).filter fun j => Ahead s j i).card

theorem ahead_inj {s : ℕ → ℕ} {l r i j : ℕ} (hi : i ∈ Finset.Ico l r) (hj : j ∈ Finset.Ico l r)
    (h : ahead s l r i = ahead s l r j) : i = j := by
  have key : ∀ i j, i ∈ Finset.Ico l r → Ahead s i j → ahead s l r i < ahead s l r j := by
    intro i j hi hij
    refine Finset.card_lt_card ⟨fun a ha => ?_, fun hc => ?_⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
      refine Finset.mem_filter.2 ⟨h1, ?_⟩
      unfold Ahead at *; omega
    · have := (Finset.mem_filter.1 (hc (Finset.mem_filter.2 ⟨hi, hij⟩))).2
      unfold Ahead at this; omega
  by_contra hne
  have : Ahead s i j ∨ Ahead s j i := by unfold Ahead; omega
  rcases this with h1 | h1
  · exact absurd (key i j hi h1) (by omega)
  · exact absurd (key j i hj h1) (by omega)

def sizes (w : List F14.Step) (i : ℕ) : ℕ := (w[i]?.map F14.Step.child).getD 0

/-- The detached disk of rank `r` in the window of a sweep. -/
def kidRule (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (a : S12.Address) (t u : MosaicTime)
    (r : ℕ) : Rule := fun w =>
  let l := stepOf P q m a t w
  let n := min (stepOf P q m a u w) w.length
  (List.range w.length).find? fun i => i ∈ Finset.Ico l n ∧ ahead (sizes w) l n i = r

theorem kidRule_eq {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {a : S12.Address}
    {t u : MosaicTime} {w : List F14.Step} {i : ℕ}
    (hi : i ∈ Finset.Ico (stepOf P q m a t w) (min (stepOf P q m a u w) w.length)) :
    kidRule P q m a t u (ahead (sizes w) (stepOf P q m a t w) (min (stepOf P q m a u w) w.length) i)
      w = some i := by
  unfold kidRule
  dsimp only
  have hw : i < w.length := by have := Finset.mem_Ico.1 hi; omega
  cases h : (List.range w.length).find? _ with
  | none =>
    have := List.find?_eq_none.1 h i (List.mem_range.2 hw)
    simp only [decide_eq_true_eq] at this
    exact absurd trivial (by simp [hi] at this)
  | some j =>
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    rw [ahead_inj this.1 hi this.2]

/-! Addresses. -/

/-- One entry of an address below the root. -/
def stepRule (B : ℕ) (i : ℕ) : Rule :=
  match Encodable.decode (α := Bool × ℚ × ℕ) i with
  | none => fun _ => none
  | some (f,ε,r) => if ε ≤ 0 then fun _ => none else jumpRule (ε*B) f r

def down (a : S12.Address) (B : ℕ) : List Rule := a.map (stepRule B)

theorem descend_walk (x : PalmSample) (a : S12.Address) :
    ∀ c, descendMosaicCaller x c a = walk x.2.1 c (down a (palmBlue x)) := by
  induction a with
  | nil => intro c; rfl
  | cons i a ih =>
    intro c
    unfold descendMosaicCaller down
    rw [List.map_cons, walk]
    unfold stepRule
    cases hd : Encodable.decode (α := Bool × ℚ × ℕ) i with
    | none => rfl
    | some z =>
      obtain ⟨f, ε, r⟩ := z
      simp only [Option.bind_eq_bind, Option.bind_some]
      by_cases h0 : ε ≤ 0
      · simp [h0]
      · simp only [h0, ite_false]
        have hj : (List.range (callerTrace x.2.1 c).length).filter (fun j =>
            big (ε * palmBlue x) f (((callerTrace x.2.1 c)[j]?).map (·.step))) =
            jumps (ε * palmBlue x) f (callerSteps x.2.1 c) := by
          unfold jumps callerSteps
          rw [List.length_map]
          refine List.filter_congr fun i _ => ?_
          rw [List.getElem?_map]
        have hr : jumpRule (ε * palmBlue x) f r (callerSteps x.2.1 c) =
            ((List.range (callerTrace x.2.1 c).length).filter (fun j =>
              big (ε * palmBlue x) f (((callerTrace x.2.1 c)[j]?).map (·.step))))[r]? := by
          rw [hj]; rfl
        rw [hr]
        refine congrArg (Option.bind _) (funext fun j => congrArg (Option.bind _) (funext fun e => ih _))

/-- The side and the rules of an address. -/
def sideOf : S12.Address → Bool
  | 0 :: _ => true
  | _ => false
def rulesOf : S12.Address → ℕ → List Rule
  | [] => fun _ => []
  | 0 :: a => down a
  | (i+1) :: a => down (i :: a)

theorem mosaic_walk (x : PalmSample) (a : S12.Address) :
    mosaicCaller x a = (embeddedCut (markedLoop x)).bind fun pair =>
      walk x.2.1 (freshCaller x.2.1 (if sideOf a then pair.2 else pair.1) true)
        (rulesOf a (palmBlue x)) := by
  unfold mosaicCaller
  simp only [Option.bind_eq_bind]
  refine congrArg _ (funext fun pair => ?_)
  match a with
  | [] => rfl
  | 0 :: a => exact descend_walk x a _
  | (i+1) :: a => exact descend_walk x (i :: a) _

theorem palmFound_eq {x : PalmSample} {a : S12.Address} {c} (h : mosaicCaller x a = some c)
    (s : ℕ → Spot) : palmFound x (sideOf a) (rulesOf a) s = spotAt x.2.1 c (s (palmBlue x)) := by
  rw [mosaic_walk] at h
  unfold palmFound found
  obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.1 h
  rw [hp, Option.bind_some, h, Option.bind_some]

end CriticalFK.P1664
