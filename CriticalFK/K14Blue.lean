import CriticalFK.P598Tree
import CriticalFK.I01DefsActualSurface

/-! K14: the colour of the disk of a caller. It is read from the address in the mosaic (`addressBlue`, lemmas moved here from `P595Test.lean`),
and from the signs of the callers above it in the embedded tree (`P598.blueAt`): a positive child (cut off by a face) has the other colour, a
negative one (cut off by a bridge, or the survivor) the same. So two inputs which show the same disk can be asked to give it the same colour. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P595
open I01

/-! The colour of a caller of the mosaic. -/

theorem event_blue {k : ℕ} {x : FiniteSample k} {z a} (h : IsPeelEvent x z a) :
    a.after.disk.blue = z.disk.blue ∧
      a.child.blue = (z.disk.blue != (match a.step with | .bridge _ _ => false | .face _ _ => true)) := by
  obtain ⟨_, _, _, _, h⟩ := h
  rcases hs : a.step with ⟨s, j⟩ | ⟨s, runs⟩ <;>
    rcases hi : a.instruction with ⟨s', j', q⟩ | ⟨s', d, r, c⟩ <;>
    simp only [hs, hi] at h
  · obtain ⟨_, _, _, hb, _⟩ := h
    split_ifs at hb
    · obtain ⟨e, _, _, _, h1, h2, _⟩ := hb
      exact ⟨h2, by simp [h1]⟩
    · obtain ⟨e, _, _, _, h1, h2, _⟩ := hb
      exact ⟨h1, by simp [h2]⟩
  · obtain ⟨_, _, hf, _⟩ := h
    obtain ⟨_, _, _, e, _, _, _, h1, h2, _⟩ := hf
    exact ⟨h2, by simp [h1]⟩

theorem trace_blue {k : ℕ} (x : FiniteSample k) (fuel : ℕ) : ∀ z, ∀ a ∈ peelTrace x fuel z,
    a.child.blue = (z.disk.blue != (match a.step with | .bridge _ _ => false | .face _ _ => true)) := by
  induction fuel with
  | zero => simp [peelTrace]
  | succ n ih =>
    intro z a ha
    rw [peelTrace] at ha
    split at ha
    · simp at ha
    next b hb =>
      have hb' : IsPeelEvent x z b := by
        unfold nextPeel at hb
        split at hb
        next h => cases hb; exact h.choose_spec
        next => simp at hb
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (event_blue hb').2
      · rw [ih _ _ ha, (event_blue hb').1]

theorem after_blue {k : ℕ} (x : FiniteSample k) (fuel : ℕ) : ∀ z, ∀ a ∈ peelTrace x fuel z, a.after.disk.blue = z.disk.blue := by
  induction fuel with
  | zero => simp [peelTrace]
  | succ n ih =>
    intro z a ha
    rw [peelTrace] at ha
    split at ha
    · simp at ha
    next b hb =>
      have hb' : IsPeelEvent x z b := by
        unfold nextPeel at hb
        split at hb
        next h => cases hb; exact h.choose_spec
        next => simp at hb
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (event_blue hb').1
      · rw [ih _ _ ha, (event_blue hb').1]

theorem detached_blue {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1))
    (a : PeelEvent (ST1.representative x.1.1)) : (detachedCaller x c a).disk.blue = a.child.blue := by
  unfold detachedCaller
  split
  · rfl
  · dsimp only
    split_ifs <;> rfl

theorem caller_blue {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) :
    ∀ a ∈ callerTrace x c, a.child.blue =
      (c.disk.blue != (match a.step with | .bridge _ _ => false | .face _ _ => true)) := by
  intro a ha
  unfold callerTrace at ha
  split at ha
  · simp at ha
  · exact trace_blue x _ _ a ha

theorem descend_blue (x : PalmSample) : ∀ (a : S12.Address) (c d : FanCaller (ST1.representative x.2.1.1.1)),
    descendMosaicCaller x c a = some d → d.disk.blue = descendBlue c.disk.blue a := by
  intro a
  induction a with
  | nil => intro c d h; cases h; rfl
  | cons i tail ih =>
    intro c d h
    rw [descendMosaicCaller] at h
    obtain ⟨⟨face,cutoff,rank⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split_ifs at h with h0
    obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    have h2 := (List.mem_filter.1 (List.mem_of_getElem? hj)).2
    have h3 := caller_blue x.2.1 c e (List.mem_of_getElem? he)
    rw [ih _ _ h, detached_blue, h3]
    simp only [descendBlue, h1]
    congr 2
    rw [he] at h2
    cases hs : e.step <;> simp [hs] at h2 <;> simp [h2.1]

/-- The colour read from the address is the colour of the disk of the caller. -/
theorem mosaic_blue {x : PalmSample} {a : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}
    (h : mosaicCaller x a = some c) : c.disk.blue = addressBlue a := by
  unfold mosaicCaller at h
  obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.1 h
  have hb : pair.1.blue = true ∧ pair.2.blue = false := by
    unfold embeddedCut at hp
    obtain ⟨q, _, hp⟩ := Option.bind_eq_some_iff.1 hp
    split_ifs at hp
    cases hp
    exact ⟨rfl,rfl⟩
  match a, h with
  | [], h => cases h; exact hb.1
  | 0 :: tail, h => rw [descend_blue x _ _ _ h]; simp [addressBlue, freshCaller, hb.2]
  | (i+1) :: tail, h => rw [descend_blue x _ _ _ h]; simp [addressBlue, freshCaller, hb.1]

end CriticalFK.P595

namespace CriticalFK.P598
open I01

/-- The caller a is there and positive. -/
def posAt (v : SurfaceInput) (a : S12.Address) : Bool := ((nodeAt v a).map fun p => p.2.1).getD false

/-- The colour changes at every positive caller on the way from s to s ++ l. -/
def walkBlue (v : SurfaceInput) : S12.Address → Bool → S12.Address → Bool
  | _, b, [] => b
  | s, b, i :: l => walkBlue v (s ++ [i]) (b != posAt v (s ++ [i])) l

/-- The colour of the disk of the caller a: the root [] is blue, [0] is red, and every positive caller has the other colour than its parent. -/
def blueAt (v : SurfaceInput) : S12.Address → Bool
  | [] => true
  | 0 :: l => walkBlue v [0] false l
  | (i+1) :: l => walkBlue v [] true ((i+1) :: l)

theorem walk_append (v : SurfaceInput) : ∀ (l s : S12.Address) (b : Bool) (e : S12.Address),
    walkBlue v s b (l ++ e) = walkBlue v (s ++ l) (walkBlue v s b l) e
  | [], s, b, e => by simp [walkBlue]
  | i :: l, s, b, e => by
    rw [List.cons_append, walkBlue, walk_append v l, walkBlue, List.append_assoc, List.singleton_append]

theorem walk_congr {v w : SurfaceInput} : ∀ (e a c : S12.Address) (b : Bool),
    (∀ e', e' ≠ [] → posAt v (a ++ e') = posAt w (c ++ e')) → walkBlue v a b e = walkBlue w c b e
  | [], a, c, b, _ => rfl
  | i :: e, a, c, b, h => by
    rw [walkBlue, walkBlue, h [i] (by simp)]
    exact walk_congr e _ _ _ fun e' _ => by rw [List.append_assoc, List.append_assoc]; exact h _ (by simp)

theorem blueAt_append (v : SurfaceInput) {a : S12.Address} (ha : a ≠ []) (e : S12.Address) :
    blueAt v (a ++ e) = walkBlue v a (blueAt v a) e := by
  match a, ha with
  | 0 :: l, _ => exact walk_append v l [0] false e
  | (i+1) :: l, _ => exact walk_append v ((i+1) :: l) [] true e

/-- Equal colour and equal signs below give equal colours below. -/
theorem blueAt_below {v w : SurfaceInput} {a c : S12.Address} (ha : a ≠ []) (hc : c ≠ []) (h : blueAt v a = blueAt w c)
    (hs : ∀ e, e ≠ [] → posAt v (a ++ e) = posAt w (c ++ e)) (e : S12.Address) : blueAt v (a ++ e) = blueAt w (c ++ e) := by
  rw [blueAt_append v ha, blueAt_append w hc, h]
  exact walk_congr e a c _ hs

theorem posAt_congr {v w : SurfaceInput} (h : v.1 = w.1) : posAt v = posAt w := by
  funext a; unfold posAt nodeAt; rw [h]

theorem blueAt_congr {v w : SurfaceInput} (h : v.1 = w.1) (a : S12.Address) : blueAt v a = blueAt w a := by
  have : ∀ e s b, walkBlue v s b e = walkBlue w s b e := fun e s b => walk_congr e s s b fun e' _ => by rw [posAt_congr h]
  match a with
  | [] => rfl
  | 0 :: l => exact this _ _ _
  | (i+1) :: l => exact this _ _ _

theorem posAt_measurable (a : S12.Address) : Measurable fun v : SurfaceInput => posAt v a := by
  have h : (fun v : SurfaceInput => posAt v a) = (Sum.elim (fun _ : Unit => false) fun p : S12.PrimaryNode => p.2.1) ∘
      fun v : SurfaceInput => v.1 a := by
    funext v
    simp only [posAt, nodeAt, Function.comp]
    cases v.1 a <;> rfl
  rw [h]
  exact (Measurable.sumElim measurable_const measurable_snd.fst).comp ((measurable_pi_apply a).comp measurable_fst)

theorem walk_measurable : ∀ (l s : S12.Address) (b : SurfaceInput → Bool), Measurable b →
    Measurable fun v : SurfaceInput => walkBlue v s (b v) l
  | [], _, _, h => h
  | i :: l, s, b, h => walk_measurable l (s ++ [i]) (fun v => b v != posAt v (s ++ [i]))
      ((measurable_of_countable fun p : Bool × Bool => p.1 != p.2).comp (h.prodMk (posAt_measurable _)))

theorem blueAt_measurable (a : S12.Address) : Measurable fun v : SurfaceInput => blueAt v a := by
  match a with
  | [] => exact measurable_const
  | 0 :: l => exact walk_measurable _ _ _ measurable_const
  | (i+1) :: l => exact walk_measurable _ _ _ measurable_const

/-! ### Finite callers -/

theorem children_blue {k : ℕ} (x : FiniteSample k) (c d : FanCaller (ST1.representative x.1.1)) (h : d ∈ callerChildren x c) :
    d.disk.blue = (c.disk.blue != d.positive) := by
  rw [callerChildren, List.mem_mergeSort, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨e,he,rfl⟩ := List.mem_map.1 h
    rw [P595.detached_blue, P595.caller_blue x c e he]
    congr 1
    unfold detachedCaller
    cases e.step with
    | face _ _ => rfl
    | bridge _ _ => dsimp only; split_ifs <;> rfl
  · rw [Option.mem_toList] at h
    unfold terminalCaller at h
    obtain ⟨t,-,h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split_ifs at h
    cases h
    rw [Bool.bne_false]
    cases hl : (callerTrace x c).getLast? with
    | none => rfl
    | some a =>
      have ha := List.mem_of_getLast? hl
      simp only [Option.map_some, Option.getD_some]
      unfold callerTrace at ha
      split at ha
      · simp at ha
      · exact P595.after_blue x _ _ a ha

/-- The colour of a finite caller is the colour of the first one, changed at every positive caller on the way. -/
theorem descend_blue {k : ℕ} (x : FiniteSample k) (v : SurfaceInput) : ∀ (l s : S12.Address)
    (c d : FanCaller (ST1.representative x.1.1)), descendCaller x c l = some d →
    (∀ e, e ≠ [] → e <+: l → ∀ d', descendCaller x c e = some d' → d'.positive = posAt v (s ++ e)) →
      d.disk.blue = walkBlue v s c.disk.blue l
  | [], _, c, d, h, _ => by cases h; rfl
  | i :: l, s, c, d, h, hs => by
    rw [descendCaller] at h
    obtain ⟨c',hc',h⟩ := Option.bind_eq_some_iff.1 h
    have h1 := hs [i] (by simp) (by simp) c' (by rw [descendCaller, hc']; rfl)
    rw [walkBlue, descend_blue x v l (s ++ [i]) c' d h fun e _ he d' hd' => ?_,
      children_blue x c c' (List.mem_of_getElem? hc'), h1]
    rw [hs (i :: e) (by simp) (by simpa using he) d' (by rw [descendCaller, hc']; exact hd'), List.append_assoc]
    rfl

end CriticalFK.P598
