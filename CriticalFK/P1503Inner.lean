import CriticalFK.P1503Ring

/-! The run in the disk of the ring: its path, its anchors, margins and displacement. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1503
open CriticalFK.I01 CriticalFK.P578

theorem wsum_single (x : Move) (a : Fin 2) :
    wsum [x] a = if (S08.forgetStep x.1).1 = (if a = 0 then .left else .right)
      then (S08.forgetStep x.1).2 else 0 := by simp [wsum]

theorem run_path (q : HelperRun) (tail : List S08.RawMove) (a : Fin 2) :
    ∀ i ≤ q.trace.steps.length, q.path tail (i : ℤ) a = wsum (q.trace.steps.take i) a := by
  intro i
  induction i with
  | zero => intro _; simp [HelperRun.path, wsum_nil]
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 : q.path tail ((i+1 : ℕ) : ℤ) a = q.path tail (i : ℤ) a +
        wsum [q.trace.steps[i]] a := by
      unfold HelperRun.path
      rw [Int.toNat_natCast, Int.toNat_natCast, Finset.sum_range_succ, wsum_single]
      congr 1
      simp only [HelperRun.increment, List.getElem?_eq_getElem (show i < q.trace.steps.length by omega)]
    rw [h2, h1, List.take_succ_eq_append_getElem (by omega), wsum_append]

/-- The charge of a run which starts in the whole disk. -/
def wholeCharge (u : ℕ) (x : ℕ) (J : S08.Filling) (s : ℕ) (S : SegmentTrace)
    (tail : List S08.RawMove) : Charge :=
  ⟨⟨.positive,u⟩, x, initialPolygons J, ⟨[],J,s,S⟩, tail, x⟩

theorem margin_eq {J : S08.Filling} {x : ℕ} (hx : x < J.1) (ccw : Bool) :
    (initialPolygons J).margin J x ccw = J.1 := by
  have hJ : 0 < J.1 := by omega
  have h1 : (initialPolygons J).place x = some ([],x) := ite_eq_left hx
  unfold PolygonState.margin
  rw [h1]
  dsimp only
  rw [show (initialPolygons J).polygon [] = some J by simp [initialPolygons]]
  dsimp only
  rw [min_self]
  refine Nat.findGreatest_eq fun s _ => ?_
  cases ccw
  · exact ite_eq_left (Nat.mod_lt _ hJ)
  · exact ite_eq_left (Nat.mod_lt _ hJ)

theorem offset_le {u x : ℕ} {J : S08.Filling} {s : ℕ} {S : SegmentTrace}
    {tail : List S08.RawMove} (hx : x < J.1) (hs : s < J.1) :
    |(wholeCharge u x J s S tail).offset| ≤ |(s : ℤ) - x| := by
  unfold Charge.offset Charge.leftDepth Charge.rightDepth wholeCharge
  dsimp only
  rcases le_total s x with h | h
  · have e1 : (x + J.1 - s) % J.1 = x - s := by
      rw [show x + J.1 - s = (x - s) + J.1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e1, abs_of_nonpos (show (s : ℤ) - x ≤ 0 by omega), abs_le]
    split_ifs <;> constructor <;> omega
  · have e1 : (s + J.1 - x) % J.1 = s - x := by
      rw [show s + J.1 - x = (s - x) + J.1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e1, abs_of_nonneg (show 0 ≤ (s : ℤ) - x by omega), abs_le]
    split_ifs <;> constructor <;> omega

theorem distance_eq {T S : SegmentTrace} {u x x' : ℕ} {J : S08.Filling} {s : ℕ}
    {tail : List S08.RawMove} {L : ℤ} (h : T.apertureSlot u L = some x') (hx : x' < J.1)
    (ccw : Bool) : (wholeCharge u x J s S tail).anchorDistance T L ccw =
      (if ccw then x' + J.1 - s else s + J.1 - x') % J.1 := by
  unfold Charge.anchorDistance wholeCharge
  dsimp only
  rw [h]
  have h1 : (some x').bind (initialPolygons J).place = some ([],x') := ite_eq_left hx
  rw [h1]
  dsimp only
  rw [ite_eq_left rfl]

theorem take_mono (runs : List ℕ) {i j : ℕ} (h : i ≤ j) : (runs.take i).sum ≤ (runs.take j).sum :=
  (List.take_sublist_take_left h).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem take_le (runs : List ℕ) (i : ℕ) : (runs.take i).sum ≤ runs.sum :=
  (List.take_sublist i runs).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- Integers in the ring: `y` slot of the label, `d₀`, `d₁` its distances to the anchors. -/
structure Corners (e : PassageCase) (P : ℝ) (runs : List ℕ) (m s : ℕ) (y d₀ d₁ : ℤ) : Prop where
  near : 1 ≤ seamNear e P
  far : seamNear e P < seamFar e P
  m1 : seamFar e P ≤ m
  m2 : m + seamFar e P + 1 ≤ runs.length
  hy : y = runs.sum - ((runs.take m).sum : ℤ)
  h0 : d₀ = ((runs.take m).sum : ℤ) - (runs.take (m - seamNear e P)).sum
  h1 : d₁ = ((runs.take (m + seamNear e P)).sum : ℤ) - (runs.take m).sum
  s0 : |(s : ℤ) - y| < d₀
  s1 : |(s : ℤ) - y| < d₁

theorem corners {e : PassageCase} {d : ℕ} (he : e.Valid d) {r P : ℝ} (hP : 1 ≤ P)
    (hv : 1 < (e.regime.v : ℝ) * P) {R : PassageRecord} (hR : RegularRecord e r P R)
    (hk : e.kind = .positive) {X Y runs : List ℕ} {a₁ : ℤ}
    (hf : RingFits e P X Y runs (ringIndex e r R a₁ runs.length))
    (ha : |(a₁ : ℝ)| ≤ (slack e : ℝ) * P) {s : ℕ} {y d₀ d₁ : ℤ}
    (hy : y = runs.sum - ((runs.take (ringIndex e r R a₁ runs.length)).sum : ℤ))
    (h0 : d₀ = ((runs.take (ringIndex e r R a₁ runs.length)).sum : ℤ) -
      (runs.take (ringIndex e r R a₁ runs.length - seamNear e P)).sum)
    (h1 : d₁ = ((runs.take (ringIndex e r R a₁ runs.length + seamNear e P)).sum : ℤ) -
      (runs.take (ringIndex e r R a₁ runs.length)).sum)
    (hs : |((s : ℤ) - y : ℝ)| ≤ (sourceWidth e : ℝ) * P) :
    Corners e P runs (ringIndex e r R a₁ runs.length) s y d₀ d₁ := by
  have hP0 : 0 < P := by linarith
  obtain ⟨p1,p2,p3,p4,-⟩ := parameters he hP0 hR (by simp [hk])
  obtain ⟨q1,q2⟩ := index_room he hP hR (by simp [hk]) ha runs.length hf.1
  obtain ⟨-,-,-,-,-,-,f7,f8⟩ := hf
  have n1 : (e.regime.v : ℝ) * P ≤ seamNear e P := Nat.le_ceil _
  have n2 : (seamNear e P : ℝ) < e.regime.v * P + 1 := Nat.ceil_lt_add_one p1.le
  have n3 : (e.regime.D : ℝ) * P < seamFar e P + 1 := Nat.lt_floor_add_one _
  have g7 := abs_le.1 f7
  have g8 := abs_le.1 f8
  have d0 : (d₀ : ℝ) = ((runs.take (ringIndex e r R a₁ runs.length)).sum : ℝ) -
      (runs.take (ringIndex e r R a₁ runs.length - seamNear e P)).sum := by rw [h0]; simp only [Int.cast_sub, Int.cast_natCast]
  have d1 : (d₁ : ℝ) = ((runs.take (ringIndex e r R a₁ runs.length + seamNear e P)).sum : ℝ) -
      (runs.take (ringIndex e r R a₁ runs.length)).sum := by rw [h1]; simp only [Int.cast_sub, Int.cast_natCast]
  refine ⟨?_, ?_, q1, q2, hy, h0, h1, ?_, ?_⟩
  · have : (0 : ℝ) < seamNear e P := by linarith
    exact_mod_cast this
  · have : (seamNear e P : ℝ) < seamFar e P := by linarith
    exact_mod_cast this
  · have : ((|(s : ℤ) - y| : ℤ) : ℝ) < d₀ := by push_cast at hs ⊢; linarith
    exact_mod_cast this
  · have : ((|(s : ℤ) - y| : ℤ) : ℝ) < d₁ := by push_cast at hs ⊢; linarith
    exact_mod_cast this

namespace Corners
variable {e : PassageCase} {P : ℝ} {runs : List ℕ} {m s : ℕ} {y d₀ d₁ : ℤ}

theorem order (C : Corners e P runs m s y d₀ d₁) :
    y + d₀ ≤ runs.sum ∧ 0 ≤ y - d₁ ∧ 0 < d₀ ∧ 0 < d₁ ∧ 0 < s ∧ s < runs.sum ∧
    0 < y ∧ y < runs.sum := by
  obtain ⟨-,-,-,-,h1,h2,h3,h4,h5⟩ := C
  have g1 := take_le runs (m + seamNear e P)
  have g2 := abs_lt.1 h4
  have g3 := abs_lt.1 h5
  have g4 := abs_nonneg ((s : ℤ) - y)
  omega

/-- The slots at the label and at both anchors. -/
theorem slots (C : Corners e P runs m s y d₀ d₁) :
    (innerSlot runs m : ℤ) = y ∧
    ((innerSlot runs (m - seamNear e P) : ℤ) = y + d₀ ∧ y + d₀ < runs.sum ∨
      innerSlot runs (m - seamNear e P) = 0 ∧ y + d₀ = runs.sum) ∧
    (innerSlot runs (m + seamNear e P) : ℤ) = y - d₁ := by
  have h := C.order
  obtain ⟨-,-,-,-,h1,h2,h3,-,-⟩ := C
  have g1 := take_le runs (m + seamNear e P)
  have g2 := take_le runs m
  have g3 := take_le runs (m - seamNear e P)
  refine ⟨?_, ?_, ?_⟩
  · rw [innerSlot_eq (by omega)]; omega
  · by_cases h0 : (runs.take (m - seamNear e P)).sum = 0
    · right; exact ⟨innerSlot_zero h0, by omega⟩
    · left; rw [innerSlot_eq (by omega)]; omega
  · rw [innerSlot_eq (by omega)]; omega

end Corners

/-- Both anchor distances of the run. -/
theorem anchors {e : PassageCase} {r P : ℝ} {R : PassageRecord} {T S : SegmentTrace}
    {t u n w : ℕ} {runs : List ℕ} {J : S08.Filling} {a₁ : ℤ}
    (F : Frame e r P R T t u n w runs J a₁) (hf : e.half.forward = false) (hJ : J.1 = runs.sum)
    {s x : ℕ} {y d₀ d₁ : ℤ} (C : Corners e P runs (ringIndex e r R a₁ runs.length) s y d₀ d₁)
    {tail : List S08.RawMove} :
    ((wholeCharge u x J s S tail).anchorDistance T
        (T.label t e.half.coordinate + seamNear e P) true : ℤ) = d₀ - (s - y) ∧
    ((wholeCharge u x J s S tail).anchorDistance T
        (T.label t e.half.coordinate + -(seamNear e P : ℤ)) false : ℤ) = d₁ + (s - y) := by
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8⟩ := C.order
  obtain ⟨-,i2,i3⟩ := C.slots
  have s0 := abs_lt.1 C.s0
  have s1 := abs_lt.1 C.s1
  have c1 := C.near
  have c2 := C.far
  have c3 := C.m1
  have c4 := C.m2
  have hl0 : 0 < innerSlot runs (ringIndex e r R a₁ runs.length + seamNear e P) + 1 := by omega
  constructor
  · rw [distance_eq (slot_at F hf (by omega) (by omega)
      (m' := ringIndex e r R a₁ runs.length - seamNear e P) (by omega) (by omega) (by omega))
      (by rw [hJ]; omega), hJ]
    simp only [ite_true]
    rcases i2 with ⟨i2,i4⟩ | ⟨i2,i4⟩
    · rw [show innerSlot runs (ringIndex e r R a₁ runs.length - seamNear e P) + runs.sum - s =
        (innerSlot runs (ringIndex e r R a₁ runs.length - seamNear e P) - s) + runs.sum by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [i2, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [distance_eq (slot_at F hf (by omega) (by omega)
      (m' := ringIndex e r R a₁ runs.length + seamNear e P) (by omega) (by omega) (by omega))
      (by rw [hJ]; omega), hJ]
    simp only [Bool.false_eq_true, ite_false]
    rw [show s + runs.sum - innerSlot runs (ringIndex e r R a₁ runs.length + seamNear e P) =
        (s - innerSlot runs (ringIndex e r R a₁ runs.length + seamNear e P)) + runs.sum by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

end CriticalFK.P1503
