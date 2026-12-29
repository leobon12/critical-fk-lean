import CriticalFK.P580Protected
import CriticalFK.P587Place

/-! P580: the slots of labels near the followed label in the disk behind its aperture (pp. 181--186).
In a loss aperture slots are labels up to sign; in a ring they are partial sums of the runs. -/
noncomputable section
open scoped Classical BigOperators
namespace CriticalFK.P580
open I01 F14 S19 P587 S20

theorem child_get (w : Word) : ∀ (p u : ℕ) (x : Step), w[u]? = some x → childPerimeter p w u = x.child := by
  induction w with
  | nil => intro p u x h; simp at h
  | cons a w ih =>
    intro p u x h
    cases u with
    | zero => simp at h; subst h; exact child_zero _ _ _
    | succ u => rw [child_succ]; exact ih _ u x (by simpa using h)

theorem child_end (w : Word) : ∀ p : ℕ, childPerimeter p w w.length = endPerimeter p w := by
  induction w with
  | nil => intro p; simp [childPerimeter, children, endPerimeter]
  | cons a w ih => intro p; rw [List.length_cons, child_succ, ih]; rfl

/-- Equal residues. -/
theorem slot_eq {S a b : ℕ} (ha : a < S) (h : (a : ZMod S) = b) : a = b % S := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha] at h

theorem cast_pred {S : ℕ} (hS : 0 < S) (y t : ℕ) : ((y + t*(S-1) : ℕ) : ZMod S) = y - t := by
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hS, ZMod.natCast_self]; push_cast; ring

theorem inner_cast {runs : List ℕ} (hS : 0 < runs.sum) (m : ℕ) :
    innerSlot runs m < runs.sum ∧ ((innerSlot runs m : ℕ) : ZMod runs.sum) = -((runs.take m).sum : ℕ) := by
  refine ⟨Nat.mod_lt _ hS, ?_⟩
  unfold innerSlot
  rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hS).le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]

/-- The slots of `H`, `H+up`, `H-up` in a disk of perimeter `J`. -/
structure Slots (T : SegmentTrace) (u J : ℕ) (H up : ℤ) (y s₁ s₂ : ℕ) : Prop where
  mid : T.apertureSlot u H = some y
  fwd : T.apertureSlot u (H+up) = some ((y+s₁)%J)
  bwd : T.apertureSlot u (H-up) = some ((y+s₂*(J-1))%J)

/-- A list of `J` slots which decreases with the label. -/
theorem line_slots {T : SegmentTrace} {u J : ℕ} {top H : ℤ} {near : ℕ}
    (h : ∀ L : ℤ, H - near ≤ L → L ≤ H + near → T.apertureSlot u L = some (top-L).toNat)
    (h1 : top - J < H - near) (h2 : H + near ≤ top) :
    Slots T u J H (-(near:ℤ)) (top-H).toNat near near := by
  have hJ : 0 < J := by omega
  refine ⟨h H (by omega) (by omega), ?_, ?_⟩
  · rw [h _ (by omega) (by omega)]
    congr 1
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [h _ (by omega) (by omega)]
    congr 1
    refine slot_eq (by omega) ?_
    rw [cast_pred hJ, ← Nat.cast_sub (by omega)]
    congr 1; omega

variable (z : FiniteBalancedSample)

theorem disk_perimeter (u : ℕ) : ((balancedTrace z.code).fillingAt u).1 =
    childPerimeter (balancedTrace z.code).perimeter ((balancedTrace z.code).steps.map Prod.fst) u :=
  trace_child (code_facts z.disk.1 z.disk.2).1 u

/-- The final undetached disk. -/
theorem survivor_slots {H : ℤ} {near : ℕ}
    (h1 : (balancedTrace z.code).floor (balancedTrace z.code).steps.length < H - near)
    (h2 : H + near < (balancedTrace z.code).height (balancedTrace z.code).steps.length) :
    ∃ y, Slots (balancedTrace z.code) (balancedTrace z.code).steps.length
      ((balancedTrace z.code).fillingAt (balancedTrace z.code).steps.length).1 H (-(near:ℤ)) y near near := by
  set T := balancedTrace z.code with hT
  have hv : ValidWord T.perimeter (T.steps.map Prod.fst) := by
    rw [hT, P574.trace_word]; exact run_valid _ _ _ (code_facts z.disk.1 z.disk.2).1
  have hw := width T hv le_rfl
  have hJ : (T.fillingAt T.steps.length).1 = endPerimeter T.perimeter (T.steps.map Prod.fst) := by
    rw [disk_perimeter z, ← hT]
    conv_lhs => rw [← List.length_map (f := Prod.fst) (as := T.steps)]
    exact child_end _ _
  have ht : (T.steps.map Prod.fst).take T.steps.length = T.steps.map Prod.fst :=
    List.take_of_length_le (by simp)
  rw [ht, ← hJ] at hw
  have hg : T.steps[T.steps.length]? = none := List.getElem?_eq_none le_rfl
  refine ⟨_, line_slots (top := T.height T.steps.length + 1) (fun L h3 h4 => ?_) (by omega) (by omega)⟩
  unfold SegmentTrace.apertureSlot
  rw [hg]
  have h5 : T.floor T.steps.length < L := by omega
  have hL : L ≤ T.height T.steps.length := by omega
  simp only [Option.map_none, h5, hL, and_self, ite_true]
  congr 2; ring

theorem step_values (T : SegmentTrace) {u : ℕ} {x : Step} (h : T.steps[u]?.map Prod.fst = some x) :
    T.height (u+1) = T.height u + part x 0 ∧ T.floor (u+1) = T.floor u - part x 1 := by
  have h0 := trace_path_succ T h 0
  have h1 := trace_path_succ T h 1
  unfold SegmentTrace.height SegmentTrace.floor
  rw [h0, h1]
  exact ⟨rfl, by ring⟩

section Step
variable {T : SegmentTrace} {u : ℕ} {x : Step} (hx : T.steps[u]?.map Prod.fst = some x) {H : ℤ}
  {near : ℕ} {B : ℝ} (hB : (near:ℝ) + 2 ≤ B)
  (h0 : B < |((T.height u - H : ℤ) : ℝ)| ∧ B < |((H - T.floor u : ℤ) : ℝ)|)
  (h1 : B < |((T.height (u+1) - H : ℤ) : ℝ)| ∧ B < |((H - T.floor (u+1) : ℤ) : ℝ)|)
include hx hB h0 h1

omit hx in
theorem far_int : ((near:ℤ) + 2 < |T.height u - H| ∧ (near:ℤ) + 2 < |H - T.floor u|) ∧
    ((near:ℤ) + 2 < |T.height (u+1) - H| ∧ (near:ℤ) + 2 < |H - T.floor (u+1)|) := by
  have key : ∀ k : ℤ, B < |(k:ℝ)| → (near:ℤ)+2 < |k| := by
    intro k hk
    have := hB.trans_lt hk
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  exact ⟨⟨key _ h0.1,key _ h0.2⟩,key _ h1.1,key _ h1.2⟩

/-- A detached disk. -/
theorem loss_slots (hi : T.Inside H u) (ho : ¬ T.Inside H (u+1)) :
    ∃ y, Slots T u x.child H (-(near:ℤ)) y near near := by
  obtain ⟨⟨a1,a2⟩,a3,a4⟩ := far_int hB h0 h1
  obtain ⟨b1,b2⟩ := step_values T hx
  obtain ⟨i1,i2⟩ := hi
  rw [b1] at a3
  rw [b2] at a4
  unfold SegmentTrace.Inside at ho
  rw [b1, b2, not_and_or, not_lt, not_lt] at ho
  rw [abs_of_pos (by omega)] at a1 a2
  rcases x with ⟨side,j⟩ | ⟨side,runs⟩ <;> cases side <;>
    simp only [part, S08.forgetStep, Step.side, Step.increment, Step.child, Fin.isValue, ite_true, ite_false,
      one_ne_zero, reduceCtorEq, sub_zero, add_zero] at ho a3 a4 ⊢
  · have hg : T.height u + (-(j:ℤ)-2) ≤ H := by omega
    rw [abs_of_nonpos (by omega)] at a3
    refine ⟨_, line_slots (top := T.height u) (fun L h3 h4 => ?_) (by omega) (by omega)⟩
    unfold SegmentTrace.apertureSlot
    rw [hx]
    have h5 : T.height u - j < L := by omega
    have h6 : L ≤ T.height u := by omega
    simp only [h5, h6, and_self, ite_true]
  · have hg : H ≤ T.floor u - (-(j:ℤ)-2) := by omega
    rw [abs_of_nonpos (by omega)] at a4
    refine ⟨_, line_slots (top := T.floor u + j) (fun L h3 h4 => ?_) (by omega) (by omega)⟩
    unfold SegmentTrace.apertureSlot
    rw [hx]
    have h5 : T.floor u < L := by omega
    have h6 : L ≤ T.floor u + j := by omega
    simp only [h5, h6, and_self, ite_true]
  · exfalso; omega
  · exfalso; omega

end Step

/-- Three corners of a ring. -/
theorem ring_line {T : SegmentTrace} {u : ℕ} {H : ℤ} {near m : ℕ} {l : List ℕ} (hS : 0 < l.sum)
    (h : ∀ i : ℤ, |i| ≤ near → T.apertureSlot u (H+i) = some (innerSlot l (m-i).toNat))
    (hm : near ≤ m) : Slots T u l.sum H near (innerSlot l m)
      ((l.take m).sum - (l.take (m-near)).sum) ((l.take (m+near)).sum - (l.take m).sum) := by
  have hmono : Monotone fun i => (l.take i).sum := fun a b hab => (List.take_sublist_take_left hab).sum_le_sum
    (fun _ _ => Nat.zero_le _)
  have h1 : (l.take (m-near)).sum ≤ (l.take m).sum := hmono (by omega)
  have h2 : (l.take m).sum ≤ (l.take (m+near)).sum := hmono (by omega)
  refine ⟨by simpa using h 0 (by simp), ?_, ?_⟩
  · rw [h _ (by simp), show ((m:ℤ)-near).toNat = m - near by omega]
    congr 1
    refine slot_eq (inner_cast hS _).1 ?_
    rw [Nat.cast_add, (inner_cast hS _).2, (inner_cast hS _).2, Nat.cast_sub h1]; ring
  · rw [sub_eq_add_neg, h _ (by simp), show ((m:ℤ)- -(near:ℤ)).toNat = m + near by omega]
    congr 1
    refine slot_eq (inner_cast hS _).1 ?_
    rw [cast_pred hS, (inner_cast hS _).2, (inner_cast hS _).2, Nat.cast_sub h2]; ring

/-- The corner with label `H` of a ring and the runs around it. -/
theorem ring_slots {T : SegmentTrace} {u : ℕ} {x : Step} (hx : T.steps[u]?.map Prod.fst = some x) {H : ℤ}
    {near : ℕ} {B : ℝ} (hB : (near:ℝ) + 2 ≤ B)
    (h0 : B < |((T.height u - H : ℤ) : ℝ)| ∧ B < |((H - T.floor u : ℤ) : ℝ)|)
    (h1 : B < |((T.height (u+1) - H : ℤ) : ℝ)| ∧ B < |((H - T.floor (u+1) : ℤ) : ℝ)|)
    (hi : ¬ T.Inside H u) (ho : T.Inside H (u+1)) :
    ∃ (side : Side) (runs l : List ℕ) (m : ℕ), x = .face side runs ∧ (l = runs ∨ l = runs.reverse) ∧
      T.seam u H = (l,m) ∧ B < m ∧ B + m < l.length ∧
      (0 < l.sum → Slots T u x.child H near (innerSlot l m)
        ((l.take m).sum - (l.take (m-near)).sum) ((l.take (m+near)).sum - (l.take m).sum)) := by
  obtain ⟨⟨a1,a2⟩,a3,a4⟩ := far_int hB h0 h1
  obtain ⟨b1,b2⟩ := step_values T hx
  obtain ⟨i1,i2⟩ := ho
  rw [b1] at a3 h1 i2
  rw [b2] at a4 h1 i1
  unfold SegmentTrace.Inside at hi
  rw [not_and_or, not_lt, not_lt] at hi
  rcases x with ⟨side,j⟩ | ⟨side,runs⟩ <;> cases side <;>
    simp only [part, S08.forgetStep, Step.side, Step.increment, Step.child, Fin.isValue, ite_true, ite_false,
      one_ne_zero, reduceCtorEq, sub_zero, add_zero] at i1 i2 a3 a4 h1 ⊢
  · exfalso; omega
  · exfalso; omega
  · have hg : T.height u ≤ H := by omega
    have hr1 := h0.1
    have hr2 := h1.1
    rw [abs_of_nonpos (by exact_mod_cast (by omega : T.height u - H ≤ 0))] at hr1
    rw [abs_of_pos (by exact_mod_cast (by omega : 0 < T.height u + ((runs.length:ℤ)-2) - H))] at hr2
    rw [abs_of_nonpos (by omega)] at a1
    rw [abs_of_pos (by omega)] at a3
    obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ T.height u + runs.length - 1 - H by omega)
    have hm' : (T.height u : ℝ) + runs.length - 1 - H = m := by exact_mod_cast hm
    refine ⟨.left, runs, runs, m, rfl, Or.inl rfl, ?_, ?_, ?_, fun hS => ?_⟩
    · unfold SegmentTrace.seam
      rw [hx]
      simp only [hm, Int.toNat_natCast]
    · push_cast at hr2; linarith
    · push_cast at hr1; linarith
    · refine ring_line hS (fun i hi' => ?_) (by omega)
      obtain ⟨g1,g2⟩ := abs_le.1 hi'
      unfold SegmentTrace.apertureSlot
      rw [hx]
      have h5 : 1 ≤ T.height u + runs.length - 1 - (H+i) := by omega
      have h6 : T.height u + runs.length - 1 - (H+i) < runs.length := by omega
      simp only [hS, h5, h6, and_self, ite_true]
      congr 3; omega
  · have hg : H ≤ T.floor u := by omega
    have hr1 := h0.2
    have hr2 := h1.2
    rw [abs_of_nonpos (by exact_mod_cast (by omega : H - T.floor u ≤ 0))] at hr1
    rw [abs_of_pos (by exact_mod_cast (by omega : 0 < H - (T.floor u - ((runs.length:ℤ)-2))))] at hr2
    rw [abs_of_nonpos (by omega)] at a2
    rw [abs_of_pos (by omega)] at a4
    obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ T.floor u - H by omega)
    have hm' : (T.floor u : ℝ) - H = m := by exact_mod_cast hm
    refine ⟨.right, runs, runs.reverse, m, rfl, Or.inr rfl, ?_, ?_, ?_, fun hS => ?_⟩
    · unfold SegmentTrace.seam
      rw [hx]
      simp only [hm, Int.toNat_natCast]
    · push_cast at hr1; linarith
    · rw [List.length_reverse]; push_cast at hr2; linarith
    · have hS' : runs.reverse.sum = runs.sum := List.sum_reverse _
      rw [← hS']
      refine ring_line hS (fun i hi' => ?_) (by omega)
      obtain ⟨g1,g2⟩ := abs_le.1 hi'
      rw [hS'] at hS
      unfold SegmentTrace.apertureSlot
      rw [hx]
      have h5 : 0 ≤ T.floor u - (H+i) := by omega
      have h6 : T.floor u - (H+i) + 1 < runs.length := by omega
      simp only [hS, h5, h6, and_self, ite_true]
      congr 3; omega

end CriticalFK.P580
