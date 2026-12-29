import CriticalFK.P1854Facts
import CriticalFK.P660Fill
import CriticalFK.P661Nodes
import CriticalFK.P914Cells

/-! P1947: one fan which reads a germ and a tape: rim, size, sign, chart, disk and slots at every address are those of `P1854.gift`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1947
open S48 P1854

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- What is used of one sample z of the fan, which reads the seed ζ. -/
structure SideOK (Φ : FanSpace T Z) (z : Z) (ζ : Seed) : Prop where
  start : Φ.start = none
  marks : Φ.marks z = ζ.2.1
  node : ∀ a, T.step (Φ.node z a) = P650.step (smp ζ.1 ζ.2 a)
  good : ∀ a, P660.GoodStep T (Φ.node z a)
  onto : P660.Onto Φ z
  aims : P660.Aims Φ z

theorem sideOK_ae [StandardBorelSpace Ω] [StandardBorelSpace Z] {Φ : FanSpace T Z} {ζ : Z → Seed} (w : IsWorld Φ ζ) :
    ∀ᵐ z ∂Φ.law, SideOK Φ z (ζ z) := by
  have h := w.fan
  filter_upwards [w.marks, w.node, P660.fan_good h, P660.onto_ae h, h.2.2.2.2.2.2.2.2.1] with z a1 a2 a3 a4 a5
  exact ⟨w.start, a1, a2, a3, a4, a5⟩

section one
variable {Φ : FanSpace T Z} {z : Z} {ζ : Seed} (h : SideOK Φ z ζ)
include h

theorem path_eq (a : List ℕ) : Φ.path z a = P650.path (smp ζ.1 ζ.2 a) := congrArg StepData.path (h.node a)
theorem map_eq (a : List ℕ) (n : ℕ) : T.map (Φ.node z a) n = (P650.step (smp ζ.1 ζ.2 a)).map n :=
  congrArg (fun s : StepData => s.map n) (h.node a)

theorem rim_eq (a : List ℕ) : Φ.rim z a = (gift ζ.1 ζ.2 a).rim := by
  induction a using List.reverseRecOn with
  | nil => rw [gift_nil]; show startRim Φ.start = _; rw [h.start]; rfl
  | append_singleton a i ih => rw [P660.rim_snoc, gift_snoc, ih, path_eq h]; rfl

theorem size_eq (a : List ℕ) : Φ.size z a = (gift ζ.1 ζ.2 a).size := by
  have key : ∀ (i : ℕ) (a b : List ℕ), Φ.sizeFrom z b (a ++ [i]) =
      Φ.sizeFrom z b a * S07.jumpSize (Φ.path z (b ++ a)) (bySize (Φ.path z (b ++ a)) i) := by
    intro i a
    induction a with
    | nil => intro b; simp [FanSpace.sizeFrom]
    | cons k a ih => intro b; simp only [List.cons_append, FanSpace.sizeFrom, ih, List.append_assoc, List.nil_append, mul_assoc]
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a i ih =>
    show Φ.sizeFrom z [] (a ++ [i]) = _
    rw [key, gift_snoc, List.nil_append, path_eq h]
    exact congrArg (· * _) ih

theorem view_eq (a : List ℕ) : Φ.view z a = (gift ζ.1 ζ.2 a).view := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a i ih =>
    show Φ.viewFrom z [] (a ++ [i]) = _
    rw [P914.view_append, gift_snoc, List.nil_append]
    show Φ.view z a ∘ (T.map (Φ.node z a) (bySize (Φ.path z a) i) ∘ id) = _
    rw [ih, path_eq h, map_eq h]; rfl

theorem positive_eq (a : List ℕ) : Φ.positive z a = (gift ζ.1 ζ.2 a).plus := by
  induction a using List.reverseRecOn with
  | nil => show Φ.start.isNone = true; rw [h.start]; rfl
  | append_singleton a i _ =>
    rw [gift_snoc]
    unfold FanSpace.positive
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat, path_eq h]
    rfl

theorem fresh_iff (a : List ℕ) : Φ.Fresh z a ↔ Born ζ.1 ζ.2 a := by
  unfold FanSpace.Fresh P1854.Born
  rw [rim_eq h]
  exact ⟨fun k => k.1, fun k => ⟨k, fun _ => h.start⟩⟩

theorem disk_area (a : List ℕ) : (T.disk (Φ.node z a)).area = ((gift ζ.1 ζ.2 a).disk.1.2.1 : Measure ℂ) := by
  have e : T.disk (Φ.node z a) = (P650.step (smp ζ.1 ζ.2 a)).disk := congrArg StepData.disk (h.node a)
  rw [e]
  show ((((gift ζ.1 ζ.2 a).start ζ.2.1 a)).1.2.1 : Measure ℂ) = _
  unfold Gift.start
  split_ifs <;> rfl

/-- The state of the ray at its end. -/
theorem state (a : List ℕ) : P660.State Φ a (P660.scriptOf Φ a z) z a.length :=
  P660.state (fun w hw => absurd (h.start.symm.trans hw) (by simp)) le_rfl (fun _ _ => h.good _) h.aims _ le_rfl

/-- The rim at a birth is whole. -/
theorem rim_whole {a : List ℕ} (hf : (Φ.rim z a).birth = a) : Φ.rim z a = Rim.whole a := by
  induction a using List.reverseRecOn with
  | nil => show startRim Φ.start = _; rw [h.start]; rfl
  | append_singleton a i _ =>
    have hb := (state h a).birth
    rw [List.take_length] at hb
    rw [P660.rim_snoc] at hf ⊢
    unfold Rim.child at hf ⊢
    split
    · rfl
    · rename_i j hj
      rw [hj] at hf
      simp only at hf
      split_ifs at hf ⊢ with h1
      · rfl
      · unfold Rim.pass at hf ⊢
        dsimp only at hf ⊢
        split_ifs at hf ⊢ with h2
        · exfalso
          have := congrArg List.length (show (Φ.rim z a).birth = a ++ [i] from hf)
          simp at this; omega
        · rfl

theorem own_mem (a : List ℕ) {u : ℝ} (hu : u ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi) : (Φ.rim z a).own u ∈ Ioo (0 : ℝ) 1 := by
  have := (state h a).inside
  rw [List.take_length] at this
  exact this u hu

theorem entry_eq (a : List ℕ) (j : ℕ) : P661.entryAt Φ z a j = ζ.2.1 (gift ζ.1 ζ.2 a).rim.birth (j + 1) := by
  unfold P661.entryAt; rw [h.marks, rim_eq h]

/-- **The slot j**: empty off the rim, else the place turned by the source number. -/
theorem slot_eq (a : List ℕ) (j : ℕ) : P661.slotOf Φ z a j =
    if (gift ζ.1 ζ.2 a).Left ζ.2.1 j then
      some (Int.fract ((if Born ζ.1 ζ.2 a then ζ.2.1 a 0 else 0) + (gift ζ.1 ζ.2 a).place ζ.2.1 j)) else none := by
  have e : P661.entryAt Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi ↔ (gift ζ.1 ζ.2 a).Left ζ.2.1 j := by
    rw [entry_eq h, rim_eq h]; rfl
  have ep : (Φ.rim z a).own (P661.entryAt Φ z a j) = (gift ζ.1 ζ.2 a).place ζ.2.1 j := by rw [entry_eq h, rim_eq h]; rfl
  unfold P661.slotOf
  by_cases hl : (gift ζ.1 ζ.2 a).Left ζ.2.1 j
  · rw [ite_eq_left (e.2 hl), ite_eq_left hl]
    unfold P661.placeAt
    by_cases hf : Φ.Fresh z a
    · rw [ite_eq_left hf, ite_eq_left ((fresh_iff h a).1 hf), ← ep, rim_whole h hf.1, P660.whole_own, h.marks, add_comm]
    · rw [ite_eq_right hf, ite_eq_right fun k => hf ((fresh_iff h a).2 k), zero_add, ← ep]
      have := own_mem h a (e.2 hl)
      rw [Int.fract_eq_self.2 ⟨this.1.le, this.2⟩]
  · rw [ite_eq_right fun k => hl (e.1 k), ite_eq_right hl]

/-- Direction bit below the root. -/
theorem right_eq (a : List ℕ) (i : ℕ) : Φ.rightward z (a ++ [i]) =
    match S07.jumpEnumeration (P650.path (smp ζ.1 ζ.2 a)) (bySize (P650.path (smp ζ.1 ζ.2 a)) i) with
    | none => false
    | some j => decide (0 < S07.sideJump (P650.path (smp ζ.1 ζ.2 a)) j.2 j.1 ∧ j.2 = .right) := by
  unfold FanSpace.rightward
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat, path_eq h]
  rfl

theorem view_maps (a : List ℕ) : MapsTo (Φ.view z a) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := P914.view_maps h.good a []

end one

/-- The order bit is the comparison of the labels. -/
theorem order_label {o o' : Option ℝ} (h : ∀ x, o = some x → x < 1) (h' : ∀ x, o' = some x → x < 1) :
    P661.orderOf o o' = if o.getD 1 ≤ o'.getD 1 then 0 else 1 := by
  rcases o with _ | x <;> rcases o' with _ | y
  · simp [P661.orderOf]
  · simp [P661.orderOf, h' y rfl]
  · simp [P661.orderOf, (h x rfl).le]
  · simp [P661.orderOf]

end CriticalFK.P1947
