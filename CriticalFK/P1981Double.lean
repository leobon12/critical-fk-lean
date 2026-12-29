import CriticalFK.P1981Cut
import CriticalFK.P1647Use

/-! P1981. The two interfaces of a disk which is kept whole, read off its rim; and the consumer which reads its first slot twice: a disk without a target. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1981
open I01 S08 P965 P1647

/-- The left interface is the rim up to the target. -/
theorem frame_left {B : List ℕ} {T : ℕ} (h0 : 0 < T) (hT : T < B.length) :
    (frameAt B 0 T).active :: (frameAt B 0 T).left.reverse ++ [(frameAt B 0 T).target] = B.take (T + 1) := by
  have e1 : T % B.length = T := Nat.mod_eq_of_lt hT
  have e2 : (0 + B.length - T) % B.length = B.length - T := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  have e3 : B.rotate T = B.drop T ++ B.take T := List.rotate_eq_drop_append_take hT.le
  have a1 : (B.drop T ++ B.take T)[B.length - T]? = B[0]? := by
    rw [List.getElem?_append_right (by simp), List.length_drop, Nat.sub_self, List.getElem?_take_of_lt h0]
  have a2 : (B.drop T ++ B.take T)[0]? = B[T]? := by
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_drop, Nat.add_zero]
  have a3 : (B.drop T ++ B.take T).drop (B.length - T + 1) = (B.take T).drop 1 := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by simp), List.length_drop, List.nil_append]; congr 1; omega
  simp only [frameAt, e1, e2, e3, a1, a2, a3, List.reverse_reverse]
  rw [List.take_add_one, List.getElem?_eq_getElem hT, List.getElem?_eq_getElem (by omega : 0 < B.length)]
  simp only [Option.getD_some, Option.toList_some]
  refine congrArg (· ++ [B[T]]) ?_
  have : B.take T = B[0] :: (B.take T).drop 1 := by
    conv_lhs => rw [← List.drop_zero (l := B.take T), List.drop_eq_getElem_cons (by simp; omega)]
    simp
  exact this.symm

/-- The right interface: the first slot, and the rim after the target from the end. -/
theorem frame_right {B : List ℕ} {T : ℕ} (h0 : 0 < T) (hT : T < B.length) (v b : ℕ) : (v, b) ∈ sideLabels (frameAt B 0 T) .right ↔
    (∃ k, T < k ∧ B[k]? = some v ∧ b + k = B.length) ∨ (B[0]? = some v ∧ b = 0) := by
  have e1 : T % B.length = T := Nat.mod_eq_of_lt hT
  have e2 : (0 + B.length - T) % B.length = B.length - T := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  have e3 : B.rotate T = B.drop T ++ B.take T := List.rotate_eq_drop_append_take hT.le
  have a1 : (B.drop T ++ B.take T)[B.length - T]? = B[0]? := by
    rw [List.getElem?_append_right (by simp), List.length_drop, Nat.sub_self, List.getElem?_take_of_lt h0]
  have a3 : ((B.drop T ++ B.take T).take (B.length - T)).drop 1 = B.drop (T + 1) := by
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), List.drop_drop]
  rw [mem_sideLabels]
  simp only [SlotFrame.sideList, frameAt, e1, e2, e3, a1, a3, List.getElem?_drop, List.length_drop,
    List.getElem?_eq_getElem (by omega : 0 < B.length), Option.getD_some, Option.some.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨h, h1, h2⟩)
    · exact .inr ⟨rfl, rfl⟩
    · have := (List.getElem?_eq_some_iff.1 h2).1
      exact .inl ⟨_, by omega, h2, by omega⟩
  · rintro (⟨k, h1, h2, h3⟩ | ⟨rfl, rfl⟩)
    · have := (List.getElem?_eq_some_iff.1 h2).1
      obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h1)
      exact .inr ⟨h, by omega, h2⟩
    · exact .inl ⟨rfl, rfl⟩

/-- Without a target the left interface is the rim with its first slot again at the end, and the right one is the first slot. -/
theorem frame_zero {B : List ℕ} {v : ℕ} (h : B[0]? = some v) :
    (frameAt B 0 0).active :: (frameAt B 0 0).left.reverse ++ [(frameAt B 0 0).target] = B ++ [v] ∧ sideLabels (frameAt B 0 0) .right = [(v, 0)] := by
  obtain ⟨B', rfl⟩ : ∃ B', B = v :: B' := by
    cases B with
    | nil => simp at h
    | cons a l => exact ⟨l, by rw [Option.some.inj h]⟩
  simp [frameAt, sideLabels, SlotFrame.sideList]

variable {S T T' : ℕ → List (ℕ × ℕ)}

theorem values_congr {s t t' : List (ℕ × ℕ)} (h : ∀ a ∈ s, (t.filter fun b => b.1 = a.1) = t'.filter fun b => b.1 = a.1) (r : Bool) :
    transportValues s t r = transportValues s t' r := by
  unfold transportValues
  refine congrArg List.dedup ?_
  induction s with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [ih fun a ha => h a (List.mem_cons_of_mem _ ha), h a List.mem_cons_self]

theorem Settled.congr' (h : Settled S T') (e : ∀ᶠ j in atTop, ∀ r, transportValues (S j) (T j) r = transportValues (S j) (T' j) r) : Settled S T := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_⟩
  filter_upwards [ha, e] with j h1 h2
  rw [← h1]
  simp only [transportReversed, transportSignature, h2]

/-- One label of the source, which the consumer has twice. -/
theorem double_values {s : List (ℕ × ℕ)} (hs : s.Pairwise fun a b => a.2 < b.2) (h1 : One s) {B : List ℕ} (hB : B.Nodup) {v y : ℕ}
    (hv : B[0]? = some v) (hy : (v, y) ∈ s) (ho : ∀ w ∈ Lb s, w ∈ B → w = v) (r : Bool) :
    transportValues s (B ++ [v]).zipIdx r = [(0 : ℤ) - (if r then -1 else 1) * y, (B.length : ℤ) - (if r then -1 else 1) * y] := by
  obtain ⟨B', rfl⟩ : ∃ B', B = v :: B' := by
    cases B with
    | nil => simp at hv
    | cons a l => exact ⟨l, by rw [Option.some.inj hv]⟩
  have hnv := (List.nodup_cons.1 hB).1
  have f1 : ((v :: B' ++ [v]).zipIdx.filter fun b => b.1 = v) = [(v, 0), (v, (v :: B').length)] := by
    rw [List.cons_append, List.zipIdx_cons, List.zipIdx_append, List.filter_cons_of_pos (by simp), List.filter_append,
      List.filter_eq_nil_iff.2, List.nil_append]
    · simp [add_comm]
    · rintro ⟨w, b⟩ hw
      have : w ∈ (B'.zipIdx (0 + 1)).map Prod.fst := List.mem_map.2 ⟨_, hw, rfl⟩
      rw [List.zipIdx_map_fst] at this
      simp only [decide_eq_true_eq]
      rintro rfl; exact hnv this
  have f2 : ∀ a ∈ s, a.1 ≠ v → ((v :: B' ++ [v]).zipIdx.filter fun b => b.1 = a.1) = [] := by
    intro a ha hne
    refine List.filter_eq_nil_iff.2 ?_
    rintro ⟨w, b⟩ hw
    simp only [decide_eq_true_eq]
    rintro rfl
    have := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hw)
    refine hne (ho _ (List.mem_map.2 ⟨a, ha, rfl⟩) ?_)
    rcases List.mem_append.1 this with h | h
    · exact h
    · rw [List.mem_singleton.1 h]; exact List.mem_cons_self
  obtain ⟨l, l', rfl⟩ := List.append_of_mem hy
  have g : ∀ a ∈ l ++ l', a.1 ≠ v := by
    rintro ⟨w, b⟩ ha rfl
    have k : (w, b) ∈ l ++ (w, y) :: l' := by
      rcases List.mem_append.1 ha with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    obtain rfl := h1 _ _ _ k hy
    obtain ⟨-, h2, h3⟩ := List.pairwise_append.1 hs
    rcases List.mem_append.1 ha with h | h
    · exact lt_irrefl _ (h3 _ h _ List.mem_cons_self)
    · exact lt_irrefl _ ((List.pairwise_cons.1 h2).1 _ h)
  have z : ∀ m : List (ℕ × ℕ), (∀ a ∈ m, a ∈ l ++ (v, y) :: l') → (∀ a ∈ m, a.1 ≠ v) →
      (m.flatMap fun a => ((v :: B' ++ [v]).zipIdx.filter fun b => b.1 = a.1).map fun b => (b.2 : ℤ) - (if r then -1 else 1) * (a.2 : ℤ)) = [] := by
    intro m h h'
    refine List.flatMap_eq_nil_iff.2 fun a ha => ?_
    rw [f2 a (h a ha) (h' a ha)]; rfl
  unfold transportValues
  rw [List.flatMap_append, List.flatMap_cons, z l (fun a ha => List.mem_append_left _ ha) (fun a ha => g a (List.mem_append_left _ ha)),
    z l' (fun a ha => List.mem_append_right _ (List.mem_cons_of_mem _ ha)) (fun a ha => g a (List.mem_append_right _ ha)), f1, List.nil_append, List.append_nil]
  refine (List.Nodup.dedup ?_).trans ?_
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true, List.length_cons]
    push_cast; omega
  · simp

theorem double_fixed {y p : ℕ → ℤ} (h1 : Sharp fun j => -y j) (h2 : Sharp fun j => p j - y j)
    (e : ∀ᶠ j in atTop, 0 < p j ∧ ∀ r, transportValues (S j) (T j) r = [(0 : ℤ) - (if r then -1 else 1) * y j, p j - (if r then -1 else 1) * y j]) : Settled S T := by
  obtain ⟨a, ha⟩ := sharp_sign h1
  obtain ⟨b, hb⟩ := sharp_sign h2
  refine ⟨(false, [(0, a), (1, b)]), ?_⟩
  filter_upwards [ha, hb, e] with j k1 k2 ⟨k3, k4⟩
  have k5 : transportReversed (S j) (T j) = false := by simp [transportReversed, k4]
  rw [k5]
  refine Prod.ext rfl ?_
  simp only [transportSignature, k4, Bool.false_eq_true, ite_false, one_mul, zero_sub, List.map_cons, List.map_nil]
  have q1 : decide (-y j < -y j) = false := by simp
  have q2 : decide (p j - y j < -y j) = false := by simp; omega
  have q3 : decide (-y j < p j - y j) = true := by simp; omega
  have q4 : decide (p j - y j < p j - y j) = false := by simp
  simp only [List.filter_cons, q1, q2, q3, q4, List.filter_nil, Bool.false_eq_true, ite_false, ite_true, List.length_nil, List.length_cons]
  rw [← k1, ← k2]

variable {K : (ℕ → ℤ) → Prop} {τ : ℤ} {R : ℕ → ℤ → ℤ → Prop}

/-- Whether there is a label at the first place settles; and its number is a reading. -/
theorem first_place (C : Cls K) (hR : Arcs3 K τ R) : (∃ y, K y ∧ ∀ᶠ j in atTop, R j 0 (y j)) ∨ ∀ᶠ j in atTop, ∀ d, ¬ R j 0 d := by
  obtain ⟨L, h1, h2⟩ := hR
  by_cases h : ∃ a ∈ L, ∀ᶠ j in atTop, a.1 j ≤ 0 ∧ 0 < a.2.1 j
  · obtain ⟨a, ha, h3⟩ := h
    refine .inl ⟨a.2.2, (h1 a ha).2.2, ?_⟩
    filter_upwards [h2, h3] with j h2 h3
    exact (h2 _ _).2 ⟨a, ha, h3.1, h3.2, by simp⟩
  · refine .inr ?_
    have k : ∀ a ∈ L, ∀ᶠ j in atTop, ¬ (a.1 j ≤ 0 ∧ 0 < a.2.1 j) := by
      intro a ha
      obtain ⟨q1, q2, -⟩ := h1 a ha
      rcases C.le q1 (C.const 0) with r1 | r1
      · rcases C.le q2 (C.const 0) with r2 | r2
        · exact r2.mono fun j hj h => by omega
        · exact (h ⟨a, ha, r1.and r2⟩).elim
      · exact r1.mono fun j hj h => by omega
    filter_upwards [h2, (eventually_all_finite L.finite_toSet).2 k] with j h2 h3 d h4
    obtain ⟨a, ha, h5, h6, -⟩ := (h2 _ _).1 h4
    exact h3 a ha ⟨h5, h6⟩

end CriticalFK.P1981
