import CriticalFK.P502Plan

/-! P896: exact cuts of coded primal walks. The drawing of `w.part a b` is the
drawing of `w` precomposed with the affine map `t ↦ (a + t (b-a)) / length w`. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P896
open I01 P502

theorem part_length (w : WalkCode) {a b : ℕ} (hb : b ≤ w.steps.length) :
    (w.part a b).steps.length = b - a := by
  simp only [WalkCode.part, List.length_take, List.length_drop]
  omega

theorem at_lt (w : WalkCode) {i : ℕ} (hi : i < w.steps.length) :
    w.at i = w.steps[i] := by
  simp [WalkCode.at, hi]

theorem at_ge (w : WalkCode) {i : ℕ} (hi : w.steps.length ≤ i) :
    w.at i = ((w.steps.getLast?).map flipCode |>.getD w.start) := by
  simp [WalkCode.at, hi]

theorem at_length (w : WalkCode) (h : 0 < w.steps.length) :
    w.at w.steps.length = flipCode (w.at (w.steps.length - 1)) := by
  rw [at_ge w le_rfl, at_lt w (by omega), List.getLast?_eq_getElem?,
    List.getElem?_eq_getElem (by omega)]
  rfl

theorem at_empty (w : WalkCode) (h : w.steps.length = 0) (i : ℕ) : w.at i = w.start := by
  have : w.steps = [] := List.length_eq_zero_iff.mp h
  simp [WalkCode.at, this]

theorem part_at (w : WalkCode) {a b i : ℕ} (hb : b ≤ w.steps.length) (hi : i < b - a) :
    (w.part a b).at i = w.at (a + i) := by
  rw [at_lt _ (by rwa [part_length w hb]), at_lt _ (by omega)]
  simp [WalkCode.part]

/-- The vertex class of a dart code. -/
abbrev cls {k : ℕ} (x : FiniteSample k) (d : DartCode) :=
  (ST1.vertexGraph (ST1.representative x.1.1).1.val).connectedComponentMk (dartOf k d)

theorem at_bound {k : ℕ} {x : FiniteSample k} {w : WalkCode} (hw : w.Valid x) (i : ℕ) :
    (w.at i).1 < k + 1 := by
  by_cases hi : i < w.steps.length
  · rw [at_lt w hi]
    exact hw.2.1 _ (List.getElem_mem hi)
  · rw [at_ge w (not_lt.mp hi)]
    cases h : w.steps.getLast? with
    | none => exact hw.1
    | some d => exact hw.2.1 d (List.mem_of_getLast? h)

theorem part_cls {k : ℕ} {x : FiniteSample k} {w : WalkCode} (hw : w.Valid x) {a b i : ℕ}
    (hab : a ≤ b) (hb : b ≤ w.steps.length) (hi : i ≤ b - a) :
    cls x ((w.part a b).at i) = cls x (w.at (a + i)) := by
  rcases hi.lt_or_eq with hi | hi
  · rw [part_at w hb hi]
  · subst hi
    have hl := part_length w (a := a) hb
    rcases Nat.eq_zero_or_pos (b - a) with h0 | h0
    · rw [at_empty _ (hl.trans h0), h0]
      rfl
    · have h := at_length (w.part a b) (by omega)
      rw [hl, part_at w hb (i := b - a - 1) (by omega)] at h
      rw [h]
      have h2 := hw.2.2.2 (a + (b - a - 1)) (by omega)
      rwa [show a + (b - a - 1) + 1 = a + (b - a) by omega] at h2

theorem part_valid {k : ℕ} {x : FiniteSample k} {w : WalkCode} (hw : w.Valid x) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ w.steps.length) : (w.part a b).Valid x := by
  refine ⟨at_bound hw a, ?_, ?_, ?_⟩
  · intro d hd
    exact hw.2.1 d (List.mem_of_mem_drop (List.mem_of_mem_take hd))
  · exact (part_cls hw hab hb (Nat.zero_le _)).symm
  · intro i hi
    rw [part_length w hb] at hi
    rw [part_at w hb hi]
    exact (hw.2.2.2 (a + i) (by omega)).trans (part_cls hw hab hb (i := i + 1) hi).symm

theorem liftVertex_congr {k : ℕ} (x : FiniteSample k) {d e : DartCode}
    (h : cls x d = cls x e) : liftVertex x.1.1 d = liftVertex x.1.1 e :=
  congrArg (ST1.vertexPoint (ST1.representative x.1.1).1.val) h

theorem liftWalk_empty {k : ℕ} (c : ST1.F (ST4.size k)) (w : WalkCode)
    (h : w.steps.length = 0) (t : ℝ) : liftWalk c w t = liftVertex c w.start := by
  have : w.steps = [] := List.length_eq_zero_iff.mp h
  simp [liftWalk, this]

/-- On its `i`-th interval a walk is its `i`-th edge, both endpoints included. -/
theorem liftWalk_edge {k : ℕ} {x : FiniteSample k} {w : WalkCode} (hw : w.Valid x) {i : ℕ}
    (hi : i < w.steps.length) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    liftWalk x.1.1 w ((i + s) / w.steps.length) = liftEdge x.1.1 (w.at i) s := by
  have hN : (0:ℝ) < w.steps.length := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have hne : w.steps.isEmpty = false := by
    cases h : w.steps with
    | nil => simp [h] at hi
    | cons => rfl
  have hiN : (i:ℝ) + 1 ≤ w.steps.length := by exact_mod_cast hi
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  simp only [liftWalk, hne, Bool.false_eq_true, ite_false, div_mul_cancel₀ _ hN.ne',
    one_le_div hN]
  split_ifs with hz hu
  · have hle : (i:ℝ) + s ≤ 0 := by
      by_contra h
      exact absurd hz (not_le.mpr (div_pos (not_le.mp h) hN))
    have hs : s = 0 := by linarith
    have hi' : i = 0 := by exact_mod_cast (show (i:ℝ) = 0 by linarith)
    rw [hs, hi']
  · have hs : s = 1 := by linarith
    have hl : i + 1 = w.steps.length := by
      have : (i:ℝ) + 1 = w.steps.length := by linarith
      exact_mod_cast this
    rw [hs, liftEdge_one, ← hl]
    exact (liftVertex_congr x (hw.2.2.2 i hi)).symm
  · rcases h1.lt_or_eq with h | h
    · have hf : ⌊(i:ℝ) + s⌋₊ = i :=
        (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith, by linarith⟩
      rw [hf, add_sub_cancel_left]
    · have hf : ⌊(i:ℝ) + s⌋₊ = i + 1 := by
        rw [h, ← Nat.cast_add_one, Nat.floor_natCast]
      rw [hf, h, liftEdge_one]
      push_cast
      rw [sub_self, liftEdge_zero]
      exact (liftVertex_congr x (hw.2.2.2 i hi)).symm

theorem liftWalk_vertex {k : ℕ} {x : FiniteSample k} {w : WalkCode} (hw : w.Valid x) {i : ℕ}
    (hi : i ≤ w.steps.length) :
    liftWalk x.1.1 w (i / w.steps.length) = liftVertex x.1.1 (w.at i) := by
  rcases Nat.eq_zero_or_pos w.steps.length with h0 | h0
  · rw [liftWalk_empty _ w h0, at_empty w h0]
  rcases hi.lt_or_eq with h | h
  · have := liftWalk_edge hw h le_rfl zero_le_one
    rwa [add_zero, liftEdge_zero] at this
  · have he := liftWalk_edge hw (i := w.steps.length - 1) (by omega) zero_le_one le_rfl
    have hc : ((w.steps.length - 1 : ℕ) : ℝ) + 1 = w.steps.length := by
      exact_mod_cast Nat.sub_add_cancel h0
    rw [hc, liftEdge_one, ← at_length w h0] at he
    rw [h, he]

/-- The affine parameter identity, for all cuts, empty ones included. -/
theorem liftWalk_part {k : ℕ} {x : FiniteSample k} {w : WalkCode} (hw : w.Valid x) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ w.steps.length) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    liftWalk x.1.1 (w.part a b) t =
      liftWalk x.1.1 w ((a + t * ((b:ℝ) - a)) / w.steps.length) := by
  have hl := part_length w (a := a) hb
  rcases hab.eq_or_lt with h | h
  · subst h
    rw [liftWalk_empty _ _ (by omega), sub_self, mul_zero, add_zero, liftWalk_vertex hw hb]
    rfl
  have hn : 0 < b - a := by omega
  have hnr : (0:ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast hn
  have hc : ((b - a : ℕ) : ℝ) = (b:ℝ) - a := Nat.cast_sub hab
  obtain ⟨i, s, hi, hs0, hs1, he⟩ : ∃ (i : ℕ) (s : ℝ), i < b - a ∧ 0 ≤ s ∧ s ≤ 1 ∧
      t * ((b - a : ℕ) : ℝ) = i + s := by
    rcases h1.lt_or_eq with ht | ht
    · have hu : 0 ≤ t * ((b - a : ℕ) : ℝ) := mul_nonneg h0 hnr.le
      refine ⟨⌊t * ((b - a : ℕ) : ℝ)⌋₊, t * ((b - a : ℕ) : ℝ) - ⌊t * ((b - a : ℕ) : ℝ)⌋₊,
        (Nat.floor_lt hu).mpr (by nlinarith), sub_nonneg.mpr (Nat.floor_le hu), ?_, by ring⟩
      linarith [Nat.lt_floor_add_one (t * ((b - a : ℕ) : ℝ))]
    · refine ⟨b - a - 1, 1, by omega, zero_le_one, le_rfl, ?_⟩
      rw [ht, one_mul]
      exact_mod_cast (Nat.sub_add_cancel hn).symm
  have ht : t = (i + s) / ((w.part a b).steps.length : ℝ) := by
    rw [hl, eq_div_iff hnr.ne', he]
  have hr : (a:ℝ) + t * ((b:ℝ) - a) = ((a + i : ℕ) : ℝ) + s := by
    rw [← hc, he]; push_cast; ring
  rw [hr, liftWalk_edge hw (by omega) hs0 hs1, ht,
    liftWalk_edge (part_valid hw hab hb) (by omega) hs0 hs1, part_at w hb hi]

#print axioms liftWalk_part
end CriticalFK.P896
