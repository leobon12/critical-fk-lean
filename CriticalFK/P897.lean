import CriticalFK.P502Plan

/-! P897: reversal of a finite primal walk (`P502.Gap2`). The lifted drawing of the
reversed code at time `t` is the lifted drawing of the code at time `1 - t`. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P897
open I01 P502

@[simp] theorem flip_flip (d : DartCode) : flipCode (flipCode d) = d := by
  simp [flipCode]

theorem dartOf_flip (k : ℕ) (d : DartCode) :
    dartOf k (flipCode d) = ST1.edgeFlip _ (dartOf k d) := by
  obtain ⟨d, b⟩ := d
  cases b <;> simp [dartOf, flipCode, ST1.edgeFlip]

theorem edgeTriangle_side (t : ℝ) : ST1.barycentric (edgeTriangle t) 2 = 0 := by
  simp [ST1.barycentric, edgeTriangle]

/-- The half of the edge of `d` next to the vertex of `d`. -/
def half {k : ℕ} (c : ST1.F (ST4.size k)) (d : DartCode) (t : ℝ) :
    ST1.FlagSphere (ST1.representative c).1.val :=
  ST1.flagInclusion (ST1.representative c).1.val (dartOf k d, false) (edgeTriangle t)

theorem liftEdge_half {k : ℕ} (c : ST1.F (ST4.size k)) (d : DartCode) (t : ℝ) :
    liftEdge c d t = if t ≤ 1/2 then half c d (2*t) else half c (flipCode d) (2-2*t) := by
  by_cases h : t ≤ 1/2
  · simp only [liftEdge, half, h, ite_true]
  · simp only [liftEdge, half, h, ite_false]
    rw [dartOf_flip, ← P368.side _ 2 (ST1.edgeFlip _ (dartOf k d), false) _
      (edgeTriangle_side _)]
    simp [ST1.across]

theorem half_one {k : ℕ} (c : ST1.F (ST4.size k)) (d : DartCode) :
    half c (flipCode d) 1 = half c d 1 := by
  unfold half
  rw [edgeTriangle_one, P368.corner_one, P368.corner_one]
  rfl

theorem liftEdge_flip {k : ℕ} (c : ST1.F (ST4.size k)) (d : DartCode) (t : ℝ) :
    liftEdge c (flipCode d) t = liftEdge c d (1-t) := by
  rw [liftEdge_half, liftEdge_half, flip_flip]
  rcases lt_trichotomy t (1/2) with h | h | h
  · rw [ite_eq_left h.le, ite_eq_right (by linarith)]
    congr 1; ring
  · subst h
    norm_num
    exact half_one c d
  · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
    congr 1; ring

theorem reverse_length (w : WalkCode) : w.reverse.steps.length = w.steps.length := by
  simp [WalkCode.reverse]

theorem reverse_at (w : WalkCode) {i : ℕ} (hi : i < w.steps.length) :
    w.reverse.at i = flipCode (w.at (w.steps.length-1-i)) := by
  have h : w.steps.length-1-i < w.steps.length := by omega
  simp [WalkCode.at, WalkCode.reverse, hi, h]

theorem at_length (w : WalkCode) (h : 0 < w.steps.length) :
    w.at w.steps.length = flipCode (w.at (w.steps.length-1)) := by
  have h' : w.steps.length-1 < w.steps.length := by omega
  simp [WalkCode.at, List.getLast?_eq_getElem?, h']

theorem reverse_at_length (w : WalkCode) :
    w.reverse.at w.steps.length = w.at 0 := by
  rcases Nat.eq_zero_or_pos w.steps.length with h | h
  · have : w.steps = [] := List.length_eq_zero_iff.mp h
    simp [WalkCode.at, WalkCode.reverse, this]
  · have := at_length w.reverse (by rwa [reverse_length])
    rw [reverse_length, reverse_at w (i := w.steps.length-1) (by omega), flip_flip] at this
    rw [this]; congr 1; omega

theorem reverse_valid {k : ℕ} (x : FiniteSample k) (w : WalkCode) (hw : w.Valid x) :
    w.reverse.Valid x := by
  obtain ⟨h0, h1, h2, h3⟩ := hw
  have hat : ∀ i < w.steps.length, (w.at i).1 < k+1 := by
    intro i hi
    simpa [WalkCode.at, hi] using h1 _ (List.getElem_mem hi)
  rcases Nat.eq_zero_or_pos w.steps.length with h | h
  · have hs : w.steps = [] := List.length_eq_zero_iff.mp h
    have hr : w.reverse = w := by
      obtain ⟨a, s⟩ := w
      change s = [] at hs
      subst hs
      rfl
    rw [hr]; exact ⟨h0, h1, h2, h3⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change (w.at w.steps.length).1 < k+1
      rw [at_length w h]
      exact hat _ (by omega)
    · intro d hd
      simp only [WalkCode.reverse, List.mem_map, List.mem_reverse] at hd
      obtain ⟨e, he, rfl⟩ := hd
      exact h1 e he
    · have : w.reverse.start = w.reverse.at 0 := by
        rw [reverse_at w h]
        exact at_length w h
      rw [this]
    · intro i hi
      rw [reverse_length] at hi
      rw [reverse_at w hi, flip_flip]
      by_cases hn : i+1 < w.steps.length
      · rw [reverse_at w hn]
        have := h3 (w.steps.length-1-(i+1)) (by omega)
        rw [show w.steps.length-1-(i+1)+1 = w.steps.length-1-i by omega] at this
        exact this.symm
      · have hi' : i+1 = w.steps.length := by omega
        rw [hi', reverse_at_length, show w.steps.length-1-i = 0 by omega]

theorem liftWalk_reverse {k : ℕ} (x : FiniteSample k) (w : WalkCode) (hw : w.Valid x)
    (t : ℝ) : liftWalk x.1.1 w.reverse t = liftWalk x.1.1 w (1-t) := by
  rcases Nat.eq_zero_or_pos w.steps.length with h | h
  · have hs : w.steps = [] := List.length_eq_zero_iff.mp h
    simp [liftWalk, WalkCode.reverse, WalkCode.at, hs]
  have hne : w.steps ≠ [] := List.length_pos_iff.mp h
  have hne' : w.reverse.steps ≠ [] := List.length_pos_iff.mp (by rwa [reverse_length])
  have hN : (0:ℝ) < w.steps.length := by exact_mod_cast h
  simp only [liftWalk, List.isEmpty_iff, hne, hne', ite_false, reverse_length]
  by_cases h0 : t ≤ 0
  · rw [ite_eq_left h0, ite_eq_right (by linarith), ite_eq_left (by linarith), liftEdge_zero,
      reverse_at w h, at_length w h]
    simp
  by_cases h1 : 1 ≤ t
  · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_left (by linarith), liftEdge_zero, reverse_at_length]
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right (by linarith), ite_eq_right (by linarith)]
  push Not at h0 h1
  set N := w.steps.length with hNdef
  have hu : 0 < t * N := mul_pos h0 hN
  have huN : t * N < N := by nlinarith
  set i := ⌊t * (N:ℝ)⌋₊ with hi
  have hi1 : (i:ℝ) ≤ t * N := Nat.floor_le hu.le
  have hi2 : t * N < i + 1 := Nat.lt_floor_add_one _
  have hiN : i < N := (Nat.floor_lt hu.le).mpr huN
  rw [reverse_at w hiN, liftEdge_flip]
  have hc : ((N-1-i : ℕ):ℝ) = N - 1 - i := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  rcases hi1.eq_or_lt with he | hlt
  · have hi0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h' | h'
      · rw [h'] at he; norm_num at he; rcases he with h | h <;> linarith
      · exact h'
    have hr : (1-t) * (N:ℝ) = ((N-i : ℕ):ℝ) := by
      rw [Nat.cast_sub hiN.le]; linarith
    rw [hr, Nat.floor_natCast, sub_self, ← he, sub_self, sub_zero, liftEdge_one,
      liftEdge_zero]
    have := hw.2.2.2 (N-1-i) (by omega)
    rw [show N-1-i+1 = N-i by omega] at this
    exact congrArg (ST1.vertexPoint (ST1.representative x.1.1).1.val) this
  · have hf : ⌊(1-t) * (N:ℝ)⌋₊ = N-1-i := by
      rw [Nat.floor_eq_iff (by nlinarith), hc]
      constructor <;> linarith
    rw [hf, hc]
    congr 1; ring

theorem walkPoint_reverse {k : ℕ} (x : FiniteSample k) (w : WalkCode) (hw : w.Valid x)
    (t : ℝ) : walkPoint x w.reverse t = walkPoint x w (1-t) := by
  rw [walkPoint_eq, walkPoint_eq, liftWalk_reverse x w hw]

theorem reverse_available {k : ℕ} (x : FiniteSample k) (q : WalkChart) (w : WalkCode)
    (hw : walkAvailable x w q) : walkAvailable x w.reverse q := by
  obtain ⟨hv, γ, hγ⟩ := hw
  refine ⟨reverse_valid x w hv, γ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩, ?_⟩
  intro t
  rw [walkPoint_reverse x w hv]
  exact hγ (unitInterval.symm t)

theorem walkDraw_reverse {k : ℕ} (x : FiniteSample k) (q : WalkChart) (w : WalkCode)
    (hw : walkAvailable x w q) (t : unitInterval) :
    walkDraw x w.reverse q t = walkDraw x w q (unitInterval.symm t) := by
  apply (chartEmbedding_open q).injective
  rw [walkDraw_embedded, walkDraw_embedded, dite_eq_left hw.2,
    dite_eq_left (reverse_available x q w hw).2, walkPoint_reverse x w hw.1]
  rfl

theorem Gap2_of : P502.Gap2 := by
  intro k x q w hw
  refine ⟨reverse_available x q w hw, reverse_length w, ?_, ?_, ?_⟩
  · rw [walkDraw_reverse x q w hw, unitInterval.symm_zero]
  · rw [walkDraw_reverse x q w hw, unitInterval.symm_one]
  · rw [show ⇑(walkDraw x w.reverse q) = walkDraw x w q ∘ unitInterval.symm from
      funext (walkDraw_reverse x q w hw)]
    have hs : Function.Surjective unitInterval.symm :=
      fun s => ⟨unitInterval.symm s, unitInterval.symm_symm s⟩
    exact hs.range_comp _

#print axioms Gap2_of
end CriticalFK.P897
