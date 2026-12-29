import CriticalFK.P581Ring
import CriticalFK.P580Slots

/-! P581: two labels which are far from each other and from all four corners of one step have far
slots in the disk detached by this step, if the runs of the ring are not short (p. 198). -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P581
open I01 F14 S19

/-- Distance of two slots on a boundary with `J` slots. -/
theorem slot_gap {J y y' : ℕ} {D : ℝ} (h1 : D ≤ |(y:ℝ)-y'|) (h2 : |(y:ℝ)-y'| + D ≤ J) :
    D ≤ S20.cyclicSeparation J y y' := le_min h1 (by linarith)

theorem take_mono (L : List ℕ) {a b : ℕ} (h : a ≤ b) : (L.take a).sum ≤ (L.take b).sum :=
  (List.take_sublist_take_left h).sum_le_sum fun _ _ => Nat.zero_le _

theorem ring_gap {L : List ℕ} {l D m m' : ℕ} (hr : ¬ ShortRuns l L) (hl : l ≤ D)
    (h1 : D < m) (h2 : m + D < m') (h3 : m' + D < L.length) :
    (D:ℝ)/2 ≤ |(innerSlot L m : ℝ) - innerSlot L m'| ∧
      |(innerSlot L m : ℝ) - innerSlot L m'| + (D:ℝ)/2 ≤ L.sum := by
  have key : ∀ a b, a + l ≤ b → b ≤ L.length → 2 * (L.take a).sum + (b-a) ≤ 2 * (L.take b).sum := by
    intro a b hab hb
    by_contra h
    exact hr ⟨a,b,hab,hb,by omega⟩
  have k1 := key 0 m (by omega) (by omega)
  have k2 := key m m' (by omega) (by omega)
  have k3 := key m' L.length (by omega) le_rfl
  rw [List.take_length] at k3
  simp only [List.take_zero, List.sum_nil, mul_zero, zero_add, Nat.sub_zero] at k1
  set σ := (L.take m).sum
  set σ' := (L.take m').sum
  set S := L.sum
  have e1 : innerSlot L m = S - σ := by
    unfold innerSlot
    rw [Nat.mod_eq_of_lt (show σ < S by omega), Nat.mod_eq_of_lt (by omega)]
  have e2 : innerSlot L m' = S - σ' := by
    unfold innerSlot
    rw [Nat.mod_eq_of_lt (show σ' < S by omega), Nat.mod_eq_of_lt (by omega)]
  have h4 : (D:ℝ) ≤ 2 * (σ':ℝ) - 2 * σ := by
    have : D + 2*σ ≤ 2*σ' := by omega
    have : ((D + 2*σ : ℕ):ℝ) ≤ ((2*σ' : ℕ):ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have h5 : (D:ℝ) ≤ 2 * (σ:ℝ) := by exact_mod_cast (by omega : D ≤ 2*σ)
  have h6 : (σ':ℝ) ≤ S := by exact_mod_cast (by omega : σ' ≤ S)
  have h7 : (0:ℝ) ≤ D := Nat.cast_nonneg D
  rw [e1, e2, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
    show (S:ℝ) - σ - (S - σ') = σ' - σ by ring, abs_of_nonneg (by linarith)]
  constructor <;> linarith

theorem short_reverse {l : ℕ} {L : List ℕ} (h : ShortRuns l L.reverse) : ShortRuns l L := by
  obtain ⟨a,b,hab,hb,hs⟩ := h
  rw [List.length_reverse] at hb
  have e : ∀ k ≤ L.length, (L.reverse.take k).sum + (L.take (L.length-k)).sum = L.sum := by
    intro k hk
    rw [List.take_reverse, List.sum_reverse, add_comm, ← List.sum_append, List.take_append_drop]
  have h1 := e a (by omega)
  have h2 := e b hb
  exact ⟨L.length-b, L.length-a, by omega, by omega, by omega⟩

/-- `H` is farther than `D` from both ends of the list at state `u`. -/
def Far (T : SegmentTrace) (D : ℕ) (H : ℤ) (u : ℕ) : Prop :=
  (D:ℤ) < |T.height u - H| ∧ (D:ℤ) < |H - T.floor u|

theorem ring_pair {L : List ℕ} {l D : ℕ} {m m' : ℤ} (hr : ¬ ShortRuns l L) (hl : l ≤ D)
    (h1 : (D:ℤ) < m) (h1' : (D:ℤ) < m') (h3 : m + D < L.length) (h3' : m' + D < L.length)
    (h2 : (D:ℤ) < |m-m'|) :
    (D:ℝ)/2 ≤ S20.cyclicSeparation L.sum (innerSlot L m.toNat) (innerSlot L m'.toNat) := by
  have hm : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hm' : (m'.toNat : ℤ) = m' := Int.toNat_of_nonneg (by omega)
  rcases lt_abs.1 h2 with h | h
  · obtain ⟨g1,g2⟩ := ring_gap (m := m'.toNat) (m' := m.toNat) hr hl (by omega) (by omega) (by omega)
    rw [abs_sub_comm] at g1 g2
    exact slot_gap g1 g2
  · obtain ⟨g1,g2⟩ := ring_gap (m := m.toNat) (m' := m'.toNat) hr hl (by omega) (by omega) (by omega)
    exact slot_gap g1 g2

/-- A list of slots which decreases with the label. -/
theorem line_pair {J : ℕ} {top H H' : ℤ} {D : ℕ} (h1 : (D:ℤ) ≤ top - H) (h1' : (D:ℤ) ≤ top - H')
    (h2 : top - H + D ≤ J) (h2' : top - H' + D ≤ J) (h3 : (D:ℤ) < |H-H'|) :
    (D:ℝ)/2 ≤ S20.cyclicSeparation J (top-H).toNat (top-H').toNat := by
  have e1 : (((top-H).toNat : ℕ) : ℝ) = ((top-H : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ top-H by omega)
  have e2 : (((top-H').toNat : ℕ) : ℝ) = ((top-H' : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ top-H' by omega)
  have h0 : (0:ℝ) ≤ D := Nat.cast_nonneg D
  have e3 : |(((top-H).toNat : ℕ) : ℝ) - ((top-H').toNat : ℕ)| = ((|H-H'| : ℤ) : ℝ) := by
    rw [e1, e2, ← Int.cast_sub, show top-H-(top-H') = -(H-H') by ring, ← Int.cast_abs, abs_neg]
  have h4 : (D:ℝ) < ((|H-H'| : ℤ) : ℝ) := by exact_mod_cast h3
  have h5 : ((|H-H'| : ℤ) : ℝ) + D ≤ J := by
    have : |H-H'| + D ≤ J := by
      rcases abs_cases (H-H') with ⟨h,-⟩ | ⟨h,-⟩ <;> omega
    exact_mod_cast this
  refine slot_gap ?_ ?_ <;> rw [e3] <;> linarith

theorem slots_apart (z : FiniteBalancedSample) {u l D : ℕ} {H H' : ℤ} {y y' : ℕ} (hl : l ≤ D)
    (hr : ∀ a ∈ z.word, ¬ ShortStep l a)
    (h0 : Far (balancedTrace z.code) (D+2) H u) (h0' : Far (balancedTrace z.code) (D+2) H' u)
    (h1 : u + 1 ≤ (balancedTrace z.code).steps.length → Far (balancedTrace z.code) (D+2) H (u+1))
    (h1' : u + 1 ≤ (balancedTrace z.code).steps.length → Far (balancedTrace z.code) (D+2) H' (u+1))
    (hH : (D:ℤ) < |H-H'|) (hy : (balancedTrace z.code).apertureSlot u H = some y)
    (hy' : (balancedTrace z.code).apertureSlot u H' = some y') :
    (D:ℝ)/2 ≤ S20.cyclicSeparation ((balancedTrace z.code).fillingAt u).1 y y' := by
  have hJ := P580.disk_perimeter z u
  have hword : (balancedTrace z.code).steps.map Prod.fst = z.word := P574.trace_word _
  set T := balancedTrace z.code with hT
  cases hx : T.steps[u]?.map Prod.fst with
  | none =>
    unfold SegmentTrace.apertureSlot at hy hy'
    rw [hx] at hy hy'
    dsimp only at hy hy'
    split_ifs at hy hy' with g1 g2
    obtain ⟨rfl,g3,g4⟩ := g1
    obtain ⟨-,g5,g6⟩ := g2
    simp only [Option.some.injEq] at hy hy'
    subst hy; subst hy'
    have hv : ValidWord T.perimeter (T.steps.map Prod.fst) := by
      rw [hT, P574.trace_word]; exact P587.run_valid _ _ _ (P587.code_facts z.disk.1 z.disk.2).1
    have hw := P580.width T hv le_rfl
    have hJ' : (T.fillingAt T.steps.length).1 = endPerimeter T.perimeter (T.steps.map Prod.fst) := by
      rw [hJ]
      conv_lhs => rw [← List.length_map (f := Prod.fst) (as := T.steps)]
      exact P580.child_end _ _
    rw [List.take_of_length_le (by simp), ← hJ'] at hw
    obtain ⟨a1,a2⟩ := h0
    obtain ⟨a3,a4⟩ := h0'
    rw [abs_of_nonneg (by omega)] at a1 a2 a3 a4
    push_cast at a1 a2 a3 a4
    rw [show T.height T.steps.length - H + 1 = T.height T.steps.length + 1 - H by ring,
      show T.height T.steps.length - H' + 1 = T.height T.steps.length + 1 - H' by ring]
    exact line_pair (by omega) (by omega) (by omega) (by omega) hH
  | some x =>
    have hx' : (T.steps.map Prod.fst)[u]? = some x := by rw [List.getElem?_map]; exact hx
    have hlen : u + 1 ≤ T.steps.length := by
      obtain ⟨h,-⟩ := List.getElem?_eq_some_iff.1 hx'
      simpa using h
    have hmem : x ∈ z.word := by rw [← hword]; exact List.mem_of_getElem? hx'
    have hgood := hr x hmem
    rw [P580.child_get _ _ _ _ hx'] at hJ
    rw [hJ]
    obtain ⟨b1,b2⟩ := P580.step_values T hx
    obtain ⟨a1,a2⟩ := h0
    obtain ⟨a1',a2'⟩ := h0'
    obtain ⟨a3,a4⟩ := h1 hlen
    obtain ⟨a3',a4'⟩ := h1' hlen
    rw [b1] at a3 a3'
    rw [b2] at a4 a4'
    push_cast at a1 a2 a1' a2' a3 a4 a3' a4'
    unfold SegmentTrace.apertureSlot at hy hy'
    rw [hx] at hy hy'
    rcases x with ⟨side,j⟩ | ⟨side,runs⟩ <;> cases side <;> dsimp only at hy hy' <;>
      split_ifs at hy hy' with g1 g2 <;> simp only [Option.some.injEq] at hy hy' <;> subst hy <;>
      subst hy' <;>
      simp only [P580.part, S08.forgetStep, Step.side, Step.increment, Fin.isValue,
        ite_true, ite_false, one_ne_zero, reduceCtorEq, sub_zero, add_zero] at a3 a4 a3' a4' <;>
      change _ ≤ S20.cyclicSeparation ((_ : ℕ) : ℝ) _ _
    · rw [abs_of_nonneg (by omega)] at a1 a1'
      rw [abs_of_nonpos (by omega)] at a3 a3'
      exact line_pair (by omega) (by omega) (by change _ ≤ ((j:ℕ):ℤ); omega)
        (by change _ ≤ ((j:ℕ):ℤ); omega) hH
    · rw [abs_of_nonneg (by omega)] at a2 a2'
      rw [abs_of_nonpos (by omega)] at a4 a4'
      exact line_pair (by omega) (by omega) (by change _ ≤ ((j:ℕ):ℤ); omega)
        (by change _ ≤ ((j:ℕ):ℤ); omega) hH
    · have hg : ¬ ShortRuns l runs := hgood
      rw [abs_of_nonpos (by omega)] at a1 a1'
      rw [abs_of_nonneg (by omega)] at a3 a3'
      refine ring_pair hg hl (by omega) (by omega) (by omega) (by omega) ?_
      rw [show T.height u + (runs.length:ℤ) - 1 - H - (T.height u + runs.length - 1 - H') = -(H-H') by ring,
        abs_neg]
      exact hH
    · have hg : ¬ ShortRuns l runs.reverse := fun h => hgood (short_reverse h)
      rw [abs_of_nonpos (by omega)] at a2 a2'
      rw [abs_of_nonneg (by omega)] at a4 a4'
      have := ring_pair (m := T.floor u - H) (m' := T.floor u - H') hg hl (by omega) (by omega)
        (by rw [List.length_reverse]; omega) (by rw [List.length_reverse]; omega) (by
          rw [show T.floor u - H - (T.floor u - H') = -(H-H') by ring, abs_neg]
          exact hH)
      rwa [List.sum_reverse] at this

end CriticalFK.P581
