import CriticalFK.S48StatementsFan
import CriticalFK.P480Run
import CriticalFK.P70Permutations

/-! P656: finite trace invariants and exhaustion of the fuel guard. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03

theorem nextPeel_some {k : ℕ} {x : FiniteSample k}
    {z : PeelState (ST1.representative x.1.1)} {a}
    (h : nextPeel x z = some a) : IsPeelEvent x z a := by
  unfold nextPeel at h
  split_ifs at h with he
  · cases h
    exact he.choose_spec

theorem nextPeel_none {k : ℕ} {x : FiniteSample k}
    {z : PeelState (ST1.representative x.1.1)}
    (h : nextPeel x z = none) : ¬ ∃ a, IsPeelEvent x z a := by
  unfold nextPeel at h
  by_contra he
  simp [he] at h

theorem event_child_injective {k : ℕ} {x : FiniteSample k}
    {z : PeelState (ST1.representative x.1.1)} {a}
    (h : IsPeelEvent x z a) : Function.Injective a.child.dart := by
  obtain ⟨hz, _, _, _, h⟩ := h
  rcases a with ⟨s, ins, C, E⟩
  rcases s with ⟨s, j⟩ | ⟨s, runs⟩ <;> cases ins <;> try contradiction
  · obtain ⟨_, _, _, hB, _⟩ := h
    cases s
    · obtain ⟨e, _, hC, _⟩ := hB
      intro u v huv
      rw [hC, hC] at huv
      simpa using e.injective (hz.1 huv)
    · obtain ⟨e, _, _, hC, _⟩ := hB
      intro u v huv
      rw [hC, hC] at huv
      simpa using e.injective (hz.1 huv)
  · obtain ⟨_, _, hF, _⟩ := h
    obtain ⟨_, _, _, e, _, hC, _⟩ := hF
    intro u v huv
    rw [hC, hC] at huv
    simpa using e.injective (hz.1 huv)

theorem event_smaller {k : ℕ} {x : FiniteSample k}
    {z : PeelState (ST1.representative x.1.1)} {a}
    (h : IsPeelEvent x z a) :
    Fintype.card (DiskDart a.after.disk.filling.2) <
      Fintype.card (DiskDart z.disk.filling.2) := by
  obtain ⟨_, _, _, _, h⟩ := h
  rcases a with ⟨s, ins, C, E⟩
  rcases s with ⟨s, j⟩ | ⟨s, runs⟩ <;> cases ins <;> try contradiction
  · obtain ⟨_, _, _, hB, _⟩ := h
    cases s
    · obtain ⟨e, _⟩ := hB
      refine Fintype.card_lt_of_injective_of_notMem (b := e (.inr false))
        (fun v => e (.inl (.inr v))) (fun u v huv => ?_) ?_
      · simpa using huv
      · rintro ⟨v, hv⟩
        simp at hv
    · obtain ⟨e, _⟩ := hB
      refine Fintype.card_lt_of_injective_of_notMem (b := e (.inr false))
        (fun v => e (.inl (.inl v))) (fun u v huv => ?_) ?_
      · simpa using huv
      · rintro ⟨v, hv⟩
        simp at hv
  · obtain ⟨_, _, hF, _⟩ := h
    obtain ⟨_, _, _, e, _⟩ := hF
    refine Fintype.card_lt_of_injective_of_notMem (b := e (.inl (.inr false)))
      (fun v => e (.inl (.inl (.inr v)))) (fun u v huv => ?_) ?_
    · simpa using huv
    · rintro ⟨v, hv⟩
      simp at hv

theorem trace_event {k : ℕ} {x : FiniteSample k} (fuel : ℕ)
    (z : PeelState (ST1.representative x.1.1)) {a}
    (ha : a ∈ peelTrace x fuel z) :
    ∃ y, IsPeelEvent x y a := by
  induction fuel generalizing z with
  | zero => simp [peelTrace] at ha
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at ha
    | some b =>
      simp only [peelTrace, hn, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨z, nextPeel_some hn⟩
      · exact ih b.after ha

theorem trace_child_injective {k : ℕ} {x : FiniteSample k} (c)
    {a} (ha : a ∈ callerTrace x c) : Function.Injective a.child.dart := by
  unfold callerTrace at ha
  cases ht : c.target x with
  | none => simp [ht] at ha
  | some t =>
    rw [ht] at ha
    obtain ⟨y, hy⟩ := trace_event _ _ ha
    exact event_child_injective hy

/-- The last state of the guarded trace, including the empty trace. -/
def finalState {k : ℕ} (x : FiniteSample k) (fuel : ℕ)
    (z : PeelState (ST1.representative x.1.1)) :
    PeelState (ST1.representative x.1.1) :=
  ((peelTrace x fuel z).getLast?.map (·.after)).getD z

theorem finalState_succ {k : ℕ} (x : FiniteSample k) (fuel : ℕ)
    (z : PeelState (ST1.representative x.1.1)) {a}
    (ha : nextPeel x z = some a) :
    finalState x (fuel + 1) z = finalState x fuel a.after := by
  simp only [finalState, peelTrace, ha]
  cases ht : peelTrace x fuel a.after with
  | nil => simp
  | cons b bs =>
    have hne : (b :: bs).getLast?.isSome := by simp
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hne
    simp [hd]

theorem trace_exhausted {k : ℕ} (x : FiniteSample k) (fuel : ℕ)
    (z : PeelState (ST1.representative x.1.1))
    (hf : Fintype.card (DiskDart z.disk.filling.2) < fuel) :
    nextPeel x (finalState x fuel z) = none := by
  induction fuel generalizing z with
  | zero => omega
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simpa [finalState, peelTrace, hn] using hn
    | some a =>
      rw [finalState_succ x fuel z hn]
      exact ih a.after (lt_of_lt_of_le (event_smaller (nextPeel_some hn))
        (Nat.lt_succ_iff.mp hf))

theorem route_exhausted {k : ℕ} (x : FiniteSample k)
    (D : EmbeddedDisk (ST1.representative x.1.1)) (s t : ℕ)
    (hD : Function.Injective D.dart) :
    nextPeel x (finalState x (6 * (k + 1) + 1)
      ⟨D, frameAt D.boundary s t⟩) = none := by
  apply trace_exhausted
  have hc := Fintype.card_le_of_injective D.dart hD
  have ht := P70.tutteSide_card (ST1.representative x.1.1)
  rw [ht] at hc
  exact Nat.lt_succ_of_le hc

end CriticalFK.P656
