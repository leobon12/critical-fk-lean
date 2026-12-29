import CriticalFK.P1341Break
import CriticalFK.P1291Frame

/-! P1341: two callers from slot 0 of related disks. Either their side lengths differ by a constant
up to step N, or there is a first separating step. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1341
open I01 S03 S08 S48 P656 P659 P1291

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}

/-- The lengths up to N are equal, or differ by the height of the second target. -/
def Together (N : ℕ) (A B : ℕ → SideLengths) : Prop :=
  (∀ n ≤ N, B n = A n) ∨ ∃ s h, ∀ n ≤ N, Shift s h (A n) (B n)

/-- The step n + 1 separates the two targets. -/
def Separated (s : Side) (h n : ℕ) (A B : ℕ → SideLengths) : Prop :=
  (∀ i ≤ n, Shift s h (A i) (B i)) ∧ (B (n + 1)).get s.other + (A (n + 1)).get s < h ∧
    (A (n + 1)).get s.other = (A n).get s.other

theorem callers_alternative (S : Across x y) {c : FanCaller (ST1.representative x.1.1)}
    {d : FanCaller (ST1.representative y.1.1)} {t t' : ℕ} (hc : Ready x c t) (hd : Ready y d t')
    (hD : DiskRel S.rel c.disk d.disk) {N : ℕ} (hN : N ≤ (callerTrace x c).length)
    (hN' : N ≤ (callerTrace y d).length) :
    Together N (P661.callerSides x c) (P661.callerSides y d) ∨
      ∃ s h n, n + 1 ≤ N ∧ Separated s h n (P661.callerSides x c) (P661.callerSides y d) := by
  by_cases hne : d.disk.boundary.idxOf t' = c.disk.boundary.idxOf t
  · exact .inl (.inl fun n _ => (runs_equal S hc hd hD hne).2 n)
  set i := c.disk.boundary.idxOf t with hi
  set m := d.disk.boundary.idxOf t' with hm
  by_cases hall : ∀ n ≤ N, heightOf i m < (P661.callerSides x c n).get (sideOf i m)
  · exact .inl (.inr ⟨_, _, (runs_agree S hc hd hD hi.symm hm.symm hne hN hall).2⟩)
  right
  push Not at hall
  have hb := hD.boundary S.number
  have hlen : d.disk.boundary.length = c.disk.boundary.length := by rw [hb, List.length_map]
  have hi1 := hc.index_lt; have hi0 := hc.index_pos
  have hm1 := hd.index_lt; have hm0 := hd.index_pos
  rw [← boundary_length] at hi1
  rw [← boundary_length, hlen] at hm1
  have F := frame_fork hi0 hi1 hm0 hm1 hne
  have hsplit : P661.callerSides x c 0 = (frameAt c.disk.boundary 0 i).lengths := by
    rw [sides_zero, hc.split, frame_lengths hi0 hi1, boundary_length]
  have hS : StateRel S ⟨c.disk, frameAt c.disk.boundary 0 m⟩ ⟨d.disk, frameAt d.disk.boundary 0 m⟩ := by
    refine ⟨hD, ?_⟩
    dsimp only
    rw [hb, frameAt_map (by omega)]
  obtain ⟨h1, h2⟩ := Nat.find_spec hall
  have hmin := fun q (hq : q < Nat.find hall) => Nat.find_min hall hq
  generalize Nat.find hall = q at h1 h2 hmin
  cases q with
  | zero =>
    have hlt : heightOf i m < _ := F.lt
    rw [hsplit, lengths_side] at h2
    exact absurd hlt (not_lt.2 h2)
  | succ n =>
    have hbefore : ∀ i' ≤ n, heightOf i m < (P661.callerSides x c i').get (sideOf i m) := by
      intro i' hi'
      by_contra h
      exact hmin i' (by omega) ⟨by omega, not_lt.1 h⟩
    obtain ⟨a, ha⟩ : ∃ a, (callerTrace x c)[n]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨b, hb'⟩ : ∃ b, (callerTrace y d)[n]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have key := trace_break S (6 * (k + 1) + 1) (6 * (l + 1) + 1) _
      (frameAt c.disk.boundary 0 m) _ hc.initial hd.initial hc.located hd.located F hS n
      (fun j hj e he => by
        have := hbefore (j + 1) (by omega)
        rwa [sides_succ c (hc.trace ▸ he)] at this)
      a b (hc.trace ▸ ha) (hd.trace ▸ hb') (by rwa [sides_succ c ha] at h2)
    refine ⟨sideOf i m, heightOf i m, n, h1,
      (runs_agree S hc hd hD hi.symm hm.symm hne (by omega) hbefore).2, ?_, ?_⟩
    · rw [sides_succ c ha, sides_succ d hb']; exact key.1
    · rw [sides_succ c ha, key.2]
      cases n with
      | zero => rw [hsplit]; rfl
      | succ n =>
        obtain ⟨e, he⟩ : ∃ e, (callerTrace x c)[n]? = some e :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        rw [sides_succ c he]
        simp only [lengthsAt]
        rw [← hc.trace, he]
        rfl

#print axioms callers_alternative
end CriticalFK.P1341
