import CriticalFK.P1727Slots

/-! P1590: the slots of the root which a bridge keeps are a window, and they are moved by a translation. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1590
open S08 P1193

/-- First slot, one after the last slot, and source of the detached disk: `L` left length, `c` length of the side, `j` of the disk, `K` old slots. -/
def first (a : F14.Side) (L c j K : ℕ) : ℝ := match a with | .left => L - K + 1 | .right => L + 2 + (c - j)
def last (a : F14.Side) (L c j K : ℕ) : ℝ := match a with | .left => L - (c - j) + 1 | .right => L + 2 + K
def source (a : F14.Side) (L c j : ℕ) : ℝ := match a with | .left => L + 1 - c | .right => L + 2 + (c - j)

variable {q : Word} {e j : ℕ} {a : F14.Side} {d : SideLengths}

theorem spot_some (h : q.2[e]? = some (.bridge a j)) (h' : runLengths q.1 (q.2.take e) = some d) (hj : j ≤ d.get a) {s s' : ℕ}
    (hs : childSpot q e s = some s') : first a q.1.left (d.get a) j ((P1230.kept q.1 q.1 q.2 e).get a) ≤ s ∧
      (s : ℝ) < last a q.1.left (d.get a) j ((P1230.kept q.1 q.1 q.2 e).get a) ∧ (s' : ℝ) = s - source a q.1.left (d.get a) j ∧ (s' : ℝ) < j ∧
      0 < s ∧ s < q.1.perimeter := by
  have h1 := (P1230.kept_spec q.2 q.1 q.1 e (fun _ => le_rfl) a).1
  have h2 := (P1230.kept_spec q.2 q.1 q.1 e (fun _ => le_rfl) a).2.1 e le_rfl d h'
  obtain ⟨m, h6, h7, h8, h9⟩ := (P1727.childSpot_bridge h h' s s').1 hs
  set K := (P1230.kept q.1 q.1 q.2 e).get a
  unfold spot at h6
  cases a <;> simp only [SideLengths.get] at * <;> unfold first last source <;> dsimp only
  · split_ifs at h6 with h10 h11 <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, true_and] at h6
    have e1 : q.1.left + 1 ≤ s + K := by omega
    have e2 : s + d.left < q.1.left + 1 + j := by omega
    have e3 : s' + (q.1.left + 1) = s + d.left := by omega
    have e4 : s' < j := by omega
    refine ⟨?_, ?_, ?_, by exact_mod_cast e4, h10.1, by unfold SideLengths.perimeter; omega⟩
    · have : (q.1.left : ℝ) + 1 ≤ s + K := by exact_mod_cast e1
      linarith
    · have : (s : ℝ) + d.left < q.1.left + 1 + j := by exact_mod_cast e2
      linarith
    · have : (s' : ℝ) + (q.1.left + 1) = s + d.left := by exact_mod_cast e3
      linarith
  · split_ifs at h6 with h10 h11 <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, true_and] at h6
    have e1 : q.1.left + 2 + d.right ≤ s + j := by omega
    have e2 : s < q.1.left + 2 + K := by omega
    have e3 : s' + (q.1.left + 2 + d.right) = s + j := by omega
    have e4 : s' < j := by omega
    refine ⟨?_, by exact_mod_cast e2, ?_, by exact_mod_cast e4, by omega, h11.2⟩
    · have : (q.1.left : ℝ) + 2 + d.right ≤ s + j := by exact_mod_cast e1
      linarith
    · have : (s' : ℝ) + (q.1.left + 2 + d.right) = s + j := by exact_mod_cast e3
      linarith

theorem spot_isSome (h : q.2[e]? = some (.bridge a j)) (h' : runLengths q.1 (q.2.take e) = some d) (hj : j ≤ d.get a) {s : ℕ}
    (hs : first a q.1.left (d.get a) j ((P1230.kept q.1 q.1 q.2 e).get a) ≤ s)
    (hs' : (s : ℝ) < last a q.1.left (d.get a) j ((P1230.kept q.1 q.1 q.2 e).get a)) : (childSpot q e s).isSome := by
  have h1 := (P1230.kept_spec q.2 q.1 q.1 e (fun _ => le_rfl) a).1
  have key := P1727.childSpot_bridge h h' s
  set K := (P1230.kept q.1 q.1 q.2 e).get a
  cases a <;> simp only [SideLengths.get] at * <;> unfold first at hs <;> unfold last at hs' <;> dsimp only at hs hs'
  · have e1 : q.1.left + 1 ≤ s + K := by
      have : (q.1.left : ℝ) + 1 ≤ s + K := by linarith
      exact_mod_cast this
    have e2 : s + d.left < q.1.left + 1 + j := by
      have : (s : ℝ) + d.left < q.1.left + 1 + j := by linarith
      exact_mod_cast this
    have h5 : 0 < s ∧ s ≤ q.1.left := by omega
    rw [(key _).2 ⟨q.1.left - s, by unfold spot; rw [ite_eq_left h5], by omega, by omega, rfl⟩]; rfl
  · have e1 : q.1.left + 2 + d.right ≤ s + j := by
      have : (q.1.left : ℝ) + 2 + d.right ≤ s + j := by linarith
      exact_mod_cast this
    have e2 : s < q.1.left + 2 + K := by exact_mod_cast hs'
    have h5 : q.1.left + 2 ≤ s ∧ s < q.1.perimeter := by unfold SideLengths.perimeter; omega
    rw [(key _).2 ⟨s - (q.1.left + 2), by unfold spot; rw [ite_eq_right (by omega), ite_eq_left h5], by omega, by omega, rfl⟩]; rfl

end CriticalFK.P1590
