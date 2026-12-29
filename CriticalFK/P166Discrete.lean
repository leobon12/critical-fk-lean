import CriticalFK.P165Walk

/-! Discrete words after a fork: exact side lengths of the redirected word. -/
noncomputable section
open Set Filter
open scoped Classical
namespace CriticalFK.P166
open S08 F14 P165

/-- What `forkData` records. -/
structure ForkAt (b : SideLengths) (w : PeelingSequence) (a : Side) (h i : ℕ) (d : SideLengths)
    (j : ℕ) (c : SideLengths) : Prop where
  before : beforeLengths b w i = some d
  letter : w i = some (.bridge a j)
  cross : crossingIndex b w a h = some i
  size : j + 2 ≤ d.get a
  low : d.get a - j < h
  high : h < d.get a
  here : c.get a = d.get a - h - 1
  other : c.get a.other = h - (d.get a - j) - 1

lemma fork_spec {b : SideLengths} {w : PeelingSequence} {a : Side} {h i : ℕ} {c : SideLengths}
    {s : Step} (H : forkData b w a h = some (i, c, s)) : ∃ d j, ForkAt b w a h i d j c ∧
      s = .bridge a.other (d.perimeter - j - 2) := by
  unfold forkData at H
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at H
  obtain ⟨i', hi, d, hd, st, hs, H⟩ := H
  cases st with
  | face => simp at H
  | bridge side j =>
    simp only at H
    split_ifs at H with hside
    · subst hside
      simp only [Option.bind_eq_some_iff] at H
      obtain ⟨c', hc, H⟩ := H
      simp only [Option.some.injEq, Prod.mk.injEq] at H
      obtain ⟨rfl, rfl, rfl⟩ := H
      unfold forkLengths at hc
      split_ifs at hc with hc'
      obtain rfl := Option.some.inj hc
      refine ⟨d, j, ⟨hd, hs, hi, hc'.1, hc'.2.1, hc'.2.2, ?_, ?_⟩, rfl⟩
      · rw [get_set_ne _ (other_ne side), get_set_self]
      · rw [get_set_self]

variable {b : SideLengths} {w child : PeelingSequence} {a : Side} {h i : ℕ} {d : SideLengths}
  {j : ℕ} {c : SideLengths}

lemma before_prefix {m : ℕ} (H : ∃ d, beforeLengths b w (m + 1) = some d) :
    ∃ d s d', beforeLengths b w m = some d ∧ w m = some s ∧ lengthStep d s = some d' ∧
      beforeLengths b w (m + 1) = some d' := by
  obtain ⟨d, hd⟩ := H
  have h1 := hd
  rw [before_succ, Option.bind_eq_some_iff] at h1
  obtain ⟨e, he, h1⟩ := h1
  obtain ⟨s, hs, h1⟩ := Option.bind_eq_some_iff.mp h1
  exact ⟨e, s, d, he, hs, h1, hd⟩

lemma before_mono {m n : ℕ} (hmn : m ≤ n) (H : ∃ d, beforeLengths b w n = some d) :
    ∃ d, beforeLengths b w m = some d := by
  induction n, hmn using Nat.le_induction with
  | base => exact H
  | succ n _ ih =>
    obtain ⟨e, _, _, he, _⟩ := before_prefix H
    exact ih ⟨e, he⟩

/-- Up to the crossing the side is longer than the requested height. -/
lemma high_before (hb : h < b.get a) (hc : crossingIndex b w a h = some i)
    (hd : ∃ d, beforeLengths b w i = some d) : ∀ m ≤ i, (h : ℤ) < b.get a + disp w a m := by
  intro m hm
  cases m with
  | zero => simp [disp]; exact_mod_cast hb
  | succ m =>
    obtain ⟨x, s, y, h1, h2, h3, h4⟩ := before_prefix (before_mono hm hd)
    have hy := before_get b w a _ y h4
    unfold crossingIndex at hc
    split_ifs at hc with E
    obtain rfl := Option.some.inj hc
    have := Nat.find_min E (show m < Nat.find E by omega)
    have hlt : h < y.get a := by
      by_contra hle
      exact this ⟨x, y, s, h1, h2, h3, not_lt.1 hle⟩
    omega

namespace ForkAt
variable (F : ForkAt b w a h i d j c)
include F

lemma high_le (hb : h < b.get a) : ∀ m ≤ i, (h : ℤ) < b.get a + disp w a m :=
  high_before hb F.cross ⟨d, F.before⟩

lemma after : (b.get a : ℤ) + disp w a (i + 1) = d.get a - j - 2 := by
  have h1 := before_get b w a i d F.before
  have : sequenceMove w i = (a, -(j : ℤ) - 2) := by simp [sequenceMove, F.letter, forgetStep, Step.side, Step.increment]
  rw [disp_succ, this]
  simp only [ite_true]
  omega

lemma redirect_lt {m : ℕ} (hm : m < i) : redirectSequence b w child a h m = w m := by
  simp [redirectSequence, F.cross, hm]

lemma redirect_at {s : Step} (H : forkData b w a h = some (i, c, s)) :
    redirectSequence b w child a h i = some s := by
  simp [redirectSequence, F.cross, H]

lemma redirect_after {s : Step} (H : forkData b w a h = some (i, c, s)) (m : ℕ) :
    redirectSequence b w child a h (i + 1 + m) = child m := by
  simp only [redirectSequence, F.cross, H]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1; omega

lemma before_at (hb : h < b.get a) {m : ℕ} (hm : m ≤ i) {e : SideLengths}
    (he : beforeLengths b w m = some e) :
    beforeLengths (redirectStart b a h) (redirectSequence b w child a h) m =
      some (redirectStart e a h) :=
  before_redirect m e (fun k hk => F.redirect_lt (by omega)) (fun k hk => F.high_le hb k (by omega)) he

lemma step_child : lengthStep (redirectStart d a h) (.bridge a.other (d.perimeter - j - 2)) =
    some c := by
  have h1 := F.size
  have h2 := F.low
  have h3 := F.high
  have hp : d.perimeter = d.get a + d.get a.other + 2 := by
    cases a <;> simp [SideLengths.perimeter, SideLengths.get, Side.other]; omega
  have hg := redirect_get_other d a h
  simp only [lengthStep]
  rw [ite_eq_left (by omega)]
  refine congrArg some (ext_get a ?_ ?_)
  · rw [get_set_ne _ (other_ne a), redirect_get, F.here]
  · rw [get_set_self, hg, F.other]; omega

variable (H : forkData b w a h = some (i, c, .bridge a.other (d.perimeter - j - 2)))
include H

lemma before_after (hb : h < b.get a) (m : ℕ) :
    beforeLengths (redirectStart b a h) (redirectSequence b w child a h) (i + 1 + m) =
      beforeLengths c child m := by
  induction m with
  | zero =>
    rw [Nat.add_zero, before_succ, F.before_at hb le_rfl F.before, F.redirect_at H]
    exact F.step_child
  | succ m ih =>
    rw [← Nat.add_assoc, before_succ, ih, F.redirect_after H, before_succ]

lemma disp_after (hb : h < b.get a) (e : Side) (m : ℕ) :
    ((redirectStart b a h).get e : ℤ) + disp (redirectSequence b w child a h) e (i + 1 + m) =
      c.get e + disp child e m := by
  induction m with
  | zero =>
    have := before_get _ _ e _ c ((F.before_after H hb 0 (child := child)).trans rfl)
    rw [← this]; simp [disp]
  | succ m ih =>
    have hs : sequenceMove (redirectSequence b w child a h) (i + 1 + m) = sequenceMove child m := by
      unfold sequenceMove; rw [F.redirect_after H]
    rw [← Nat.add_assoc, disp_succ, disp_succ, hs]
    omega
end ForkAt

end CriticalFK.P166
