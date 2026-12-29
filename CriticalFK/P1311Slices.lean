import CriticalFK.P1311Strand
import CriticalFK.P1177Plan
import CriticalFK.P659Directions

/-! P1311: if every prefix of every ring word of the sphere is balanced, all slices of the central ring and of
the rings of all callers are balanced. -/
noncomputable section
open Finset
open scoped Classical
namespace CriticalFK.P1311
open I01 S03 S08 S48 P656 P659 P487

/-- Balance of the first `m` letters. -/
def pre {N : ℕ} (w : Fin N → Bool) (m : ℕ) : ℤ := ∑ j ∈ range m, if h : j < N then sg (w ⟨j, h⟩) else 0

def PreBad (d : ℝ) {N : ℕ} (w : Fin N → Bool) : Prop := ∃ m ≤ N, d ≤ |(pre w m : ℝ)|

/-- One ring word of the map, read from some start, has a prefix with a balance of size `d`. -/
def MapBad (d : ℝ) {n : ℕ+} (M : ST1.F n) : Prop :=
  ∃ t : ST1.Flag n, t.2 = false ∧ ∃ q, selectedCut ⟨M, (ST1.interfaceGraph (ST1.representative M).1.val (ST1.representative M).2).connectedComponentMk t, t, rfl⟩
      (bluePerimeter (ST1.representative M) ((ST1.interfaceGraph (ST1.representative M).1.val (ST1.representative M).2).connectedComponentMk t))
      (redPerimeter (ST1.representative M) ((ST1.interfaceGraph (ST1.representative M).1.val (ST1.representative M).2).connectedComponentMk t)) = some q ∧
    PreBad d q.1.val

theorem pre_eq {N : ℕ} (w : Fin N → Bool) {m : ℕ} (hm : m ≤ N) : pre w m = ∑ j : Fin m, sg (w ⟨j, by omega⟩) := by
  rw [pre, ← Fin.sum_univ_eq_sum_range (fun j => if h : j < N then sg (w ⟨j, h⟩) else 0)]
  exact Finset.sum_congr rfl fun j _ => dite_eq_left (by omega)

theorem word_append (a b : List ℕ) : word (a ++ b) = word a ++ word b := by simp [word]

theorem word_balance (l : List ℕ) : ((word l).map sg).sum = (l.length : ℤ) - (l.sum : ℕ) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : word (a :: l) = true :: (List.replicate a false ++ word l) := by simp [word]
    rw [this]
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, ih,
      List.length_cons, sg]
    push_cast
    simp; ring

theorem part_sum {A B C W : List Bool} (h : W = A ++ B ++ C) :
    ∃ hl : A.length + B.length ≤ W.length, ∑ j : Fin B.length, sg (W[A.length + j]'(by omega)) = (B.map sg).sum := by
  subst h
  refine ⟨by simp, ?_⟩
  rw [← Fin.sum_univ_getElem]
  refine (Fin.sum_congr' _ (by simp)).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  have hj : (j : ℕ) < B.length := by simpa using j.2
  simp [hj]

/-- A slice of the runs is a stretch of the word. -/
theorem slice_stretch (s : F14.Side) (runs : List ℕ) {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ runs.length) :
    ∃ i len, ∃ hl : i + len ≤ (runWord s runs).length, ∑ j : Fin len, sg ((runWord s runs)[i + j]'(by omega)) =
      ((hi : ℤ) - lo) - (((runs.drop lo).take (hi - lo)).sum : ℕ) := by
  set b := (runs.drop lo).take (hi - lo) with hb
  have hlen : b.length = hi - lo := by simp [hb]; omega
  have hr : runs = runs.take lo ++ b ++ runs.drop hi := by
    rw [hb, List.append_assoc]
    conv_lhs => rw [← List.take_append_drop lo runs, ← List.take_append_drop (hi - lo) (runs.drop lo), List.drop_drop]
    rw [show lo + (hi - lo) = hi by omega]
  have key : ∃ a' b' c' : List ℕ, ord s runs = a' ++ b' ++ c' ∧ b'.length = hi - lo ∧ b'.sum = b.sum := by
    unfold ord
    split_ifs
    · exact ⟨_, _, _, hr, hlen, rfl⟩
    · refine ⟨(runs.drop hi).reverse, b.reverse, (runs.take lo).reverse, ?_, by simpa using hlen, by simp⟩
      conv_lhs => rw [hr]
      simp
  obtain ⟨a', b', c', e1, e2, e3⟩ := key
  have e4 : runWord s runs = word a' ++ word b' ++ word c' := by rw [runWord_eq, e1, word_append, word_append]
  obtain ⟨hl, h⟩ := part_sum e4
  refine ⟨_, _, hl, h.trans ?_⟩
  rw [word_balance, e2, e3, Nat.cast_sub h1]

/-- Every stretch of a strip is short, if all ring words are good. -/
theorem stretch_small {n : ℕ+} {M : ST1.F n} {d : ℝ} (hd : 0 < d) (hM : ¬ MapBad d M) {m : ℕ} {w : Fin m → Bool} {φ}
    (h : Strand (ST1.representative M) m w φ) (i len : ℕ) (hi : i + len ≤ m) :
    |((∑ j : Fin len, sg (w ⟨i + j, by omega⟩) : ℤ) : ℝ)| < d := by
  rcases Nat.eq_zero_or_pos len with rfl | hl
  · simpa using hd
  obtain ⟨t, ht, H⟩ := stretch h i len hl hi
  by_contra hc
  obtain ⟨q, hq⟩ := P85.selected_exists P660.ring_law (m := ⟨M, _, t, rfl⟩) ht rfl rfl
  obtain ⟨e, he⟩ := P505.ringInOriginal_of_cut (P85.selected_spec hq)
  obtain ⟨ψ, h1, h0, h2⟩ := ring_strand he
  obtain ⟨hle, h3⟩ := H _ _ ψ h0 h1 h2
  refine hM ⟨t, ht, q, hq, len, hle, ?_⟩
  rw [pre_eq _ hle, ← Int.cast_abs, h3, Int.cast_abs]
  exact not_lt.1 hc

theorem descend_located {k : ℕ} {x : FiniteSample k} {c d : FanCaller (ST1.representative x.1.1)} (a : List ℕ)
    (hc : Located c.disk) (hd : descendCaller x c a = some d) : Located d.disk := by
  induction a generalizing c with
  | nil => cases hd; exact hc
  | cons i a ih =>
    simp only [descendCaller,Option.bind_eq_some_iff] at hd
    obtain ⟨e,he,hd⟩ := hd
    exact ih (child_located hc (List.mem_of_getElem? he)) hd

theorem caller_located {x : PalmSample} (hx : x.2.2.2 = false) {A : S12.Address} {c}
    (hc : finiteCaller x A = some c) : Located c.disk := by
  obtain ⟨e, ⟨-, hp, -, -, hf, hn, hcr, i, -, h0⟩, he⟩ := chosen_cut P660.ring_law x hx
  have hs := ringSides_of_cut e hp hx hf hn hcr h0
  have key : ∀ s a, finiteCaller x (sideAddress s a) = some c → Located c.disk := fun s a h =>
    descend_located a (c := freshCaller x.2.1 (ringDisk e x.2.2 s) true) (hs.located s) ((finiteCaller_cut he s a).symm.trans h)
  rcases A with _ | ⟨_ | i, a⟩
  · exact key false [] hc
  · exact key true a hc
  · exact key false (i :: a) hc

theorem sliced_caller {x : PalmSample} (hx : x.2.2.2 = false) {ε P : ℝ} (hd : 0 < ε * P)
    (h : ¬ MapBad (ε * P) x.2.1.1.1) (A : S12.Address) : Sliced ε P x (some A) := by
  intro e he side runs hs lo hi h1 h2
  unfold requestTrace at he
  cases hc : finiteCaller x A with
  | none => simp [hc] at he
  | some c =>
    simp only [hc, Option.map_some, Option.getD_some] at he
    obtain ⟨z, hz, hev⟩ := caller_event_located (caller_located hx hc) he
    rcases e with ⟨step, inst, C, Z⟩
    dsimp only at hs
    subst hs
    have hinj := hev.1.1
    obtain ⟨-, -, -, -, hm⟩ := hev
    cases inst with
    | bridge => cases hm
    | face s' degree xs co =>
      obtain ⟨-, -, ⟨-, -, -, e, hm, -⟩, -⟩ := hm
      obtain ⟨φ, hφ⟩ := face_strand hz hinj hm
      obtain ⟨i, len, hl, hsum⟩ := slice_stretch side runs h1 h2
      have h3 := stretch_small hd h hφ i len hl
      replace h3 := (congrArg (fun a : ℤ => |(a : ℝ)|) hsum).symm.trans_lt h3
      rw [abs_sub_comm]
      generalize ((runs.drop lo).take (hi - lo)).sum = S at h3 ⊢
      push_cast at h3 ⊢
      exact h3

end CriticalFK.P1311
