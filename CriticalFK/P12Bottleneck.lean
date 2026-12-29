import CriticalFK.P12Matching
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
set_option autoImplicit false
open Set

namespace CriticalFK.P12

variable {α : Type*} [MetricSpace α]

def bdist (w : α → ℝ) (m n : α → ℕ) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ Matches w ε m n}

lemma bcosts_nonempty {w : α → ℝ} (m n : α → ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hwB : ∀ a, w a / 2 ≤ B) :
    {ε : ℝ | 0 ≤ ε ∧ Matches w ε m n}.Nonempty :=
  ⟨B, hB, matches_empty w m n B hwB⟩

lemma bcosts_bdd (w : α → ℝ) (m n : α → ℕ) :
    BddBelow {ε : ℝ | 0 ≤ ε ∧ Matches w ε m n} := ⟨0, fun _ h => h.1⟩

lemma bdist_nonneg {w : α → ℝ} (m n : α → ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hwB : ∀ a, w a / 2 ≤ B) : 0 ≤ bdist w m n :=
  le_csInf (bcosts_nonempty m n hB hwB) (fun _ h => h.1)

lemma bdist_le {w : α → ℝ} {m n : α → ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : Matches w ε m n) : bdist w m n ≤ ε :=
  csInf_le (bcosts_bdd w m n) ⟨hε, h⟩

lemma bdist_self (w : α → ℝ) (m : α → ℕ) : bdist w m m = 0 :=
  le_antisymm (bdist_le le_rfl (matches_self w m))
    (le_csInf ⟨0, le_rfl, matches_self w m⟩ (fun _ h => h.1))

lemma bdist_comm (w : α → ℝ) (m n : α → ℕ) : bdist w m n = bdist w n m := by
  unfold bdist
  congr 1
  ext ε
  exact ⟨fun h => ⟨h.1, matches_symm h.2⟩, fun h => ⟨h.1, matches_symm h.2⟩⟩

lemma bdist_exists_lt {w : α → ℝ} {m n : α → ℕ} {B r : ℝ}
    (hB : 0 ≤ B) (hwB : ∀ a, w a / 2 ≤ B) (hr : bdist w m n < r) :
    ∃ ε, 0 ≤ ε ∧ ε < r ∧ Matches w ε m n := by
  obtain ⟨ε, ⟨hε, hM⟩, hεr⟩ := exists_lt_of_csInf_lt (bcosts_nonempty m n hB hwB) hr
  exact ⟨ε, hε, hεr, hM⟩

lemma bdist_triangle {w : α → ℝ}
    (hw : ∀ a b, |w a - w b| ≤ 2 * dist a b)
    (m n p : α → ℕ) {B : ℝ} (hB : 0 ≤ B) (hwB : ∀ a, w a / 2 ≤ B) :
    bdist w m p ≤ bdist w m n + bdist w n p := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨δ, hδ, hδr, hM⟩ := bdist_exists_lt hB hwB
    (show bdist w m n < bdist w m n + ε / 2 by linarith)
  obtain ⟨η, hη, hηr, hN⟩ := bdist_exists_lt hB hwB
    (show bdist w n p < bdist w n p + ε / 2 by linarith)
  have h := bdist_le (add_nonneg hδ hη) (matches_comp hw hM hN hδ hη)
  linarith

lemma multiplicity_le_of_all_matches {w : α → ℝ}
    (hwpos : ∀ a, 0 < w a) (hw : ∀ a b, |w a - w b| ≤ 2 * dist a b)
    {m n : α → ℕ}
    (hn : ∀ ε : ℝ, 0 < ε → {a | ε < w a ∧ n a ≠ 0}.Finite)
    (hall : ∀ ε > 0, Matches w ε m n) (a : α) : m a ≤ n a := by
  classical
  have hwa := hwpos a
  let S : Set α := {b | w a / 2 < w b ∧ n b ≠ 0} \ {a}
  have hS : S.Finite := (hn (w a / 2) (by positivity)).sdiff
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hS.isClosed.isOpen_compl a
    (by simp [S])
  let ε := min (w a / 8) (δ / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεa : ε ≤ w a / 8 := min_le_left _ _
  have hεδ : ε ≤ δ / 2 := min_le_right _ _
  obtain ⟨M, hM⟩ := hall ε hε
  let src (i : Fin (m a)) : Occ m := ⟨(a, i.val), i.isLt⟩
  have hex (i : Fin (m a)) : ∃ j : Occ n, M.rel (src i) j ∧ j.val.1 = a := by
    obtain ⟨j, hj⟩ := hM.2.1 (src i) (by change ε < w a / 2; linarith [hwpos a])
    refine ⟨j, hj, ?_⟩
    have hd := hM.1 (src i) j hj
    change dist a j.val.1 ≤ ε at hd
    have hw' := (abs_le.mp (hw a j.val.1)).2
    by_contra hne
    have hmem : j.val.1 ∈ S :=
      ⟨⟨by linarith [hwpos a], Nat.ne_zero_of_lt j.property⟩, by simpa using hne⟩
    have hnear : j.val.1 ∈ Metric.ball a δ := by
      rw [Metric.mem_ball, dist_comm]
      linarith
    exact hball hnear hmem
  choose j hj hja using hex
  let f : Fin (m a) → Fin (n a) := fun i =>
    ⟨(j i).val.2, by rw [← hja i]; exact (j i).property⟩
  have hf : Function.Injective f := by
    intro i k hik
    have hidx : (j i).val.2 = (j k).val.2 := congrArg Fin.val hik
    have hjk : j i = j k := Subtype.ext (Prod.ext ((hja i).trans (hja k).symm) hidx)
    have hs : src i = src k := M.left_unique (hj i) (hjk ▸ hj k)
    exact Fin.ext (congrArg (fun p : Occ m => p.val.2) hs)
  simpa using Fintype.card_le_of_injective f hf

lemma bdist_separates {w : α → ℝ}
    (hwpos : ∀ a, 0 < w a) (hw : ∀ a b, |w a - w b| ≤ 2 * dist a b)
    {m n : α → ℕ}
    (hm : ∀ ε : ℝ, 0 < ε → {a | ε < w a ∧ m a ≠ 0}.Finite)
    (hn : ∀ ε : ℝ, 0 < ε → {a | ε < w a ∧ n a ≠ 0}.Finite)
    {B : ℝ} (hB : 0 ≤ B) (hwB : ∀ a, w a / 2 ≤ B)
    (h : bdist w m n = 0) : m = n := by
  have hall (ε : ℝ) (hε : 0 < ε) : Matches w ε m n := by
    obtain ⟨δ, _, hδε, hδ⟩ := bdist_exists_lt hB hwB (h ▸ hε)
    exact matches_mono hδ hδε.le
  funext a
  exact Nat.le_antisymm (multiplicity_le_of_all_matches hwpos hw hn hall a)
    (multiplicity_le_of_all_matches hwpos hw hm (fun ε hε => matches_symm (hall ε hε)) a)

end CriticalFK.P12
