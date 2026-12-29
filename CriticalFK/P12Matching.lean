import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic

noncomputable section
set_option autoImplicit false
open Set

namespace CriticalFK.P12

variable {α : Type*} [MetricSpace α]

abbrev Occ (m : α → ℕ) := {p : α × ℕ // p.2 < m p.1}

structure Matching (m n : α → ℕ) where
  rel : Occ m → Occ n → Prop
  right_unique : ∀ {i j k}, rel i j → rel i k → j = k
  left_unique : ∀ {i j k}, rel i k → rel j k → i = j

def Matching.Cost {m n : α → ℕ} (w : α → ℝ) (M : Matching m n) (ε : ℝ) : Prop :=
  (∀ i j, M.rel i j → dist i.val.1 j.val.1 ≤ ε) ∧
  (∀ i, ε < w i.val.1 / 2 → ∃ j, M.rel i j) ∧
  (∀ j, ε < w j.val.1 / 2 → ∃ i, M.rel i j)

def Matches (w : α → ℝ) (ε : ℝ) (m n : α → ℕ) : Prop :=
  ∃ M : Matching m n, M.Cost w ε

def Matching.symm {m n : α → ℕ} (M : Matching m n) : Matching n m :=
  ⟨fun j i => M.rel i j, M.left_unique, M.right_unique⟩

lemma Matching.Cost.symm {w : α → ℝ} {m n : α → ℕ} {M : Matching m n} {ε : ℝ}
    (h : M.Cost w ε) : M.symm.Cost w ε := by
  exact ⟨fun j i hij => by simpa only [dist_comm] using h.1 i j hij, h.2.2, h.2.1⟩

lemma matches_symm {w : α → ℝ} {m n : α → ℕ} {ε : ℝ}
    (h : Matches w ε m n) : Matches w ε n m :=
  ⟨h.choose.symm, h.choose_spec.symm⟩

lemma Matching.Cost.mono {w : α → ℝ} {m n : α → ℕ} {M : Matching m n} {ε δ : ℝ}
    (h : M.Cost w ε) (hεδ : ε ≤ δ) : M.Cost w δ :=
  ⟨fun i j hij => (h.1 i j hij).trans hεδ,
    fun i hi => h.2.1 i (hεδ.trans_lt hi), fun j hj => h.2.2 j (hεδ.trans_lt hj)⟩

lemma matches_mono {w : α → ℝ} {m n : α → ℕ} {ε δ : ℝ}
    (h : Matches w ε m n) (hεδ : ε ≤ δ) : Matches w δ m n :=
  ⟨h.choose, h.choose_spec.mono hεδ⟩

lemma matches_self (w : α → ℝ) (m : α → ℕ) : Matches w 0 m m := by
  refine ⟨⟨Eq, fun h₁ h₂ => h₁.symm.trans h₂, fun h₁ h₂ => h₁.trans h₂.symm⟩, ?_⟩
  exact ⟨fun i j h => by cases h; exact (dist_self _).le,
    fun i _ => ⟨i, rfl⟩, fun j _ => ⟨j, rfl⟩⟩

lemma matches_empty (w : α → ℝ) (m n : α → ℕ) (B : ℝ)
    (hB : ∀ a, w a / 2 ≤ B) : Matches w B m n := by
  refine ⟨⟨fun _ _ => False, fun h => h.elim, fun h => h.elim⟩, ?_⟩
  exact ⟨fun _ _ h => h.elim, fun i hi => (not_lt_of_ge (hB i.val.1) hi).elim,
    fun j hj => (not_lt_of_ge (hB j.val.1) hj).elim⟩

def Matching.comp {m n p : α → ℕ} (M : Matching m n) (N : Matching n p) : Matching m p where
  rel i k := ∃ j, M.rel i j ∧ N.rel j k
  right_unique := by
    rintro i k l ⟨j, hij, hjk⟩ ⟨j', hij', hj'l⟩
    have hj : j = j' := M.right_unique hij hij'
    subst j'
    exact N.right_unique hjk hj'l
  left_unique := by
    rintro i j k ⟨l, hil, hlk⟩ ⟨l', hjl', hl'k⟩
    have hl : l = l' := N.left_unique hlk hl'k
    subst l'
    exact M.left_unique hil hjl'

lemma Matching.Cost.comp {w : α → ℝ}
    (hw : ∀ a b, |w a - w b| ≤ 2 * dist a b)
    {m n p : α → ℕ} {M : Matching m n} {N : Matching n p} {ε δ : ℝ}
    (hM : M.Cost w ε) (hN : N.Cost w δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    (M.comp N).Cost w (ε + δ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro i k ⟨j, hij, hjk⟩
    exact (dist_triangle _ j.val.1 _).trans (add_le_add (hM.1 i j hij) (hN.1 j k hjk))
  · intro i hi
    obtain ⟨j, hij⟩ := hM.2.1 i (by linarith)
    have hd := hM.1 i j hij
    have hw' := (abs_le.mp (hw i.val.1 j.val.1)).2
    obtain ⟨k, hjk⟩ := hN.2.1 j (by linarith)
    exact ⟨k, j, hij, hjk⟩
  · intro k hk
    obtain ⟨j, hjk⟩ := hN.2.2 k (by linarith)
    have hd := hN.1 j k hjk
    have hw' := (abs_le.mp (hw j.val.1 k.val.1)).1
    obtain ⟨i, hij⟩ := hM.2.2 j (by linarith)
    exact ⟨i, j, hij, hjk⟩

lemma matches_comp {w : α → ℝ}
    (hw : ∀ a b, |w a - w b| ≤ 2 * dist a b)
    {m n p : α → ℕ} {ε δ : ℝ} (hM : Matches w ε m n) (hN : Matches w δ n p)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : Matches w (ε + δ) m p :=
  ⟨hM.choose.comp hN.choose, hM.choose_spec.comp hw hN.choose_spec hε hδ⟩

lemma matches_iff_partial {w : α → ℝ} {ε : ℝ} {m n : α → ℕ} :
    Matches w ε m n ↔ ∃ (S : Set (Occ m)) (T : Set (Occ n)) (e : S ≃ T),
      (∀ i : S, dist i.val.val.1 (e i).val.val.1 ≤ ε) ∧
      (∀ i, i ∉ S → w i.val.1 / 2 ≤ ε) ∧
      (∀ j, j ∉ T → w j.val.1 / 2 ≤ ε) := by
  classical
  constructor
  · rintro ⟨M, hM⟩
    let S : Set (Occ m) := {i | ∃ j, M.rel i j}
    let T : Set (Occ n) := {j | ∃ i, M.rel i j}
    let f : S → T := fun i => ⟨i.property.choose, ⟨i.val, i.property.choose_spec⟩⟩
    have hf : Function.Bijective f := by
      constructor
      · intro i j hij
        apply Subtype.ext
        have h : i.property.choose = j.property.choose := congrArg Subtype.val hij
        exact M.left_unique i.property.choose_spec (h ▸ j.property.choose_spec)
      · intro j
        obtain ⟨i, hij⟩ := j.property
        refine ⟨⟨i, ⟨j.val, hij⟩⟩, ?_⟩
        apply Subtype.ext
        exact M.right_unique (show M.rel i ((f ⟨i, ⟨j.val, hij⟩⟩).val) from
          Exists.choose_spec (show ∃ k, M.rel i k from ⟨j.val, hij⟩)) hij
    refine ⟨S, T, Equiv.ofBijective f hf, ?_, ?_, ?_⟩
    · intro i
      exact hM.1 i.val i.property.choose i.property.choose_spec
    · intro i hi
      exact le_of_not_gt (fun h => hi (hM.2.1 i h))
    · intro j hj
      exact le_of_not_gt (fun h => hj (hM.2.2 j h))
  · rintro ⟨S, T, e, hd, hS, hT⟩
    let M : Matching m n :=
      { rel := fun i j => ∃ hi : i ∈ S, (e ⟨i, hi⟩).val = j
        right_unique := by
          rintro i j k ⟨hi, hij⟩ ⟨hi', hik⟩
          exact hij.symm.trans hik
        left_unique := by
          rintro i j k ⟨hi, hik⟩ ⟨hj, hjk⟩
          exact congrArg Subtype.val (e.injective (Subtype.ext (hik.trans hjk.symm))) }
    refine ⟨M, ?_, ?_, ?_⟩
    · rintro i j ⟨hi, rfl⟩
      exact hd ⟨i, hi⟩
    · intro i hi
      have his : i ∈ S := by_contra fun h => (not_lt_of_ge (hS i h) hi).elim
      exact ⟨(e ⟨i, his⟩).val, his, rfl⟩
    · intro j hj
      have hjt : j ∈ T := by_contra fun h => (not_lt_of_ge (hT j h) hj).elim
      refine ⟨(e.symm ⟨j, hjt⟩).val, (e.symm ⟨j, hjt⟩).property, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨j, hjt⟩)

lemma multiplicity_le_of_occ_injection {m n : α → ℕ} (e : α → α)
    (F : Occ m → Occ n) (hF : Function.Injective F) (he : ∀ i, (F i).val.1 = e i.val.1)
    (a : α) : m a ≤ n (e a) := by
  let f : Fin (m a) → Fin (n (e a)) := fun k =>
    ⟨(F ⟨(a, k.val), k.isLt⟩).val.2, by rw [← he ⟨(a, k.val), k.isLt⟩]; exact (F _).property⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hidx := congrArg Fin.val hij
    have hout : F ⟨(a, i.val), i.isLt⟩ = F ⟨(a, j.val), j.isLt⟩ :=
      Subtype.ext (Prod.ext ((he ⟨(a, i.val), i.isLt⟩).trans (he ⟨(a, j.val), j.isLt⟩).symm) hidx)
    exact Fin.ext (congrArg (fun i : Occ m => i.val.2) (hF hout))
  simpa using Fintype.card_le_of_injective f hf

lemma multiplicity_eq_of_occ_equiv {m n : α → ℕ} (e : α ≃ α)
    (E : Occ m ≃ Occ n) (he : ∀ i, (E i).val.1 = e i.val.1) (a : α) : m a = n (e a) := by
  have hi (j : Occ n) : (E.symm j).val.1 = e.symm j.val.1 := by
    apply e.injective
    rw [e.apply_symm_apply, ← he (E.symm j), E.apply_symm_apply]
  apply Nat.le_antisymm (multiplicity_le_of_occ_injection e E E.injective he a)
  simpa only [e.symm_apply_apply] using
    multiplicity_le_of_occ_injection e.symm E.symm E.symm.injective hi (e a)

end CriticalFK.P12
