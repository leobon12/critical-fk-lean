import CriticalFK.S22StatementsShell
import Mathlib.Tactic

noncomputable section
open scoped Classical
namespace CriticalFK.P421
open S21 S22

theorem mem_testWindow (x r : ℝ) (f : Bool) (q : ℤ) :
    q ∈ testWindow x r f ↔
      x-r ≤ (q : ℝ) ∧ (q : ℝ) ≤ x+r ∧ (f = true → 0 ≤ q) := by
  cases f <;> simp [testWindow, Int.ceil_le, Int.le_floor, and_assoc]

theorem mem_window (x r : ℝ) (q : ℤ) :
    q ∈ testWindow x r ↔ |(q : ℝ)-x| ≤ r := by
  rw [mem_testWindow]
  simp only [Bool.false_eq_true, false_implies, and_true, abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem E11_15_of : S22.E11_15 := by
  intro s x j f q
  exact ⟨mem_testWindow x _ f q, mem_testWindow x _ f q⟩

lemma scale_step (s : Scales) (hR : 0 < s.R) (j : ℕ) :
    s.r j = (s.R : ℝ) * s.r (j+1) := by
  have h : (s.R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  simp only [Scales.r, pow_succ]
  field_simp

lemma scale_bounds (s : Scales) (j : ℕ) (hR : 64 ≤ s.R)
    (hj : 32 ≤ s.r (j+1)) :
    0 < s.r j ∧ s.r (j+1) ≤ s.r j ∧
      s.r j / (s.R : ℝ)^4 ≤ s.r (j+1) := by
  have hR' : (64 : ℝ) ≤ s.R := by exact_mod_cast hR
  have hstep := scale_step s (by omega) j
  have hn : 0 < s.r (j+1) := by linarith
  have hpow : (s.R : ℝ) ≤ (s.R : ℝ)^4 := by
    calc
      (s.R : ℝ) = (s.R : ℝ)^1 := by simp
      _ ≤ (s.R : ℝ)^4 := pow_le_pow_right₀ (by linarith) (by omega)
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < (s.R : ℝ)^4)).2
  nlinarith

lemma scale_antitone (s : Scales) (hR : 64 ≤ s.R) (hT : 0 ≤ s.T) :
    Antitone s.r := by
  intro i j hij
  have hR' : (1 : ℝ) ≤ s.R := by exact_mod_cast (show 1 ≤ s.R by omega)
  exact div_le_div_of_nonneg_left hT (by positivity)
    (pow_le_pow_right₀ hR' hij)

lemma same_node {n : ℕ} (F : Leaves n) (r : ℝ) (e f : Fin n)
    (h : F.SameBlock r e f) : F.node r e = F.node r f := by
  have heq : (Finset.univ.filter (F.SameBlock r e)) =
      Finset.univ.filter (F.SameBlock r f) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ha => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) ha,
      fun ha => Relation.EqvGen.trans _ _ _ h ha⟩
  have he : (Finset.univ.filter (F.SameBlock r e)).Nonempty :=
    ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩⟩
  have hf : (Finset.univ.filter (F.SameBlock r f)).Nonempty := heq ▸ he
  simp only [Leaves.node, dite_eq_left he, dite_eq_left hf]
  congr 1

lemma chunk_bounds (l r q : ℤ) (_hlr : l < r) (hq : q ∈ middleChunk l r) :
    (5*(l : ℝ)+3*r)/8 ≤ q ∧ (q : ℝ) ≤ (3*(l : ℝ)+5*r)/8 ∧
      (l : ℝ) ≤ q ∧ (q : ℝ) ≤ r := by
  simp only [middleChunk, Finset.mem_Ico] at hq
  have h₁ : 5*l+3*r ≤ 8*q := by omega
  have h₂ : 8*q ≤ 3*l+5*r := by omega
  have h₃ : l ≤ q := by omega
  have h₄ : q ≤ r := by omega
  have h₁' : 5*(l : ℝ)+3*r ≤ 8*q := by exact_mod_cast h₁
  have h₂' : 8*(q : ℝ) ≤ 3*l+5*r := by exact_mod_cast h₂
  exact ⟨by linarith, by linarith, by exact_mod_cast h₃, by exact_mod_cast h₄⟩

theorem SingleWindowGeometry_of : S22.SingleWindowGeometry := by
  intro n F s j e hR hj he
  obtain ⟨hr, hnext, htiny⟩ := scale_bounds s j hR hj
  constructor
  · intro a q hqa hq
    have hqa' : |(q : ℝ)-F.time a| ≤ 1 := by exact_mod_cast hqa
    have hq' := (mem_window _ _ _).1 hq
    apply (mem_window _ _ _).2
    rcases he.2 a with ha | ha
    · have ht := abs_add_le ((q : ℝ)-F.time a) ((F.time a : ℝ)-F.time e)
      rw [show (q : ℝ) - F.time a + ((F.time a : ℝ)-F.time e) =
        (q : ℝ)-F.time e by ring] at ht
      linarith
    · have ht := abs_add_le ((F.time a : ℝ)-q) ((q : ℝ)-F.time e)
      rw [abs_sub_comm (F.time a : ℝ) q] at ht
      rw [show (F.time a : ℝ)-q+((q : ℝ)-F.time e) =
        (F.time a : ℝ)-F.time e by ring] at ht
      exfalso
      linarith
  · intro a b hab hgap hmeet
    have heout : F.time e ≤ F.time a ∨ F.time b ≤ F.time e := by
      have := hgap e
      omega
    obtain ⟨q, hqc, hqw⟩ := Finset.not_disjoint_iff.1 hmeet
    have hq := chunk_bounds _ _ _ hab hqc
    have hqw' := (abs_le.mp ((mem_window _ _ _).mp hqw))
    have hbounded : |(F.time a : ℝ)-F.time e| ≤ 8*s.r j ∧
        |(F.time b : ℝ)-F.time e| ≤ 8*s.r j := by
      have hab' : (F.time a : ℝ) < F.time b := by exact_mod_cast hab
      rcases heout with hout | hout
      · have hout' : (F.time e : ℝ) ≤ F.time a := by exact_mod_cast hout
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        constructor <;> linarith
      · have hout' : (F.time b : ℝ) ≤ F.time e := by exact_mod_cast hout
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        constructor <;> linarith
    have hnear : |(F.time a : ℝ)-F.time e| < s.r j/(s.R : ℝ)^4 ∧
        |(F.time b : ℝ)-F.time e| < s.r j/(s.R : ℝ)^4 := by
      constructor
      · exact (he.2 a).resolve_right (by linarith [hbounded.1])
      · exact (he.2 b).resolve_right (by linarith [hbounded.2])
    intro p hp
    have hp' := chunk_bounds _ _ _ hab hp
    apply (mem_window _ _ _).2
    have ha' := abs_lt.mp hnear.1
    have hb' := abs_lt.mp hnear.2
    rw [abs_le]
    constructor <;> linarith

lemma ordered_windows {n : ℕ} (F : Leaves n) (s : Scales) (j h : ℕ)
    (e f : Fin n) (hR : 64 ≤ s.R) (hj : 32 ≤ s.r (j+1))
    (he : F.RegularCenter (s.r j) s.R j e) (hjh : j < h) :
    Disjoint (testWindow (F.time e) (s.r j)) (testWindow (F.time f) (s.r h)) ∨
      testWindow (F.time f) (s.r h) ⊆ innerCore (F.time e) (s.r (j+1)) := by
  obtain ⟨hr, hnext, htiny⟩ := scale_bounds s j hR hj
  have hR' : (0 : ℝ) < s.R := by exact_mod_cast (show 0 < s.R by omega)
  have hT : 0 ≤ s.T := by
    have hpos : 0 < s.T := (div_pos_iff_of_pos_right (pow_pos hR' j)).mp hr
    exact hpos.le
  have hh := scale_antitone s hR hT (show j+1 ≤ h by omega)
  rcases he.2 f with hnear | hfar
  · right
    intro q hq
    have hq' := (mem_window _ _ _).mp hq
    apply (mem_window _ _ _).mpr
    have ht := abs_add_le ((q : ℝ)-F.time f) ((F.time f : ℝ)-F.time e)
    rw [show (q : ℝ)-F.time f+((F.time f : ℝ)-F.time e) =
      (q : ℝ)-F.time e by ring] at ht
    linarith
  · left
    apply Finset.disjoint_left.mpr
    intro q hqe hqf
    have hqe' := (mem_window _ _ _).mp hqe
    have hqf' := (mem_window _ _ _).mp hqf
    have ht := abs_add_le ((F.time f : ℝ)-q) ((q : ℝ)-F.time e)
    rw [abs_sub_comm (F.time f : ℝ) q] at ht
    rw [show (F.time f : ℝ)-q+((q : ℝ)-F.time e) =
      (F.time f : ℝ)-F.time e by ring] at ht
    linarith

theorem U11_5a_pair_of : S22.U11_5a_pair := by
  intro n F s hR j h e f he hf hj hh hdistinct
  refine ⟨?_, SingleWindowGeometry_of n F s j e hR hj he⟩
  rcases lt_trichotomy j h with hjh | hjh | hjh
  · rcases ordered_windows F s j h e f hR hj he hjh with hd | hc
    · exact Or.inl hd
    · exact Or.inr (Or.inr hc)
  · subst h
    left
    apply Finset.disjoint_left.mpr
    intro q hqe hqf
    have hqe' := (mem_window _ _ _).mp hqe
    have hqf' := (mem_window _ _ _).mp hqf
    have hr := (scale_bounds s j hR hj).1
    apply hdistinct rfl
    apply same_node F _ e f
    apply Relation.EqvGen.rel
    change |(F.time e : ℝ)-F.time f| ≤ 8*s.r j
    have ht := abs_add_le ((F.time e : ℝ)-q) ((q : ℝ)-F.time f)
    rw [abs_sub_comm (F.time e : ℝ) q] at ht
    rw [show (F.time e : ℝ)-q+((q : ℝ)-F.time f) =
      (F.time e : ℝ)-F.time f by ring] at ht
    linarith
  · rcases ordered_windows F s h j f e hR hh hf hjh with hd | hc
    · exact Or.inl hd.symm
    · exact Or.inr (Or.inl hc)

theorem U11_5a_of : S22.U11_5a :=
  ⟨U11_5a_pair_of, SingleWindowGeometry_of⟩

#print axioms E11_15_of
#print axioms SingleWindowGeometry_of
#print axioms U11_5a_pair_of
#print axioms U11_5a_of

end CriticalFK.P421
