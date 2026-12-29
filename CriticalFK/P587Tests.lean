import CriticalFK.P587Path

/-! The selected shell tests hold on the word of a retained sample (pp.201--202). -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators
namespace CriticalFK.P587
open CriticalFK.I01 CriticalFK.S21

/-- `S22.IntegrationPlan.passes` for one test, written without the plan. -/
def Pass {n H : ℕ} (F : Leaves n) (s : Scales) (A a : ℝ) (x : Fin H → S08.RawMove)
    (t : S22.ShellTest n) : Prop :=
  let center := (F.time t.center : ℝ)
  let D := S22.windowOscillation x (S22.innerCore center (s.r (t.level+1)) t.forward)
  if t.singular then a*s.P t.level ≤ D else
    ∀ b ∈ t.bits, ∀ q ∈ S22.testWindow center (s.r t.level) t.forward,
      (if b.1 = 0 then S22.shellAnchor center (s.r (t.level+1)) b.1 ≤ q
        else q ≤ S22.shellAnchor center (s.r (t.level+1)) b.1) →
      -(D+A*s.P (t.level+1)) ≤ S22.wordHeight x q b.2 -
        S22.wordHeight x (S22.shellAnchor center (s.r (t.level+1)) b.1) b.2

theorem passes_iff {n e k w f H : ℕ} (p : S22.IntegrationPlan n e k w f H) (A a : ℝ)
    (x : Fin H → S08.RawMove) (i : Fin w) :
    p.passes A a x i ↔ Pass p.equalities.leaves p.scales A a x (p.tests i) := Iff.rfl

theorem le_oscillation {H : ℕ} (x : Fin H → S08.RawMove) (I : Finset ℤ) (a : Fin 2)
    {t u : ℤ} (ht : t ∈ I) (hu : u ∈ I) :
    |S22.wordHeight x t a - S22.wordHeight x u a| ≤ S22.windowOscillation x I := by
  unfold S22.windowOscillation
  refine le_csSup ?_ (Or.inr ⟨a,t,ht,u,hu,rfl⟩)
  have : ({0} ∪ {z : ℝ | ∃ a : Fin 2, ∃ t ∈ I, ∃ u ∈ I,
      z = |S22.wordHeight x t a - S22.wordHeight x u a|}) ⊆
      insert 0 (((Finset.univ : Finset (Fin 2)) ×ˢ (I ×ˢ I)).image fun y =>
        |S22.wordHeight x y.2.1 y.1 - S22.wordHeight x y.2.2 y.1| : Finset ℝ) := by
    rintro z (hz | ⟨a,t,ht,u,hu,rfl⟩)
    · simp [Set.mem_singleton_iff.1 hz]
    · simp only [Finset.coe_image]
      exact Or.inr ⟨(a,t,u), by simp [ht,hu], rfl⟩
  exact ((Finset.finite_toSet _).insert 0).bddAbove.mono this

theorem mem_window {m r : ℝ} {q : ℤ} :
    q ∈ S22.testWindow m r ↔ m - r ≤ q ∧ (q : ℝ) ≤ m + r := by
  simp [S22.testWindow, Int.ceil_le, Int.le_floor]

theorem anchor_mem {m r : ℝ} (hr : 1 ≤ r) (d : Fin 2) :
    S22.shellAnchor m r d ∈ S22.innerCore m r := by
  unfold S22.shellAnchor S22.innerCore
  rw [mem_window]
  have h1 := Int.floor_le (m+4*r)
  have h2 := Int.lt_floor_add_one (m+4*r)
  have h3 := Int.le_ceil (m-4*r)
  have h4 := Int.ceil_lt_add_one (m-4*r)
  split_ifs <;> constructor <;> linarith

/-- A test with bits holds if the path stays above its value at one time of the core. -/
theorem pass_bits {n H : ℕ} (F : Leaves n) (s : Scales) (A a : ℝ) (X : ℤ → Fin 2 → ℤ)
    (x : Fin H → S08.RawMove) (shift : Fin 2 → ℝ)
    (hX : ∀ t : ℤ, t ≤ H → ∀ c, (X t c : ℝ) = S22.wordHeight x t c + shift c)
    (e : Fin n) (j : ℕ) (bits : Finset (Fin 2 × Fin 2)) (hr : 1 ≤ s.r (j+1))
    (hrr : 4*s.r (j+1) ≤ s.r j)
    (hwin : ∀ q ∈ S22.testWindow (F.time e) (s.r j), 0 ≤ q ∧ q ≤ (H : ℤ))
    (h : ∀ b ∈ bits, ∃ t : ℤ, |(t : ℝ) - F.time e| ≤ 4*s.r (j+1) ∧
      ∀ q ∈ S22.testWindow (F.time e) (s.r j),
        (if b.1 = 0 then S22.shellAnchor (F.time e) (s.r (j+1)) b.1 ≤ q
          else q ≤ S22.shellAnchor (F.time e) (s.r (j+1)) b.1) →
        (X t b.2 : ℝ) - A*s.P (j+1) ≤ X q b.2) :
    Pass F s A a x ⟨e,j,false,bits,false⟩ := by
  unfold Pass
  simp only [Bool.false_eq_true, ite_false]
  intro b hb q hq hqa
  obtain ⟨t,ht,hbit⟩ := h b hb
  have h1 := hbit q hq hqa
  have hcore : t ∈ S22.innerCore (F.time e) (s.r (j+1)) := by
    unfold S22.innerCore
    rw [mem_window]; have := abs_le.1 ht; constructor <;> linarith
  have hsub : ∀ u ∈ S22.innerCore (F.time e) (s.r (j+1)), u ≤ (H : ℤ) := by
    intro u hu
    refine (hwin u ?_).2
    unfold S22.innerCore at hu
    rw [mem_window] at hu ⊢
    constructor <;> linarith [hu.1,hu.2]
  have hanch := anchor_mem (m := (F.time e : ℝ)) hr b.1
  have h2 := (abs_le.1 (le_oscillation x _ b.2 hcore hanch)).1
  rw [hX t (hsub t hcore), hX q (hwin q hq).2] at h1
  linarith

theorem pass_singular {n H : ℕ} (F : Leaves n) (s : Scales) (A a : ℝ) (X : ℤ → Fin 2 → ℤ)
    (x : Fin H → S08.RawMove) (shift : Fin 2 → ℝ)
    (hX : ∀ t : ℤ, t ≤ H → ∀ c, (X t c : ℝ) = S22.wordHeight x t c + shift c)
    (e : Fin n) (j : ℕ) (bits : Finset (Fin 2 × Fin 2)) (hr : 0 < s.r (j+1))
    (hrr : 4*s.r (j+1) ≤ s.r j)
    (hwin : ∀ q ∈ S22.testWindow (F.time e) (s.r j), 0 ≤ q ∧ q ≤ (H : ℤ))
    (t : ℤ) (ht : |(t : ℝ) - F.time e| ≤ s.r (j+1))
    (hs : Singularity X t (s.r (j+1)) (a*s.P j)) :
    Pass F s A a x ⟨e,j,false,bits,true⟩ := by
  unfold Pass
  simp only [ite_true]
  obtain ⟨u,c,hu,-,h⟩ := hs
  have ht' := abs_le.1 ht
  have hu' := abs_le.1 hu
  have h1 : t ∈ S22.innerCore (F.time e) (s.r (j+1)) := by
    unfold S22.innerCore; rw [mem_window]; constructor <;> linarith
  have h2 : t+u ∈ S22.innerCore (F.time e) (s.r (j+1)) := by
    unfold S22.innerCore; rw [mem_window]; push_cast; constructor <;> linarith
  have hsub : ∀ u ∈ S22.innerCore (F.time e) (s.r (j+1)), u ≤ (H : ℤ) := by
    intro u hu
    refine (hwin u ?_).2
    unfold S22.innerCore at hu
    rw [mem_window] at hu ⊢
    constructor <;> linarith [hu.1,hu.2]
  refine h.trans ?_
  rw [hX _ (hsub _ h1), hX _ (hsub _ h2), add_sub_add_right_eq_sub]
  exact le_oscillation x _ c h2 h1

/-- A main bit at a base which lies next to the center. -/
theorem bit_wall (X : ℤ → Fin 2 → ℤ) {m r' r P : ℝ} {t : ℤ} {b : Bit} (hr' : 1 ≤ r')
    (hrr : 4*r' ≤ r) (ht : |(t : ℝ) - m| ≤ r') (hb : PositiveBit X t b r' (2*r) P)
    (q : ℤ) (hq : q ∈ S22.testWindow m r)
    (ha : if (bitPair b).1 = 0 then S22.shellAnchor m r' (bitPair b).1 ≤ q
      else q ≤ S22.shellAnchor m r' (bitPair b).1) :
    (X t (bitPair b).2 : ℝ) - P ≤ X q (bitPair b).2 := by
  rw [mem_window] at hq
  have ht := abs_le.1 ht
  unfold bitPair at ha ⊢
  unfold PositiveBit at hb
  rcases hf : b.forward with _ | _
  · simp only [hf, Bool.false_eq_true, ite_false, one_ne_zero, S22.shellAnchor] at ha
    have h4 := Int.ceil_lt_add_one (m-4*r')
    have h5 : (q : ℝ) ≤ ⌈m-4*r'⌉ := by exact_mod_cast ha
    have := hb (t-q) (by push_cast; linarith) (by push_cast; linarith)
    simp only [Bit.sign, hf, Bool.false_eq_true, ite_false] at this
    rw [show t + -1*(t-q) = q by ring] at this
    simp only; linarith
  · simp only [hf, ite_true, S22.shellAnchor] at ha
    have h4 := Int.lt_floor_add_one (m+4*r')
    have h5 : (⌊m+4*r'⌋ : ℝ) ≤ q := by exact_mod_cast ha
    have := hb (q-t) (by push_cast; linarith) (by push_cast; linarith)
    simp only [Bit.sign, hf, ite_true] at this
    rw [show t + 1*(q-t) = q by ring] at this
    simp only; linarith

/-- The wall of a precise row at one of its two leaves. -/
theorem row_wall (X : ℤ → Fin 2 → ℤ) {m r' r W P : ℝ} {t o : ℤ} (c : Fin 2) (hr' : 1 ≤ r')
    (hrr : 4*r' ≤ r) (ht : |(t : ℝ) - m| ≤ r') (ho : 40*r < |(o : ℝ) - m|) (hW : W ≤ P)
    (hw : ∀ x : ℤ, min t o ≤ x → x ≤ max t o → (X t c : ℝ) - W ≤ X x c)
    (q : ℤ) (hq : q ∈ S22.testWindow m r)
    (ha : if (bitPair ⟨c, decide (t < o)⟩).1 = 0 then
        S22.shellAnchor m r' (bitPair ⟨c, decide (t < o)⟩).1 ≤ q
      else q ≤ S22.shellAnchor m r' (bitPair ⟨c, decide (t < o)⟩).1) :
    (X t (bitPair ⟨c, decide (t < o)⟩).2 : ℝ) - P ≤ X q (bitPair ⟨c, decide (t < o)⟩).2 := by
  rw [mem_window] at hq
  have ht := abs_le.1 ht
  change (X t c : ℝ) - P ≤ X q c
  refine le_trans (by linarith) (hw q ?_ ?_)
  all_goals
    by_cases hto : t < o
    · simp only [bitPair, hto, decide_true, ite_true, S22.shellAnchor] at ha
      have h4 := Int.lt_floor_add_one (m+4*r')
      have h5 : (⌊m+4*r'⌋ : ℝ) ≤ q := by exact_mod_cast ha
      have hto' : (t : ℝ) < o := by exact_mod_cast hto
      have ho' : m + 40*r < o := by
        rcases lt_abs.1 ho with h | h <;> linarith
      have g1 : t ≤ q := by exact_mod_cast (by linarith : (t : ℝ) ≤ q)
      have g2 : q ≤ o := by exact_mod_cast (by linarith : (q : ℝ) ≤ o)
      omega
    · simp only [bitPair, hto, decide_false, Bool.false_eq_true, ite_false, one_ne_zero,
        S22.shellAnchor] at ha
      have h4 := Int.ceil_lt_add_one (m-4*r')
      have h5 : (q : ℝ) ≤ ⌈m-4*r'⌉ := by exact_mod_cast ha
      have hto' : (o : ℝ) ≤ t := by exact_mod_cast not_lt.1 hto
      have ho' : (o : ℝ) < m - 40*r := by
        rcases lt_abs.1 ho with h | h <;> linarith
      have g1 : q ≤ t := by exact_mod_cast (by linarith : (q : ℝ) ≤ t)
      have g2 : o ≤ q := by exact_mod_cast (by linarith : (o : ℝ) ≤ q)
      omega

end CriticalFK.P587
