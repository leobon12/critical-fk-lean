import Mathlib.Topology.Path
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! P378: pairs of disjoint arcs: gluing, and spirals in a round annulus. -/

noncomputable section
open Set Topology
open scoped unitInterval
namespace CriticalFK.P378

/-- Two disjoint simple arcs, as one injective map of (index, time). -/
def JointInj {P Q : Fin 2 → ℂ} (F : ∀ j, Path (P j) (Q j)) : Prop :=
  ∀ i j s t, F i s = F j t → i = j ∧ s = t

lemma trans_cases {a b c : ℂ} (f : Path a b) (g : Path b c) (t : I) :
    (∃ s : I, (s : ℝ) = 2 * t ∧ f.trans g t = f s) ∨
      (∃ s : I, (s : ℝ) = 2 * t - 1 ∧ 0 < s ∧ f.trans g t = g s) := by
  rw [Path.trans_apply]
  split_ifs with h
  · exact Or.inl ⟨_, rfl, rfl⟩
  · refine Or.inr ⟨_, rfl, ?_, rfl⟩
    rw [← Subtype.coe_lt_coe]
    push Not at h
    change (0 : ℝ) < 2 * t - 1
    linarith

lemma glue_inj {P Q S : Fin 2 → ℂ} (F : ∀ j, Path (P j) (Q j)) (G : ∀ j, Path (Q j) (S j))
    (hF : JointInj F) (hG : JointInj G) (A : Set ℂ) (hA : ∀ j t, t < 1 → F j t ∈ A)
    (hA' : ∀ j t, G j t ∉ A) : JointInj fun j => (F j).trans (G j) := by
  have key : ∀ i j (s t : I), 0 < t → F i s ≠ G j t := by
    intro i j s t ht h
    have hs : s = 1 := by
      by_contra hs
      exact hA' j t (h ▸ hA i s (lt_of_le_of_ne s.2.2 hs))
    have h0 : G i 0 = G j t := by rw [← h, hs, (F i).target, (G i).source]
    exact ht.ne (hG _ _ _ _ h0).2
  intro i j s t h
  rcases trans_cases (F i) (G i) s with ⟨s', hs, es⟩ | ⟨s', hs, hs0, es⟩ <;>
  rcases trans_cases (F j) (G j) t with ⟨t', ht, et⟩ | ⟨t', ht, ht0, et⟩ <;>
  rw [es, et] at h
  · obtain ⟨h1, h2⟩ := hF _ _ _ _ h
    refine ⟨h1, Subtype.ext ?_⟩
    rw [h2] at hs; linarith
  · exact absurd h (key _ _ _ _ ht0)
  · exact absurd h.symm (key _ _ _ _ hs0)
  · obtain ⟨h1, h2⟩ := hG _ _ _ _ h
    refine ⟨h1, Subtype.ext ?_⟩
    rw [h2] at hs; linarith

/-- What holds inside both parts and at the joint holds inside the glued arc. -/
lemma glue_mem {a b c : ℂ} (f : Path a b) (g : Path b c) (V : Set ℂ) (hb : b ∈ V)
    (hf : ∀ t, 0 < t → t < 1 → f t ∈ V) (hg : ∀ t, 0 < t → t < 1 → g t ∈ V) :
    ∀ t, 0 < t → t < 1 → f.trans g t ∈ V := by
  intro t h0 h1
  have h0' : (0 : ℝ) < t := h0
  have h1' : (t : ℝ) < 1 := h1
  rcases trans_cases f g t with ⟨s, hs, e⟩ | ⟨s, hs, hs0, e⟩ <;> rw [e]
  · by_cases h : s = 1
    · rw [h, f.target]; exact hb
    · refine hf s ?_ (lt_of_le_of_ne s.2.2 h)
      rw [← Subtype.coe_lt_coe, hs]; simpa using h0'
  · refine hg s hs0 ?_
    rw [← Subtype.coe_lt_coe, hs]
    change 2 * (t : ℝ) - 1 < 1
    linarith

/-- Two different points of a circle have angles `a 0 < a 1 < a 0 + 2π`. -/
lemma exists_angles (c : ℂ) (ρ : ℝ) (x : Fin 2 → ℂ) (hx : ∀ j, ‖x j - c‖ = ρ)
    (hne : x 0 ≠ x 1) : ∃ a : Fin 2 → ℝ,
      (∀ j, x j = c + ρ * Complex.exp (a j * Complex.I)) ∧
      0 < a 1 - a 0 ∧ a 1 - a 0 < 2 * Real.pi := by
  have hr : ∀ j, x j = c + ρ * Complex.exp ((x j - c).arg * Complex.I) := by
    intro j
    rw [← hx j, Complex.norm_mul_exp_arg_mul_I]; ring
  have b0 := Complex.arg_mem_Ioc (x 0 - c)
  have b1 := Complex.arg_mem_Ioc (x 1 - c)
  rcases lt_trichotomy (x 0 - c).arg (x 1 - c).arg with h | h | h
  · refine ⟨fun j => (x j - c).arg, hr, by linarith, ?_⟩
    linarith [b0.1, b1.2]
  · exact absurd ((hr 0).trans (by rw [h]; exact (hr 1).symm)) hne
  · refine ⟨![(x 0 - c).arg, (x 1 - c).arg + 2 * Real.pi], ?_, ?_, ?_⟩
    · intro j
      fin_cases j
      · simpa using hr 0
      · have := hr 1
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue]
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        exact this
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue]
      linarith [b0.2, b1.1]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue]
      linarith

/-- Two disjoint arcs through a round annulus with prescribed different ends;
the radius is the affine function of time. -/
theorem spirals (c : ℂ) (ρ τ : ℝ) (hρ : 0 < ρ) (hτ : 0 < τ) (hρτ : ρ ≠ τ)
    (x y : Fin 2 → ℂ) (hx : ∀ j, ‖x j - c‖ = ρ) (hy : ∀ j, ‖y j - c‖ = τ)
    (hxn : x 0 ≠ x 1) (hyn : y 0 ≠ y 1) :
    ∃ F : ∀ j, Path (x j) (y j), JointInj F ∧
      ∀ j t, ‖F j t - c‖ = ρ + (t : ℝ) * (τ - ρ) := by
  obtain ⟨a, ha, a0, a1⟩ := exists_angles c ρ x hx hxn
  obtain ⟨b, hb, b0, b1⟩ := exists_angles c τ y hy hyn
  have hpos : ∀ t : I, 0 < ρ + (t : ℝ) * (τ - ρ) := by
    intro t
    rcases eq_or_lt_of_le t.2.2 with h | h
    · rw [h]; linarith
    · nlinarith [t.2.1, mul_nonneg t.2.1 hτ.le, mul_pos (sub_pos.2 h) hρ]
  let F : ∀ j, Path (x j) (y j) := fun j =>
    { toFun := fun t => c + ((ρ + (t : ℝ) * (τ - ρ) : ℝ) : ℂ) *
        Complex.exp (((a j + (t : ℝ) * (b j - a j) : ℝ) : ℂ) * Complex.I)
      continuous_toFun := by fun_prop
      source' := by simp [← ha j]
      target' := by simp [← hb j] }
  have hF : ∀ j (t : I), F j t = c + ((ρ + (t : ℝ) * (τ - ρ) : ℝ) : ℂ) *
        Complex.exp (((a j + (t : ℝ) * (b j - a j) : ℝ) : ℂ) * Complex.I) := fun _ _ => rfl
  have hn : ∀ j t, ‖F j t - c‖ = ρ + (t : ℝ) * (τ - ρ) := by
    intro j t
    rw [hF, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (hpos t).le]
  have h01 : ∀ t : I, F 0 t ≠ F 1 t := by
    intro t h
    rw [hF, hF] at h
    have h2 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hpos t).ne') (add_left_cancel h)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have h3 : a 0 + (t : ℝ) * (b 0 - a 0) =
        a 1 + (t : ℝ) * (b 1 - a 1) + n * (2 * Real.pi) := by
      have h4 := congrArg Complex.im hn
      simpa using h4
    have t0 := t.2.1
    have t1 := t.2.2
    have hd : a 1 + (t : ℝ) * (b 1 - a 1) - (a 0 + (t : ℝ) * (b 0 - a 0)) =
      (1 - t) * (a 1 - a 0) + t * (b 1 - b 0) := by ring
    have lo : 0 < (1 - (t : ℝ)) * (a 1 - a 0) + t * (b 1 - b 0) := by
      rcases eq_or_lt_of_le t0 with h | h
      · rw [← h]; linarith
      · nlinarith [mul_pos h b0, mul_nonneg (sub_nonneg.2 t1) a0.le]
    have hi : (1 - (t : ℝ)) * (a 1 - a 0) + t * (b 1 - b 0) < 2 * Real.pi := by
      rcases eq_or_lt_of_le t0 with h | h
      · rw [← h]; linarith
      · nlinarith [mul_pos h (sub_pos.2 b1), mul_nonneg (sub_nonneg.2 t1) (sub_pos.2 a1).le]
    have hpi := Real.two_pi_pos
    have n1 : (-1 : ℝ) < n := by
      by_contra hc
      push Not at hc
      nlinarith
    have n0 : (n : ℝ) < 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg hc hpi.le]
    have n1' : (-1 : ℤ) < n := by exact_mod_cast n1
    have n0' : n < 0 := by exact_mod_cast n0
    omega
  refine ⟨F, fun i j s t h => ?_, hn⟩
  have hst : s = t := by
    have h1 : ρ + (s : ℝ) * (τ - ρ) = ρ + (t : ℝ) * (τ - ρ) := by rw [← hn i, ← hn j, h]
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 hρτ.symm) (add_left_cancel h1))
  subst hst
  refine ⟨?_, rfl⟩
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h (h01 s)
  · exact absurd h.symm (h01 s)
  · rfl

end CriticalFK.P378
