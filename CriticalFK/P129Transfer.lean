import CriticalFK.P129Compare
import CriticalFK.P129Expand

/-! Moments of a functional of one Gaussian field are bounded by those of another one, with the same exponent. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P129

theorem tot_meas {ι : Type} [Countable ι] (a : ι → ℝ) : Measurable (tot a) :=
  Measurable.tsum fun i => by fun_prop

/-- The factor. -/
def fac {ι : Type} (a : ι → ℝ) (c : ℝ) : ℝ≥0∞ := (∫⁻ x, ENNReal.ofReal (Real.exp (c * tot a x)) ∂noise ι) /
  ∫⁻ x, ENNReal.ofReal (Real.exp (-(c * tot a x))) ∂noise ι

theorem fac_ne_top {ι : Type} [Countable ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (c : ℝ) : fac a c ≠ ⊤ := by
  refine ENNReal.div_ne_top (lint_exp_tot ha hs c) ?_
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (-(c * tot a x))) :=
    (Real.measurable_exp.comp ((tot_meas a).const_mul c).neg).ennreal_ofReal
  rw [Ne, lintegral_eq_zero_iff hm]
  intro h
  obtain ⟨x, hx⟩ := h.exists
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hx

theorem exp_rpow (c q : ℝ) (hq : 0 ≤ q) (x : ℝ≥0∞) :
    (ENNReal.ofReal (Real.exp c) * x) ^ q = ENNReal.ofReal (Real.exp (q * c)) * x ^ q := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm c q]

/-- **The transfer of moments.** -/
theorem transfer {V : Window} {ι : Type} [Countable ι] (E : Expn V ι) {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X₁ : Ω₁ → Fld V} {X₂ : Ω₂ → Fld V} {K₁ K₂ : ℂ → ℂ → ℝ}
    (h1 : S03F1.IsGauss V K₁ P₁ X₁) (h2 : S03F1.IsGauss V K₂ P₂ X₂) (hk : S03F1.Ker V K₂)
    (hK : ∀ z ∈ points V, ∀ w ∈ points V, z ≠ w → K₁ z w = K₂ z w + E.ker z w) {T : Fld V → ℝ≥0∞} {a q : ℝ} (hq : 0 ≤ q)
    (m1 : AEMeasurable (fun ω => T (X₁ ω)) P₁) (m2 : AEMeasurable (fun ω => T (X₂ ω)) P₂)
    (m3 : AEMeasurable T ((P₁.prod (noise ι)).map fun p => X₁ p.1 + regular V (E.fn false p.2)))
    (l1 : ∀ᵐ p ∂P₁.prod (noise ι), T (X₁ p.1) ≤ ENNReal.ofReal (Real.exp (a * tot E.a p.2)) * T (X₁ p.1 + regular V (E.fn false p.2)))
    (l2 : ∀ᵐ p ∂P₂.prod (noise ι), T (X₂ p.1 + regular V (E.fn true p.2)) ≤ ENNReal.ofReal (Real.exp (a * tot E.a p.2)) * T (X₂ p.1)) :
    ∫⁻ ω, T (X₁ ω) ^ q ∂P₁ ≤ fac E.a (q * a) * ∫⁻ ω, T (X₂ ω) ^ q ∂P₂ := by
  have hp1 := h1.prob
  have hp2 := h2.prob
  have he := E.law_eq h1 h2 hk hK
  have hadd : Measurable fun p : Fld V × Fld V => p.1 + p.2 := S03S2.meas_add measurable_fst measurable_snd
  have n1 : AEMeasurable (fun p : Ω₁ × (ι → ℝ) => X₁ p.1 + regular V (E.fn false p.2)) (P₁.prod (noise ι)) :=
    hadd.comp_aemeasurable (h1.meas.comp_fst.prodMk ((E.reg_meas false).comp measurable_snd).aemeasurable)
  have n2 : AEMeasurable (fun p : Ω₂ × (ι → ℝ) => X₂ p.1 + regular V (E.fn true p.2)) (P₂.prod (noise ι)) :=
    hadd.comp_aemeasurable (h2.meas.comp_fst.prodMk ((E.reg_meas true).comp measurable_snd).aemeasurable)
  have m4 : AEMeasurable T ((P₂.prod (noise ι)).map fun p => X₂ p.1 + regular V (E.fn true p.2)) := he ▸ m3
  have em : ∀ c : ℝ, Measurable fun x => ENNReal.ofReal (Real.exp (c * tot E.a x)) := fun c =>
    (Real.measurable_exp.comp ((tot_meas E.a).const_mul c)).ennreal_ofReal
  set A := ∫⁻ x, ENNReal.ofReal (Real.exp (-(q * a * tot E.a x))) ∂noise ι with hA
  set B := ∫⁻ x, ENNReal.ofReal (Real.exp (q * a * tot E.a x)) ∂noise ι with hB
  have hneg : (fun x => ENNReal.ofReal (Real.exp (-(q * a * tot E.a x)))) = fun x => ENNReal.ofReal (Real.exp (-(q * a) * tot E.a x)) := by
    funext x; rw [neg_mul]
  have hA0 : A ≠ 0 := by
    rw [hA, Ne, lintegral_eq_zero_iff (hneg ▸ em _)]
    intro h
    obtain ⟨x, hx⟩ := h.exists
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hx
  have hAt : A ≠ ⊤ := by rw [hA, hneg]; exact lint_exp_tot E.nonneg E.summ _
  have key : (∫⁻ ω, T (X₁ ω) ^ q ∂P₁) * A ≤ (∫⁻ ω, T (X₂ ω) ^ q ∂P₂) * B := by
    rw [hA, hneg, ← lintegral_prod_mul (m1.pow_const q) (em _).aemeasurable]
    calc _ ≤ ∫⁻ p, T (X₁ p.1 + regular V (E.fn false p.2)) ^ q ∂P₁.prod (noise ι) := by
          refine lintegral_mono_ae ?_
          filter_upwards [l1] with p hp
          have := ENNReal.rpow_le_rpow hp hq
          rw [exp_rpow _ _ hq] at this
          calc _ ≤ ENNReal.ofReal (Real.exp (q * (a * tot E.a p.2))) * T (X₁ p.1 + regular V (E.fn false p.2)) ^ q *
                ENNReal.ofReal (Real.exp (-(q * a) * tot E.a p.2)) := mul_le_mul_left this _
            _ = _ := by
                rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
                  show q * (a * tot E.a p.2) + -(q * a) * tot E.a p.2 = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ = ∫⁻ g, T g ^ q ∂(P₁.prod (noise ι)).map fun p => X₁ p.1 + regular V (E.fn false p.2) :=
          (lintegral_map' (m3.pow_const q) n1).symm
      _ = ∫⁻ g, T g ^ q ∂(P₂.prod (noise ι)).map fun p => X₂ p.1 + regular V (E.fn true p.2) := by rw [he]
      _ = ∫⁻ p, T (X₂ p.1 + regular V (E.fn true p.2)) ^ q ∂P₂.prod (noise ι) := lintegral_map' (m4.pow_const q) n2
      _ ≤ ∫⁻ p, T (X₂ p.1) ^ q * ENNReal.ofReal (Real.exp (q * a * tot E.a p.2)) ∂P₂.prod (noise ι) := by
          refine lintegral_mono_ae ?_
          filter_upwards [l2] with p hp
          have := ENNReal.rpow_le_rpow hp hq
          rw [exp_rpow _ _ hq, mul_comm, ← mul_assoc q a] at this
          exact this
      _ = _ := lintegral_prod_mul (m2.pow_const q) (em _).aemeasurable
  have : ∫⁻ ω, T (X₁ ω) ^ q ∂P₁ ≤ (∫⁻ ω, T (X₂ ω) ^ q ∂P₂) * B / A := (ENNReal.le_div_iff_mul_le (Or.inl hA0) (Or.inl hAt)).2 key
  refine this.trans (le_of_eq ?_)
  show _ = B / A * _
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring

/-- The size of the random function. -/
theorem Expn.fn_abs {V : Window} {ι : Type} (E : Expn V ι) (b : Bool) (x : ι → ℝ) {z : ℂ} (hz : z ∈ points V) :
    |E.fn b x z| ≤ tot E.a x := E.fn_le b x hz

/-- The restriction to a smaller window. -/
def Expn.mono {V W : Window} {ι : Type} (E : Expn V ι) (h : W ≤ V) : Expn W ι :=
  ⟨E.a, E.s, E.e, E.nonneg, E.summ, fun i => (E.cont i).mono h, fun i z hz => E.bdd i z (h hz)⟩

theorem Expn.mono_fn {V W : Window} {ι : Type} (E : Expn V ι) (h : W ≤ V) (b : Bool) (x : ι → ℝ) (z : ℂ) :
    (E.mono h).fn b x z = E.fn b x z := rfl

theorem Expn.mono_ker {V W : Window} {ι : Type} (E : Expn V ι) (h : W ≤ V) (z w : ℂ) : (E.mono h).ker z w = E.ker z w := rfl

end CriticalFK.P129
