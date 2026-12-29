import CriticalFK.P1744Ref

/-! P1744: the rates under the reference law, for the sum over the cells (from the proofs of `P348.Fix.sum_cells` and `P348.Fix.ref`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1744
open MoT.S03S2 S10 S15 P348 P348.Fix
variable {g : ShellGeometry} {U : Window} {V : Type*} [MeasurableSpace V] {cat : S14.AtomCatalogue (LocalPair U) ℕ}
  {draw : ℤ → ℕ → LocalPair U → ℝ → V} {R α Rl : ℝ} (F : Fix g U cat draw R α Rl)

/-- The sum over the cells (proof of `P348.Fix.sum_cells`, for the sum instead of the union). -/
theorem sum_bad {N r : ℕ} {G : Finset ℤ} {E : ℤ → Set V} (hE : ∀ i, MeasurableSet (E i))
    (hG : ∀ i ∈ G, (ShellTests.mk cat draw E).prototypeFailure R i ≤ ENNReal.ofReal F.q₀) (hu : 0 ≤ (F.P N r).u0) {b ζ A S : ℝ}
    (hA : 0 ≤ A) (hS : 0 ≤ S) (J : ℕ) :
    ∑ k ∈ Finset.range (J + 1), ∑ n ∈ F.cells k, omLaw F.Rb (F.badn N r G E b ζ k n) ≤
      ((J + 1) * (J + 2) : ℕ) * (ENNReal.ofReal F.Cg * F.etaF N r b ζ A S) := by
  have hμ := F.mesh.1
  have hRl := F.hRl
  have h1 : ∀ k ∈ Finset.range (J + 1), ∑ n ∈ F.cells k, omLaw F.Rb (F.badn N r G E b ζ k n) ≤
      (J + 2 : ℕ) * (ENNReal.ofReal F.Cg * F.etaF N r b ζ A S) := fun k hk => by
    refine (Finset.sum_le_card_nsmul _ _ _ fun n _ => F.badn_le hE hG hu hA hS k n).trans ?_
    rw [nsmul_eq_mul]
    set η := F.etaF N r b ζ A S
    have h2 : ((F.cells k).card : ℝ) * Real.exp (-(2 * (Real.log F.M * k))) ≤ F.Cg := by
      have h3 : ((F.cells k).card : ℝ) ≤ F.Cg * Real.exp (2 * (Real.log F.M * k)) := by
        rw [← F.powM]
        refine (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans ((card_box hμ F.hM2 hRl k).trans ?_)
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        unfold Cg
        gcongr; linarith
      calc _ ≤ F.Cg * Real.exp (2 * (Real.log F.M * k)) * Real.exp (-(2 * (Real.log F.M * k))) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = F.Cg := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have h4 : ((F.cells k).card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(2 * (Real.log F.M * k)))) ≤ ENNReal.ofReal F.Cg := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal h2
    have h5 : ((k + 1 + 1 : ℕ) : ℝ≥0∞) ≤ (J + 2 : ℕ) := by
      have := Finset.mem_range.1 hk; exact_mod_cast (by omega : k + 1 + 1 ≤ J + 2)
    calc _ = ((F.cells k).card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(2 * (Real.log F.M * k)))) * ((k + 1 + 1 : ℕ) * η) := by ring
      _ ≤ ENNReal.ofReal F.Cg * ((J + 2 : ℕ) * η) := mul_le_mul' h4 (mul_le_mul' h5 le_rfl)
      _ = _ := by ring
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- **The rates.** One residue class r is chosen for each N. -/
theorem rates (hα : 0 < α) : ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ G : Finset ℤ, GoodLabels α N G → ∃ r : ℕ,
    0 ≤ yy N ∧ (F.P N r).u (F.P N r).n - (F.P N r).w ≤ 3 * yy N ∧ (F.P N r).u0 ≤ 3 * yy N ∧
    labelHeight g.displacement N - F.w / 4 ≤ 5 / 4 * (3 * yy N) ∧
    2 * (α / (2 * F.q) * N) ≤ (((Finset.range (F.P N r).n).filter fun l => ((N + r + F.q * l : ℕ) : ℤ) ∈ G).card : ℝ) ∧
    omLaw F.Rb (F.low (JJ N) (3 * yy N)) ≤ ENNReal.ofReal (Real.exp (-(yy N / 4))) * F.Cf ∧
    omLaw F.Rb (F.high (Real.exp (-(Real.log 2 / 9) * N)) (labelHeight g.displacement N - F.w / 4)) ≤ ENNReal.ofReal (Real.exp (-(yy N / 4))) * F.Cf ∧
    ∀ (E : ℤ → Set V), (∀ i, MeasurableSet (E i)) → (∀ i ∈ G, (ShellTests.mk cat draw E).prototypeFailure R i ≤ ENNReal.ofReal F.q₀) →
      ∑ k ∈ Finset.range (JJ N + 1), ∑ n ∈ F.cells k, omLaw F.Rb (F.badn N r G E (3 * yy N) (α / (2 * F.q) * N) k n) ≤
        ENNReal.ofReal (Real.exp (-(yy N / 4))) * F.Cf := by
  have hlog := log2_half
  have hq : (0 : ℝ) < F.q := by exact_mod_cast F.hq
  refine ⟨⌈F.C1⌉₊ + F.q + ⌈2 * |g.displacement| / Real.log 2⌉₊ + 1, fun N hN G hG => ?_⟩
  have hN1 : ((⌈F.C1⌉₊ : ℝ) + F.q + ⌈2 * |g.displacement| / Real.log 2⌉₊ + 1) ≤ N := by exact_mod_cast hN
  have c1 := Nat.le_ceil F.C1; have c2 := Nat.le_ceil (2 * |g.displacement| / Real.log 2)
  have hC10 : 0 ≤ F.C1 := le_max_right _ _
  have hd0 : 0 ≤ 2 * |g.displacement| / Real.log 2 := by positivity
  have hd : 2 * |g.displacement| + F.q * Real.log 2 ≤ yy N := by
    have h1 : 2 * |g.displacement| / Real.log 2 + F.q ≤ N := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ Real.log 2)
    rw [add_mul, div_mul_cancel₀ _ (by linarith)] at h2; exact h2
  have hd1 := le_abs_self g.displacement; have hd2 := neg_abs_le g.displacement
  have hqw : 0 ≤ F.q * Real.log 2 := by positivity
  obtain ⟨r, hr, hcard⟩ := class_many F.hq hG
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hrq : (r : ℝ) * Real.log 2 ≤ F.q * Real.log 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) (by linarith)
  have hrl : 0 ≤ (r : ℝ) * Real.log 2 := by positivity
  have hu : (F.P N r).u0 = yy N + r * Real.log 2 + g.displacement := by
    change labelHeight _ _ = _; unfold labelHeight yy; push_cast; ring
  have hy0 : 0 ≤ yy N := by linarith [abs_nonneg g.displacement]
  have hu1 : yy N / 2 ≤ (F.P N r).u0 := by rw [hu]; linarith
  have hu2 : (F.P N r).u0 ≤ 3 * yy N := by rw [hu]; linarith
  have hb : (F.P N r).u (F.P N r).n - (F.P N r).w ≤ 3 * yy N := by
    have h1 : (F.P N r).u (F.P N r).n - (F.P N r).w = (F.P N r).u0 + F.q * Real.log 2 * (N / F.q : ℕ) := by
      change (F.P N r).u0 + F.q * Real.log 2 * ((N / F.q + 1 : ℕ) : ℝ) - F.q * Real.log 2 = _
      push_cast; ring
    have h2 : (F.q : ℝ) * (N / F.q : ℕ) ≤ N := by exact_mod_cast Nat.mul_div_le N F.q
    have h3 : F.q * Real.log 2 * (N / F.q : ℕ) ≤ yy N := by
      calc _ = (F.q * (N / F.q : ℕ) : ℝ) * Real.log 2 := by ring
        _ ≤ N * Real.log 2 := mul_le_mul_of_nonneg_right h2 (by linarith)
    rw [h1, hu]; linarith
  have hcard' : 2 * (α / (2 * F.q) * N) ≤ (((Finset.range (F.P N r).n).filter fun l => ((N + r + F.q * l : ℕ) : ℤ) ∈ G).card : ℝ) := by
    refine le_trans (le_of_eq ?_) hcard; field_simp
  refine ⟨r, hy0, hb, hu2, ?_, hcard', (F.low_num (by omega) (by linarith)).trans (mul_le_mul' le_rfl ?_), (F.high_num N).trans (mul_le_mul' le_rfl ?_),
    fun E hE hGE => ?_⟩
  · have e : labelHeight g.displacement N = yy N + g.displacement := by unfold labelHeight yy; push_cast; ring
    have : 0 ≤ F.w := hqw
    rw [e]; linarith
  · unfold Cf; rw [add_assoc]; exact le_self_add
  · unfold Cf; rw [add_assoc]; exact le_add_self.trans' le_self_add
  refine (sum_bad F hE hGE (by linarith) (A := 60) (S := 100) (by norm_num) (by norm_num) (JJ N)).trans ?_
  have h4 : (((JJ N + 1) * (JJ N + 2) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(36 * yy N))) ≤ 6 * ENNReal.ofReal (Real.exp (-(yy N / 4))) := by
    have hJ1 : (1 : ℝ) ≤ JJ N := by rw [JJ_eq]; exact Real.one_le_exp (by positivity)
    rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by simp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : (((JJ N + 1) * (JJ N + 2) : ℕ) : ℝ) ≤ 6 * Real.exp (32 * yy N) := by
      have h6 : Real.exp (32 * yy N) = (JJ N : ℝ) * JJ N := by rw [JJ_eq, ← Real.exp_add]; congr 1; ring
      rw [h6]; push_cast; nlinarith
    calc _ ≤ 6 * Real.exp (32 * yy N) * Real.exp (-(36 * yy N)) := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ = 6 * Real.exp (32 * yy N + -(36 * yy N)) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
  calc _ ≤ (((JJ N + 1) * (JJ N + 2) : ℕ) : ℝ≥0∞) * (ENNReal.ofReal F.Cg * (ENNReal.ofReal (Real.exp (-(36 * yy N))) * F.Ce)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (F.etaF_le hα hu1 hu2))
    _ = (((JJ N + 1) * (JJ N + 2) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(36 * yy N))) * (ENNReal.ofReal F.Cg * F.Ce) := by ring
    _ ≤ 6 * ENNReal.ofReal (Real.exp (-(yy N / 4))) * (ENNReal.ofReal F.Cg * F.Ce) := mul_le_mul' h4 le_rfl
    _ = ENNReal.ofReal (Real.exp (-(yy N / 4))) * (6 * (ENNReal.ofReal F.Cg * F.Ce)) := by ring
    _ ≤ _ := mul_le_mul' le_rfl (by unfold Cf; exact le_add_self)

end CriticalFK.P1744
