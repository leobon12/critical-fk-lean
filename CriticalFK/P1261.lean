import CriticalFK.P511Plan

/-! P1261: the finite-prefix/address lift is bounded by its raw product reference
(`P511.Gap1`). On the lift event the bad set is a nonempty subset of the candidates, hence
its uniform tuple law is at most `K^d` times the uniform tuple law of the `K` candidates. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace CriticalFK.P1261

section General
variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
  [Countable A] [MeasurableSingletonClass A]

theorem tupleUniform_le {s t : Finset A} (hs : s.Nonempty) (hst : s ⊆ t) (d : ℕ) :
    S20.tupleUniform s d ≤ ((t.card : ℝ≥0∞) ^ d) • S20.tupleUniform t d := by
  classical
  have ht : (t.card : ℝ≥0∞) ≠ 0 := by simpa using (hs.mono hst).ne_empty
  rw [P395.tupleUniform_eq, P395.tupleUniform_eq,
    ← withDensity_smul _ (Measurable.of_discrete)]
  refine withDensity_mono (Eventually.of_forall fun a => ?_)
  simp only [P395.tupleDensity, Pi.smul_apply, smul_eq_mul]
  by_cases h : ∀ i, a i ∈ s
  · have h' : ∀ i, a i ∈ t := fun i => hst (h i)
    rw [ite_eq_left h, ite_eq_left h', ENNReal.mul_inv_cancel (pow_ne_zero _ ht) (by finiteness)]
    refine ENNReal.inv_le_one.2 (one_le_pow₀ ?_)
    exact_mod_cast hs.card_pos
  · rw [ite_eq_right h]; exact zero_le

theorem lift_le {P : Measure X} [IsProbabilityMeasure P] {E : Set X} (hE : MeasurableSet E)
    {bad : X → Finset A} (hbad : ∀ a, MeasurableSet {x | a ∈ bad x}) {t : Finset A}
    (hsub : ∀ x, bad x ⊆ t) (hne : ∀ x ∈ E, (bad x).Nonempty) (d : ℕ) :
    S20.badAddressLift P E bad d ≤
      ((P E)⁻¹ * (t.card : ℝ≥0∞) ^ d) • P.prod (S20.tupleUniform t d) := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [S20.badAddressLift, Measure.bind_apply hs (P395.measurable_lift_kernel hbad).aemeasurable,
    S20.conditioned, lintegral_smul_measure, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_assoc, Measure.prod_apply hs, ← lintegral_const_mul' ((t.card : ℝ≥0∞) ^ d) _ (by finiteness)]
  refine mul_le_mul' le_rfl ?_
  refine (setLIntegral_mono' hE fun x hx => ?_).trans (setLIntegral_le_lintegral E _)
  rw [Measure.map_apply measurable_prodMk_left hs]
  exact tupleUniform_le (hne x hx) (hsub x) d _

end General

/-- Collecting the constants. -/
theorem constants_le {f b C₁ : ℝ} {C₀ : ℝ≥0∞} (hC₁ : 0 < C₁) (hC₀ : C₀ < ∞) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N K : ℕ) (q : ℝ≥0∞), (K : ℝ) ≤ C₁ * Real.exp (b * N) →
      ENNReal.ofReal (Real.exp (-f * N)) ≤ q →
      q⁻¹ * (K : ℝ≥0∞) ^ d * C₀ ≤ ENNReal.ofReal (Real.exp (C * (N + 1))) := by
  set l := |Real.log C₁|
  set m := |Real.log (C₀.toReal + 1)|
  refine ⟨|f| + d * (l + |b|) + m + 1, by positivity, fun N K q hK hq => ?_⟩
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have h1 : q⁻¹ ≤ ENNReal.ofReal (Real.exp (f * N)) := by
    refine (ENNReal.inv_le_inv.2 hq).trans_eq ?_
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
    congr 2; ring
  have h2 : (K : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (l + b * N)) := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal (hK.trans ?_)
    rw [Real.exp_add]
    gcongr
    calc C₁ = Real.exp (Real.log C₁) := (Real.exp_log hC₁).symm
      _ ≤ _ := Real.exp_le_exp.2 (le_abs_self _)
  have h3 : C₀ ≤ ENNReal.ofReal (Real.exp m) := by
    rw [← ENNReal.ofReal_toReal hC₀.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp : 0 < C₀.toReal + 1 := by positivity
    calc C₀.toReal ≤ C₀.toReal + 1 := by linarith
      _ = Real.exp (Real.log (C₀.toReal + 1)) := (Real.exp_log hp).symm
      _ ≤ _ := Real.exp_le_exp.2 (le_abs_self _)
  calc q⁻¹ * (K : ℝ≥0∞) ^ d * C₀
      ≤ ENNReal.ofReal (Real.exp (f * N)) * ENNReal.ofReal (Real.exp (l + b * N)) ^ d *
          ENNReal.ofReal (Real.exp m) := by gcongr
    _ = ENNReal.ofReal (Real.exp (f * N + d * (l + b * N) + m)) := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity), ← Real.exp_nat_mul, ← Real.exp_add,
          ← Real.exp_add]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have e1 : f * N ≤ |f| * N := by gcongr; exact le_abs_self f
        have e2 : (d : ℝ) * (l + b * N) ≤ d * (l + |b| * N) := by
          gcongr; exact le_abs_self b
        have p1 : 0 ≤ |f| := abs_nonneg f
        have p2 : 0 ≤ (d : ℝ) * l * N := by positivity
        have p3 : 0 ≤ (d : ℝ) * |b| := by positivity
        have p4 : 0 ≤ m * N := by positivity
        nlinarith

theorem Gap1_of : CriticalFK.P511.Gap1 := by
  intro c E h
  obtain ⟨-, hP, ⟨C₁, hC₁, hcand⟩, hfail, C₀, hC₀, hraw⟩ := h
  obtain ⟨C, hC, hb⟩ := constants_le (f := c.failureExponent) (b := c.exponents.b - 1)
    hC₁ hC₀ c.moment
  refine ⟨C, hC, fun n => ?_⟩
  have := (hP n).1
  obtain ⟨hsub, hcard, -, -⟩ := hcand n
  have hlift := lift_le (P := E.original n) (E := S20.liftEvent c E n) (MeasurableSet.of_discrete)
    (hP n).2.2 hsub (fun x hx => Finset.card_pos.mp (by
      exact_mod_cast (Real.exp_pos _).trans hx)) c.moment
  have hm : Measurable (P511.prefixReading E n) := Measurable.of_discrete
  have hraw' : (E.original n).map (P511.prefixReading E n) ≤
      C₀ • P511.prefixReference (E.parameters n).p := hraw n
  have hc := hb _ _ _ hcard (hfail n)
  set q := (E.original n (S20.liftEvent c E n))⁻¹ * ((E.candidates n).card : ℝ≥0∞) ^ c.moment
  set ν := S20.tupleUniform (E.candidates n) c.moment
  have hf : Measurable (Prod.map (P511.prefixReading E n) (id : (Fin c.moment → ℤ) → _)) :=
    hm.prodMap measurable_id
  calc (S20.liftedLaw c E n).map (fun z => (P511.prefixReading E n z.1, z.2))
      ≤ (q • (E.original n).prod ν).map (Prod.map (P511.prefixReading E n) id) :=
        Measure.map_mono hlift hf
    _ = q • ((E.original n).map (P511.prefixReading E n)).prod ν := by
        rw [Measure.map_smul, ← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id]
        exact hf.aemeasurable
    _ ≤ q • (C₀ • P511.prefixReference (E.parameters n).p).prod ν := by
        gcongr
    _ = (q * C₀) • P511.prefixAddressReference c E n := by
        rw [Measure.prod_smul_left, smul_smul, P511.prefixAddressReference]
    _ ≤ _ := by gcongr

end CriticalFK.P1261
