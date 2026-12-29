import CriticalFK.I01StatementsActual11Gain

/-! Glue: L11.12 and (11.20) for the actual codes from the bound for one plan, the
validity of the plans, the sum of the payments and the deterministic gain. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.I01

namespace I03Gain

theorem uniform_add {a b : ℕ → ℝ} (k : ℝ) (hk : 0 ≤ k) (ha : S21.UniformError a)
    (hb : S21.UniformError b) : S21.UniformError fun n => k * a n + 2 * b n :=
  ⟨fun n => add_nonneg (mul_nonneg hk (ha.1 n)) (mul_nonneg zero_le_two (hb.1 n)), by
    simpa using (ha.2.const_mul k).add (hb.2.const_mul 2)⟩

/-- Two properties of all codes give a third one with a linear change of the errors. -/
theorem forCodes_and {c : S20.ScaleParameters} {h : ℕ} {ε base slope : ℝ}
    {Q₁ Q₂ Q : ℝ → (f : AddressFrame c.moment) → S22.AddressFamily → Prop} (k : ℝ) (hk : 0 ≤ k)
    (h₁ : ForCodes c h ε base slope Q₁) (h₂ : ForCodes c h ε base slope Q₂)
    (H : ∀ (x y : ℝ) (f : AddressFrame c.moment) (w : TagTable c.moment f.scales.J) δ,
      0 ≤ x → 0 ≤ y → 0 ≤ f.scales.N → f.scales.R = c.shellRatio →
      Q₁ x f (f.family w δ) → Q₂ y f (f.family w δ) → Q (k*x+2*y) f (f.family w δ)) :
    ForCodes c h ε base slope Q := by
  intro s K η hs hK hη
  obtain ⟨a, ha, h₁⟩ := h₁ s K η hs hK hη
  obtain ⟨b, hb, h₂⟩ := h₂ s K η hs hK hη
  refine ⟨_, uniform_add k hk ha hb, ?_⟩
  filter_upwards [h₁, h₂] with n h₁ h₂ interval φ hφ U hU
  intro f w hw δ
  exact H (a n) (b n) f w δ (ha.1 n) (hb.1 n) (Nat.cast_nonneg (α := ℝ) (s n).N) rfl
    (h₁ interval φ hφ U hU w hw δ) (h₂ interval φ hφ U hU w hw δ)

theorem V_nonneg (F : S22.AddressFamily) (n : ℕ) (c : F.Code n) : 0 ≤ F.V n c :=
  mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

/-- One plan with an extra factor: its exponent is moved into the total exponent. -/
theorem move {x u v t : ℝ} {m p : ℝ≥0∞} (h : m ≤ ENNReal.ofReal (Real.exp x) * p)
    (hx : x + u ≤ t + v) : m * ENNReal.ofReal (Real.exp u) ≤
      ENNReal.ofReal (Real.exp t) * (ENNReal.ofReal (Real.exp v) * p) := by
  calc m * ENNReal.ofReal (Real.exp u)
      ≤ (ENNReal.ofReal (Real.exp x) * p) * ENNReal.ofReal (Real.exp u) := mul_le_mul' h le_rfl
    _ = ENNReal.ofReal (Real.exp (x+u)) * p := by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
    _ ≤ ENNReal.ofReal (Real.exp (t+v)) * p :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx)) le_rfl
    _ = _ := by rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]

/-- The sum over exact choices, when the exponent is the same for all of them. -/
theorem sum_le {I : Type*} [Fintype I] {M P : I → ℝ≥0∞} {T z : ℝ}
    (h : ∀ i, M i ≤ ENNReal.ofReal (Real.exp T) * P i)
    (hP : ∑ i, P i ≤ ENNReal.ofReal (Real.exp z)) :
    ∑ i, M i ≤ ENNReal.ofReal (Real.exp (T+z)) := by
  calc ∑ i, M i ≤ ∑ i, ENNReal.ofReal (Real.exp T) * P i := Finset.sum_le_sum fun i _ => h i
    _ = ENNReal.ofReal (Real.exp T) * ∑ i, P i := by rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (Real.exp T) * ENNReal.ofReal (Real.exp z) := mul_le_mul' le_rfl hP
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

theorem gain_le (F : S22.AddressFamily) (lambda θ : ℝ) (n : ℕ) (c : F.Code n)
    (i : Fin (F.assignments n c)) : F.gain lambda θ n c ≤
      (F.plan n c i).profit + (F.plan n c i).shellProfit lambda θ := by
  unfold S22.AddressFamily.gain
  rw [ite_eq_right (Nat.pos_iff_ne_zero.mp i.pos)]
  exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩

theorem total_eq {d : ℕ} (f : AddressFrame d) (w : TagTable d f.scales.J) (δ : ℕ × ℕ × ℕ)
    (R : ℕ) (hR : f.scales.R = R) (hlog : 0 < Real.log R) (c : (f.family w δ).Code 0) :
    (c.total ((f.family w δ).depth 0) : ℝ) = (f.family w δ).V 0 c / Real.log R := by
  have h : ((f.family w δ).R : ℝ) = R := by exact_mod_cast hR
  unfold S22.AddressFamily.V
  rw [h, mul_div_cancel_left₀ _ hlog.ne']

end I03Gain
open I03Gain

/-- L11.12, pp.208--209. -/
theorem L11_12_actual_of (hJ : JointLaminarBound_shifted) (hV : PlansValid_actual)
    (hP : PaymentSum_actual) : L11_12_actual := by
  intro ξ e B Cb aPlus bMinus lambda θ β A a hB hs hA ha
  obtain ⟨l0, l1, l2, l3, l4⟩ := hs
  obtain ⟨κ, hκ, hκ1, hV⟩ := hV ξ e B Cb aPlus bMinus hB
  obtain ⟨C₁, c₂, hC₁, hc₂, R₁, hR₁, hJ⟩ := hJ lambda θ β A a κ l0 l1 l2 l3 l4 hA ha hκ hκ1
  refine ⟨C₁, hC₁, R₁, hR₁, fun d R hR => ?_⟩
  obtain ⟨C₀, r₀, hC₀, _, hJ⟩ := hJ R hR
  intro ε base slope hε h
  have hR64 : 64 ≤ R := hR₁.trans hR
  have hlog : 0 < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  refine forCodes_and 0 le_rfl (hV d R hR64 ε base slope r₀ hε h)
    (hP ξ e B Cb aPlus bMinus θ c₂ C₀ hB (by linarith) (by linarith) hc₂ hC₀ d R hR64
      ε base slope hε h) ?_
  intro x y f w δ hx hy hN hfR h1 h2 c hc
  have hN' := add_nonneg hN (V_nonneg (f.family w δ) 0 c)
  have htot := total_eq f w δ R hfR hlog c
  refine (sum_le (T := -(f.family w δ).gain lambda θ 0 c +
    C₁ * (f.family w δ).V 0 c / Real.log R) (fun i => ?_) (h2 c hc)).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hy hN'])))
  obtain ⟨hpR, hval, hw, _, _, _⟩ := h1 c hc i
  have hw' : ((f.family w δ).windows 0 : ℝ) ≤ (f.family w δ).V 0 c / Real.log R := by
    rw [← htot]; exact_mod_cast hw
  have e1 := mul_le_mul_of_nonneg_left hw' hC₁.le
  have e2 := gain_le (f.family w δ) lambda θ 0 c i
  have h0 := move (u := 0) (v := C₀ * (((f.family w δ).chunks 0 : ℝ) + (f.family w δ).forced 0))
    (t := -(f.family w δ).gain lambda θ 0 c + C₁ * (f.family w δ).V 0 c / Real.log R)
    (hJ _ _ _ _ _ _ _ f.offset hpR hval) (by rw [mul_div_assoc]; linarith)
  simpa using h0

/-- (11.20), p.210. -/
theorem E11_20_actual_of (hJ : JointLaminarBound_shifted) (hV : PlansValid_actual)
    (hP : PaymentSum_actual) (hG : CodeGain_actual) : E11_20_actual := by
  intro ξ e B Cb aPlus bMinus lambda θ β A a Cshell hB hs hA ha hsh
  obtain ⟨l0, l1, l2, l3, l4⟩ := hs
  obtain ⟨κ, hκ, hκ1, hV⟩ := hV ξ e B Cb aPlus bMinus hB
  obtain ⟨C₁, c₂, hC₁, hc₂, R₁, hR₁, hJ⟩ := hJ lambda θ β A a κ l0 l1 l2 l3 l4 hA ha hκ hκ1
  obtain ⟨C₂, hC₂, hG⟩ := hG ξ e B Cb aPlus bMinus lambda θ β hB ⟨l0,l1,l2,l3,l4⟩
  refine ⟨C₁+C₂+Cshell, by linarith, fun d => ?_⟩
  obtain ⟨C, hC, R₂, hR₂, hG⟩ := hG d
  refine ⟨C, hC, max R₁ R₂, le_max_of_le_left hR₁, fun R hR => ?_⟩
  obtain ⟨C₀, r₀, hC₀, _, hJ⟩ := hJ R ((le_max_left _ _).trans hR)
  intro ε base slope Cpath hε h
  have hR64 : 64 ≤ R := hR₁.trans ((le_max_left _ _).trans hR)
  have hlog : 0 < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  refine forCodes_and |Cpath| (abs_nonneg _) (hV d R hR64 ε base slope r₀ hε h)
    (forCodes_and (Q := fun y f F => ∀ c ∈ F.keep 0,
        (∀ i, F.cost lambda 0 c ≤ (F.plan 0 c i).profit + (F.plan 0 c i).shellProfit lambda θ +
          lambda * Real.log R / 2 * (F.auxiliary 0 c i).K + 2 * f.scales.N +
          C * (ε + (R:ℝ)⁻¹) * (f.scales.N + F.V 0 c) +
          C₂ * F.V 0 c / Real.log R + y * (f.scales.N + F.V 0 c)) ∧
        ∑ i, ENNReal.ofReal (Real.exp (C₀ * ((F.chunks 0 : ℝ) + F.forced 0))) *
            (F.plan 0 c i).forcedPayment θ c₂ ≤
          ENNReal.ofReal (Real.exp (y * (f.scales.N + F.V 0 c)))) 1 zero_le_one
      (hG R ((le_max_right _ _).trans hR) ε base slope hε h)
      (hP ξ e B Cb aPlus bMinus θ c₂ C₀ hB (by linarith) (by linarith) hc₂ hC₀ d R hR64
        ε base slope hε h) ?_) ?_
  · intro x y f w δ hx hy hN _ h1 h2 c hc
    have hN' := add_nonneg hN (V_nonneg (f.family w δ) 0 c)
    refine ⟨fun i => (h1 c hc i).trans (by nlinarith [mul_nonneg hy hN']),
      (h2 c hc).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))⟩
    nlinarith [mul_nonneg hy hN', mul_nonneg hx hN']
  · intro x y f w δ hx hy hN hfR h1 h2 c hc
    obtain ⟨hcost, hpay⟩ := h2 c hc
    have hV0 := V_nonneg (f.family w δ) 0 c
    have htot := total_eq f w δ R hfR hlog c
    refine (sum_le (T := -(f.family w δ).cost lambda 0 c + 2 * f.scales.N +
      C * (ε + (R:ℝ)⁻¹) * (f.scales.N + (f.family w δ).V 0 c) +
      (C₁+C₂+Cshell) * (f.family w δ).V 0 c / Real.log R +
      (|Cpath| * x + y) * (f.scales.N + (f.family w δ).V 0 c)) (fun i => ?_) hpay).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))
    obtain ⟨hpR, hval, hw, hK, hent, _⟩ := h1 c hc i
    refine move (hJ _ _ _ _ _ _ _ f.offset hpR hval) ?_
    have hw' : ((f.family w δ).windows 0 : ℝ) ≤ (f.family w δ).V 0 c / Real.log R := by
      rw [← htot]; exact_mod_cast hw
    have hK' : (((f.family w δ).auxiliary 0 c i).K : ℝ) ≤
        (f.family w δ).V 0 c / Real.log R := le_trans (by exact_mod_cast hK) hw'
    have hlR : Real.log ((f.family w δ).R : ℝ) = Real.log R := by
      have : ((f.family w δ).R : ℝ) = R := by exact_mod_cast hfR
      rw [this]
    have e1 := mul_le_mul_of_nonneg_left hw' hC₁.le
    have e2 := mul_le_mul_of_nonneg_left hK' hsh
    have e3 : Cpath * ((f.family w δ).auxiliary 0 c i).entries ≤
        |Cpath| * x * (f.scales.N + (f.family w δ).V 0 c) := by
      calc _ ≤ |Cpath| * (((f.family w δ).auxiliary 0 c i).entries : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
        _ ≤ |Cpath| * (x * f.scales.N) := mul_le_mul_of_nonneg_left hent (abs_nonneg _)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hx)
            (abs_nonneg _)
    have e4 := hcost i
    have e5 : (C₁+C₂+Cshell) * (f.family w δ).V 0 c / Real.log R =
        C₁ * ((f.family w δ).V 0 c / Real.log R) + C₂ * (f.family w δ).V 0 c / Real.log R +
          Cshell * ((f.family w δ).V 0 c / Real.log R) := by ring
    rw [hlR, e5]
    nlinarith

end CriticalFK.I01
