import CriticalFK.P1401Assemble
import CriticalFK.P395LiftEntropy

/-! P1401: the costs over one spaced list of levels are paid by one lift entropy. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set InformationTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P1401
open I01 F14 S19 P577

variable {c : S20.ScaleParameters} {buffers : S19.Buffers}
  {s : ℕ → S20.LargeParameters} {interval : ℕ → ℕ}

/-- The independent reference of the lift. -/
abbrev base (c : S20.ScaleParameters) (s : S20.LargeParameters) (interval : ℕ) :
    Measure (HelperSample × (Fin c.moment → ℤ)) :=
  S20.addressReference (helperLaw c.moment s.p) (mainCandidates c s interval) c.moment

theorem lift_cost (hs : S20.AdmissibleSequence c s) (hf : PersistentFailure c buffers s interval) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ᶠ n in atTop, (mainCandidates c (s n) (interval n)).Nonempty ∧
      klDiv (S20.liftedLaw c (helperExperiment c buffers s interval) n) (base c (s n) (interval n)) ≤
        ENNReal.ofReal (c₀ * (s n).N) := by
  obtain ⟨C₁,hC,h⟩ := P574.liftFacts c buffers s interval hs hf
  have hv := P398.valid_facts hs.1
  have hfe : 0 < c.failureExponent := hs.1.2.2.2.2.2.1
  have hb : 0 < c.exponents.b - 1 := by linarith [hv.2.1]
  refine ⟨c.failureExponent + c.moment * (C₁ + (c.exponents.b - 1)), by positivity, ?_⟩
  filter_upwards [h, hs.2.2.2.1.eventually_ge_atTop 1] with n ⟨h1,h2,h3,h4⟩ hN
  have hN' : (1:ℝ) ≤ (s n).N := by exact_mod_cast hN
  set E := helperExperiment c buffers s interval
  have hPE : helperLaw c.moment (s n).p (S20.liftEvent c E n) ≠ 0 :=
    ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le h4).ne'
  have hne : ∀ x ∈ S20.liftEvent c E n, (E.bad n x).Nonempty := fun x hx => by
    have : (0:ℝ) < ((E.bad n x).card : ℝ) := (Real.exp_pos _).trans hx
    exact Finset.card_pos.mp (by exact_mod_cast this)
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hPE
  have hcn : (E.candidates n).Nonempty := (hne x hx).mono (h2 x)
  refine ⟨hcn,(P395.U10_3_liftEntropy_of (helperLaw c.moment (s n).p) (S20.liftEvent c E n)
    (E.bad n) (E.candidates n) c.moment (c.failureExponent * (s n).N) .of_discrete
    (fun _ => .of_discrete) hcn h2 hne (by positivity) (by simpa [neg_mul] using h4)).2.trans ?_⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have hc0 : (0:ℝ) < (E.candidates n).card := by exact_mod_cast Finset.card_pos.2 hcn
  have h5 : Real.log (E.candidates n).card ≤ (C₁ + (c.exponents.b - 1)) * (s n).N := by
    rw [Real.log_le_iff_le_exp hc0]
    refine h3.trans ?_
    rw [add_mul, Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have := Real.add_one_le_exp (C₁ * (s n).N)
    nlinarith
  have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) c.moment)
  linarith

/-- Spacing after which the outer helper cut fits inside the next inner one. -/
theorem spacing (hc : c.Valid) {e : PassageCase} (hv : e.Valid c.moment) :
    ∃ m : ℕ, 0 < m ∧ ∀ (s : S20.LargeParameters) (i j : ℤ), j + m ≤ i →
      Below e (levelTime c s i) (levelTime c s j) := by
  obtain ⟨h1,h2,h3,h4,-⟩ := hv.1
  have hR : (2:ℝ) ≤ c.shellRatio := by exact_mod_cast hc.2.2.2.2.2.2.2
  have hl : Real.log 2 ≤ Real.log c.shellRatio := Real.log_le_log (by norm_num) hR
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3' : (0:ℝ) < e.regime.helperEta := by exact_mod_cast h3
  have h1' : (0:ℝ) < e.regime.eta := by exact_mod_cast h1
  have h4' : (0:ℝ) < e.regime.helperOuter := by exact_mod_cast h3.trans h4
  have hb : (0:ℝ) < e.regime.outerBefore := by exact_mod_cast h1.trans (h2.trans_le (min_le_left _ _))
  have ha : (0:ℝ) < e.regime.outerAfter := by exact_mod_cast h1.trans (h2.trans_le (min_le_right _ _))
  obtain ⟨m,hm⟩ := exists_nat_ge (e.regime.helperOuter / e.regime.helperEta / Real.log 2 : ℝ)
  refine ⟨m+1,m.succ_pos,fun s i j hij => ?_⟩
  set r := levelTime c s j with hr
  set r' := levelTime c s i with hr'
  have hT : (0:ℝ) ≤ s.T := by unfold S20.LargeParameters.T; positivity
  have hr0 : 0 ≤ r := mul_nonneg hT (Real.exp_pos _).le
  have hd : (m:ℝ) + 1 ≤ i - j := by
    have : ((j + (m+1 : ℕ) : ℤ) : ℝ) ≤ i := by exact_mod_cast hij
    push_cast at this; linarith
  have e1 : r' = r * Real.exp (-(Real.log c.shellRatio * (i - j))) := by
    simp only [hr, hr', levelTime, S20.tangentTime]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have h5 : e.regime.helperOuter / e.regime.helperEta ≤ Real.exp (Real.log c.shellRatio * (i - j)) := by
    rw [div_le_iff₀ hl2] at hm
    have := Real.add_one_le_exp (Real.log c.shellRatio * (i - j))
    have h7 : (m:ℝ) * Real.log 2 ≤ Real.log c.shellRatio * (i - j) := by
      rw [mul_comm]
      exact mul_le_mul hl (by linarith) (Nat.cast_nonneg _) (hl2.le.trans hl)
    linarith
  have h6 : (e.regime.helperOuter : ℝ) * r' ≤ e.regime.helperEta * r := by
    rw [e1, Real.exp_neg]
    rw [div_le_iff₀ h3'] at h5
    have hx := Real.exp_pos (Real.log c.shellRatio * ((i:ℝ) - j))
    calc _ = r * (e.regime.helperOuter / Real.exp (Real.log c.shellRatio * ((i:ℝ) - j))) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ r * e.regime.helperEta := by
          refine mul_le_mul_of_nonneg_left ?_ hr0
          rw [div_le_iff₀ hx]; linarith
      _ = _ := mul_comm _ _
  have h8 : r' ≤ r := by
    rw [e1]
    refine mul_le_of_le_one_right hr0 (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ Real.log c.shellRatio * ((i:ℝ) - j) :=
      mul_nonneg (hl2.le.trans hl) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  refine ⟨fun b => ?_,?_,?_⟩
  · unfold outerCut
    refine Nat.floor_le_floor (mul_le_mul_of_nonneg_left h8 ?_)
    split_ifs
    · exact ha.le
    · exact hb.le
  · unfold helperInner
    exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left h8 h3'.le)
  · unfold helperOuterCut helperInner
    exact Nat.floor_le_floor h6

lemma hist_section {Ω T A B : Type*} (X : ℕ → Ω × T → A) (Y : ℕ → Ω × T → B) (n : ℕ) (x : Ω) (t : T) :
    hist X Y n (x,t) = hist (fun j x => X j (x,t)) (fun j x => Y j (x,t)) n x := by
  induction n with
  | zero => rfl
  | succ n ih => unfold hist; rw [ih]

/-- One spaced list of levels, from small to large units. -/
theorem list_cost {Λ : Measure (HelperSample × (Fin c.moment → ℤ))} [IsProbabilityMeasure Λ]
    {q : S20.LargeParameters} {interval : ℕ} (hq : 0 < q.p)
    (hne : (mainCandidates c q interval).Nonempty) {e : PassageCase} (hv : e.Valid c.moment)
    (a : Fin c.moment) (n : ℕ) (φ : ℕ → ℤ)
    (h : ∀ i j, i < j → j < n → Below e (levelTime c q (φ i)) (levelTime c q (φ j))) :
    ∑ j ∈ Finset.range n, cost Λ q e a (φ j) ≤ klDiv Λ (base c q interval) := by
  have i0 := P574.finite_probability q.p
  have i1 := P574.helper_probability c.moment q.p
  have i2 := P395.tupleUniform_prob hne c.moment
  have i3 : IsProbabilityMeasure (base c q interval) := by
    unfold base S20.addressReference; infer_instance
  refine chain_le Λ (base c q interval) (fun j => priorLevel c q e a (φ j))
    (fun j => fillLevel c q e a (φ j)) rawFill n fun j hj => ?_
  refine cond_prod _ _ _ _ _ fun t => ?_
  have h1 := level_cond (a := a) (t := t) (g := testGrid c q) hq hv
    (fun j => levelTime c q (φ j)) (fun j => levelPerimeter c q (φ j)) j fun i hi => h i j hi hj
  simp only [hist_section]
  exact h1

end CriticalFK.P1401
