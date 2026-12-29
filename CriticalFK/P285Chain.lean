import CriticalFK.P285Law
import CriticalFK.P285Poisson

/-! P285, 10: the integrand of `Q3_chain_limit` under `chainBy` as an integral over the Poisson sequence `chainLaw`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P285
open CriticalFK.S41

/-- All beads have positive finite lengths. -/
def Nic (γ : ℝ) (r : RawChain HField) : Prop := ∀ n p, r n = some p → Good γ p.2

/-- `laplace` with the measurable state and sums in `ℝ≥0∞`. -/
def lapl (γ : ℝ) (t : Side) (g : BeadTest) (r : RawChain HField) : ℝ :=
  Real.exp (-(∑' m, (r m).elim 0 fun p => ENNReal.ofReal (g.fn ((chainStart γ r t m).toReal, st γ p.2))).toReal)

theorem laplace_eq {γ : ℝ} {r : RawChain HField} (H : Nic γ r) (t : Side) (g : BeadTest) :
    laplace γ t g r = lapl γ t g r := by
  unfold laplace lapl
  rw [ENNReal.tsum_toReal_eq fun m => by cases r m <;> simp]
  congr 2
  refine tsum_congr fun m => ?_
  cases h : r m with
  | none => simp
  | some p =>
    simp only [Option.elim_some]
    rw [state_eq_st (H m p h), ENNReal.toReal_ofReal (g.nonneg _)]

theorem lab_eq (r : RawChain HField) (n : ℕ) : lab r n = (r n).elim 0 Prod.fst := by unfold lab; cases r n <;> rfl
theorem fieldAt_eq (r : RawChain HField) (n : ℕ) : fieldAt r n = (r n).elim 0 Prod.snd := by unfold fieldAt; cases r n <;> rfl

theorem measurable_lab (n : ℕ) : Measurable fun r : RawChain HField => lab r n := by
  simp only [lab_eq]; exact (S04J0.measurable_elim 0 measurable_fst).comp (measurable_pi_apply n)
theorem measurable_fieldAt (n : ℕ) : Measurable fun r : RawChain HField => fieldAt r n := by
  simp only [fieldAt_eq]; exact (S04J0.measurable_elim 0 measurable_snd).comp (measurable_pi_apply n)
theorem measurableSet_isSome (n : ℕ) : MeasurableSet {r : RawChain HField | (r n).isSome} := by
  have h : Measurable fun r : RawChain HField => (r n).elim (0 : ℝ) fun _ => 1 :=
    (S04J0.measurable_elim 0 measurable_const).comp (measurable_pi_apply n)
  have e : {r : RawChain HField | (r n).isSome} = (fun r : RawChain HField => (r n).elim (0 : ℝ) fun _ => 1) ⁻¹' {1} := by
    ext r; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]; cases r n <;> simp
  rw [e]; exact h (measurableSet_singleton _)

theorem measurable_chainStart (γ : ℝ) (t : Side) (m : ℕ) : Measurable fun r : RawChain HField => chainStart γ r t m :=
  Measurable.tsum fun j => Measurable.ite ((measurableSet_isSome j).inter (measurableSet_lt (measurable_lab j) (measurable_lab m)))
    ((measurable_len γ t).comp (measurable_fieldAt j)) measurable_const

theorem measurable_test (g : BeadTest) : Measurable fun p : ℝ × S04.DiskState => g.fn p := by
  have h1 : Continuous fun p : S04.DiskState × ℝ => g.fn (p.2 , p.1) := g.cont.comp continuous_swap
  have e : (fun p : ℝ × S04.DiskState => g.fn p) = fun p => tst g p.2 (p.1, (0, 1)) := by
    funext p
    rw [tst_apply]
    congr 1
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact (P130.shift_zero _).symm
    · show p.2.2.1 = ((1 : ℝ) ^ 2).toNNReal • p.2.2.1; simp
    · show p.2.2.2 = (1 : ℝ).toNNReal • p.2.2.2; simp
  rw [e]
  exact measurable_eval.comp (((measurable_tst g).comp measurable_snd).prodMk (measurable_fst.prodMk measurable_const))

theorem measurable_lapl (γ : ℝ) (t : Side) (g : BeadTest) : Measurable (lapl γ t g) := by
  refine Real.measurable_exp.comp (Measurable.neg (Measurable.ennreal_toReal (Measurable.tsum fun m => ?_)))
  have e : (fun r : RawChain HField => (r m).elim 0 fun p => ENNReal.ofReal (g.fn ((chainStart γ r t m).toReal, st γ p.2))) =
      fun r => if (r m).isSome then ENNReal.ofReal (g.fn ((chainStart γ r t m).toReal, st γ (fieldAt r m))) else 0 := by
    funext r; rw [fieldAt_eq]; cases r m <;> simp
  rw [e]
  exact Measurable.ite (measurableSet_isSome m) (((measurable_test g).comp ((measurable_chainStart γ t m).ennreal_toReal.prodMk
    ((measurable_st γ).comp (measurable_fieldAt m)))).ennreal_ofReal) measurable_const

theorem measurable_chainLen (γ : ℝ) (s : Side) : Measurable (chainLen γ s) :=
  Measurable.tsum fun n => (S04J0.measurable_elim 0 ((measurable_len γ s).comp measurable_snd)).comp (measurable_pi_apply n)

theorem measurable_upTo : Measurable (upTo (1 : ℝ) : RawChain HField → RawChain HField) :=
  measurable_pi_iff.2 fun n => Measurable.ite (measurableSet_le (measurable_lab n) measurable_const) (measurable_pi_apply n)
    measurable_const

/-- The map in the definition of `chainBy`. -/
def fit (γ : ℝ) (s : Side) (T : ℝ) (r : RawChain HField) : RawChain HField := setChainLen γ s T (upTo 1 r)

theorem measurable_fit (γ : ℝ) (s : Side) (T : ℝ) : Measurable (fit γ s T) := by
  refine Measurable.comp (g := setChainLen γ s T) (measurable_pi_iff.2 fun n => ?_) measurable_upTo
  have e : (fun r : RawChain HField => setChainLen γ s T r n) = fun r => if (r n).isSome then
      some (lab r n, shift (fieldAt r n) (2 / γ * Real.log (T / (chainLen γ s r).toReal))) else none := by
    funext r; rw [fieldAt_eq, lab_eq]; unfold setChainLen RawChain.map; cases r n <;> rfl
  rw [e]
  refine Measurable.ite (measurableSet_isSome n) (measurable_some.comp ((measurable_lab n).prodMk ?_)) measurable_const
  exact P02.measurable_shift.comp ((measurable_fieldAt n).prodMk
    ((((measurable_chainLen γ s).ennreal_toReal.const_div T).log).const_mul _))

theorem fit_apply (γ : ℝ) (s : Side) (T : ℝ) (r : RawChain HField) (n : ℕ) : fit γ s T r n = (r n).elim none fun p =>
    if p.1 ≤ 1 then some (p.1, shift p.2 (2 / γ * Real.log (T / (chainLen γ s (upTo 1 r)).toReal))) else none := by
  unfold fit setChainLen RawChain.map
  generalize 2 / γ * Real.log (T / (chainLen γ s (upTo 1 r)).toReal) = c
  unfold upTo
  rw [lab_eq]
  cases r n with
  | none => simp
  | some p => by_cases h : p.1 ≤ 1 <;> simp [h]

/-- The coordinates of a chain. -/
abbrev cos (γ : ℝ) (g : BeadTest) (r : RawChain HField) : ℕ → Option (ℝ × Pt) := im (Prod.map id (co γ g)) r

theorem ln_cos (γ : ℝ) (g : BeadTest) (e : Side) (r : RawChain HField) (m : ℕ) :
    ln e (cos γ g r m) = (r m).elim 0 fun p => if p.1 ≤ 1 then (len γ e p.2).toReal else 0 := by
  unfold cos im
  cases r m with
  | none => rfl
  | some p =>
    show (if p.1 ≤ 1 then pr e (sideLens γ p.2) else 0) = _
    rw [pr_sideLens]; rfl

theorem chainLen_fit {γ T : ℝ} (hγ : 0 < γ) (g : BeadTest) {s : Side} {r : RawChain HField} (H : Nic γ r)
    (hR : 0 < T / (chainLen γ s (upTo 1 r)).toReal) (e : Side) : chainLen γ e (fit γ s T r) =
      ENNReal.ofReal (T / (chainLen γ s (upTo 1 r)).toReal) * tot fun m => ln e (cos γ g r m) := by
  unfold chainLen tot
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun m => ?_
  beta_reduce
  rw [fit_apply, ln_cos]
  cases h : r m with
  | none => simp
  | some p =>
    by_cases h1 : p.1 ≤ 1
    · simp only [Option.elim_some, h1, ite_true]
      rw [len_shift, exp_const hγ hR, ENNReal.ofReal_toReal (H m p h e).2.ne]
      rfl
    · simp [h1]

theorem chainLen_upTo {γ : ℝ} (g : BeadTest) {r : RawChain HField} (H : Nic γ r) (e : Side) :
    chainLen γ e (upTo 1 r) = tot fun m => ln e (cos γ g r m) := by
  unfold chainLen tot
  refine tsum_congr fun m => ?_
  beta_reduce
  rw [ln_cos]
  unfold upTo
  rw [lab_eq]
  cases h : r m with
  | none => simp
  | some p =>
    by_cases h1 : p.1 ≤ 1
    · simp only [Option.elim_some, h1, ite_true]; rw [ENNReal.ofReal_toReal (H m p h e).2.ne]
    · simp [h1]

theorem lb_cos (γ : ℝ) (g : BeadTest) (r : RawChain HField) (m : ℕ) : lb (cos γ g r m) = (r m).elim 0 Prod.fst := by
  unfold cos im; cases r m <;> rfl

theorem chainStart_fit {γ T : ℝ} (hγ : 0 < γ) (g : BeadTest) {s : Side} {r : RawChain HField} (H : Nic γ r)
    (hR : 0 < T / (chainLen γ s (upTo 1 r)).toReal) (t : Side) {m : ℕ} {p : ℝ × HField} (hp : r m = some p) (hp1 : p.1 ≤ 1) :
    chainStart γ (fit γ s T r) t m = ENNReal.ofReal (T / (chainLen γ s (upTo 1 r)).toReal) *
      bef (fun m => lb (cos γ g r m)) (fun m => ln t (cos γ g r m)) (lb (cos γ g r m)) := by
  unfold chainStart bef
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  beta_reduce
  rw [lab_eq, lab_eq, fieldAt_eq, fit_apply, fit_apply, lb_cos, lb_cos, ln_cos, hp]
  simp only [Option.elim_some, hp1, ite_true]
  cases h : r j with
  | none => simp
  | some q =>
    by_cases h1 : q.1 ≤ 1
    · simp only [Option.elim_some, h1, ite_true, Option.isSome_some, true_and]
      by_cases h2 : q.1 < p.1
      · simp only [h2, ite_true]
        rw [len_shift, exp_const hγ hR, ENNReal.ofReal_toReal (H j q h t).2.ne]
      · simp [h2]
    · simp [h1]

/-- **The integrand for one sample.** -/
theorem integrand_fit {γ T : ℝ} (hγ : 0 < γ) (hT : 0 < T) (g : BeadTest) (f : ℝ → ℝ) (b : ℝ) {s : Side} (t : Side)
    {r : RawChain HField} (H : Nic γ r) (h0 : 0 < chainLen γ s (upTo 1 r)) (h1 : chainLen γ s (upTo 1 r) < ⊤) :
    (chainLen γ s (upTo 1 r) ^ (-b)).toReal * (f (chainLen γ s.opp (fit γ s T r)).toReal * lapl γ t g (fit γ s T r)) =
      Ph f T (2 / γ) b s t (cos γ g r) := by
  have hR : 0 < T / (chainLen γ s (upTo 1 r)).toReal := div_pos hT (ENNReal.toReal_pos h0.ne' h1.ne)
  have e1 := chainLen_upTo g H s
  have e2 := chainLen_fit hγ g H hR s.opp
  have e3 : ∑' m, (fit γ s T r m).elim 0 (fun p => ENNReal.ofReal (g.fn ((chainStart γ (fit γ s T r) t m).toReal, st γ p.2))) =
      enr (2 / γ) (T / (chainLen γ s (upTo 1 r)).toReal) (fun m => lb (cos γ g r m)) (fun m => ln t (cos γ g r m))
        fun m => te (cos γ g r m) := by
    unfold enr
    refine tsum_congr fun m => ?_
    beta_reduce
    cases h : r m with
    | none => rw [fit_apply, h]; simp [cos, im, h, te]
    | some p =>
      by_cases hp : p.1 ≤ 1
      · have h2 := chainStart_fit hγ g H hR t h hp
        have h3 : te (cos γ g r m) = tst g (st γ p.2) := by
          unfold cos im; rw [h]; show (if p.1 ≤ 1 then tst g (st γ p.2) else 0) = _; rw [if_pos hp]
        rw [h3, h2, fit_apply, h]
        simp only [Option.elim_some, hp, ite_true]
        rw [tst_apply, st_shift, exp_const hγ hR, ENNReal.toReal_mul, ENNReal.toReal_ofReal hR.le]
        unfold par
        rw [mul_comm (T / _)]
      · have h3 : te (cos γ g r m) = 0 := by
          unfold cos im; rw [h]; show (if p.1 ≤ 1 then tst g (st γ p.2) else 0) = _; rw [if_neg hp]
        rw [h3, fit_apply, h]
        simp [hp]
  unfold Ph Val lapl
  rw [e3, e2, ← e1, ENNReal.toReal_mul, ENNReal.toReal_ofReal hR.le, mul_comm (T / _)]

end CriticalFK.P285
