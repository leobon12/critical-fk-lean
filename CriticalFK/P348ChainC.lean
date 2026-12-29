import CriticalFK.P348ChainB

/-! P348: the bound of one step of the chain. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348.Ch
open MoT.S03S2 S10 S15
variable {e : Env} {V : Type*} [MeasurableSpace V] {C : Ch e V} {M' : ℝ → ℝ} {mm : ℝ} {δ : ℝ≥0∞}

/-- The factor of one step, with the weight of the tilt. -/
def fac (C : Ch e V) (j : ℕ) (q : e.Q) (z : e.Z) : ℝ≥0∞ :=
  ENNReal.ofReal (e.wt z * (Real.exp (C.P.κ * C.P.w * C.P.ch q.1 (ξ z) (e.Nf (C.Vs j) z.1) (C.φ j q z)) * C.P.pf q.1 (ξ z)))

theorem measurable_core (O : C.Ok M' mm δ) (j : ℕ) : Measurable fun p : e.Q × e.Z =>
    Real.exp (C.P.κ * C.P.w * C.P.ch p.1.1 (ξ p.2) (e.Nf (C.Vs j) p.2.1) (C.φ j p.1 p.2)) * C.P.pf p.1.1 (ξ p.2) := by
  have ms : Measurable fun p : e.Q × e.Z => p.1.1 := measurable_fst.comp measurable_fst
  have mx : Measurable fun p : e.Q × e.Z => ξ p.2 := measurable_ξ.comp measurable_snd
  exact ((C.P.meas_ch ms mx ((e.measurable_Nf _).comp (measurable_fst.comp measurable_snd)) (measurable_φ O j)).const_mul _).exp.mul
    (C.P.meas_pf ms mx)

theorem measurable_fac (O : C.Ok M' mm δ) (j : ℕ) : Measurable fun p : e.Q × e.Z => C.fac j p.1 p.2 :=
  ((e.measurable_wt.comp measurable_snd).mul (measurable_core O j)).ennreal_ofReal

/-- The core of the factor of one step. -/
def core (C : Ch e V) (j : ℕ) (q : e.Q) (z : e.Z) : ℝ :=
  Real.exp (C.P.κ * C.P.w * C.P.ch q.1 (ξ z) (e.Nf (C.Vs j) z.1) (C.φ j q z)) * C.P.pf q.1 (ξ z)

theorem core_nonneg (j : ℕ) (q : e.Q) (z : e.Z) : 0 ≤ C.core j q z :=
  mul_nonneg (Real.exp_pos _).le (by unfold Par.pf; split_ifs <;> positivity)

theorem sec (q : e.Q) : Measurable fun z : e.Z => (q, z) := measurable_const.prodMk measurable_id

theorem tilt_int {F : e.Z → ℝ≥0∞} (hF : Measurable F) : ∫⁻ z, F z ∂e.nuT = ∫⁻ z, ENNReal.ofReal (e.wt z) * F z ∂e.nu := by
  rw [Env.nuT, lintegral_withDensity_eq_lintegral_mul _ e.measurable_wt.ennreal_ofReal hF]
  exact lintegral_congr fun z => rfl

theorem fac_eq (j : ℕ) (q : e.Q) (z : e.Z) : C.fac j q z = ENNReal.ofReal (e.wt z) * ENNReal.ofReal (C.core j q z) :=
  ENNReal.ofReal_mul (Real.exp_pos _).le

theorem measurable_core1 (O : C.Ok M' mm δ) (j : ℕ) (q : e.Q) : Measurable (C.core j q) := (measurable_core O j).comp (sec q)

theorem measurable_V1 (O : C.Ok M' mm δ) (j : ℕ) (q : e.Q) : Measurable fun z => C.P.V (C.nx j q z).1 := by
  have h0 : Measurable (Function.uncurry (C.nx j)) := measurable_nx O j
  have h1 : Measurable (C.nx j q) := h0.of_uncurry_left
  have h2 : Measurable fun z => (C.nx j q z).1 := measurable_fst.comp h1
  have h3 : Measurable C.P.V := C.P.meas_V measurable_id
  exact h3.comp h2

theorem to_tilt (O : C.Ok M' mm δ) (j : ℕ) (q : e.Q) :
    ∫⁻ z, C.fac j q z * ENNReal.ofReal (C.P.V (C.nx j q z).1) ∂e.nu =
      ∫⁻ z, ENNReal.ofReal (C.core j q z * C.P.V (C.nx j q z).1) ∂e.nuT := by
  have h := ((measurable_core1 O j q).mul (measurable_V1 O j q)).ennreal_ofReal
  refine Eq.trans ?_ (tilt_int h).symm
  refine lintegral_congr fun z => ?_
  rw [fac_eq, mul_assoc]
  exact congrArg _ (ENNReal.ofReal_mul (core_nonneg j q z)).symm

theorem step_lt (O : C.Ok M' mm δ) (j : ℕ) (q : e.Q) (hq : C.Inv j q) (hl : q.1.l < C.P.n) :
    ∫⁻ z, ENNReal.ofReal (C.core j q z * C.P.V (C.nx j q z).1) ∂e.nuT ≤ ENNReal.ofReal (C.P.V q.1) := by
  have mS : MeasurableSet {z | C.φ j q z} := (sec q) (measurable_φ O j)
  have hOk := O.good.ok
  have hCw : 0 ≤ C.P.Cw := by 
    have h1 := hOk.κ; have h2 : 0 < C.P.C0 := by linarith [hOk.C0]
    have h3 : 0 < C.P.w := by linarith [hOk.w]
    have h4 := hOk.c; have h5 := hOk.K; have h6 := hOk.E1; have h7 := Θ_pos hOk
    unfold Par.Cw; positivity
  refine step (φ := {z | C.φ j q z}) O.good (e.noise O.M0 O.mom (O.Vs j)) O.hm mS hq.1 hl fun hfr hp => ?_
  have h1 := O.small _ mS (φ_small O hq hfr hp)
  calc _ ≤ 1 / 4 / (C.P.Cw + 1) * (C.P.Cw + 1) := mul_le_mul h1 (by linarith) hCw (div_nonneg (by norm_num) (by linarith))
    _ = 1 / 4 := by field_simp

theorem step_ge (O : C.Ok M' mm δ) (j : ℕ) (q : e.Q) (hl : C.P.n ≤ q.1.l) :
    ∫⁻ z, ENNReal.ofReal (C.core j q z * C.P.V (C.nx j q z).1) ∂e.nuT ≤ ENNReal.ofReal (C.P.V q.1) := by
  have hprob := (e.noise O.M0 O.mom (O.Vs j)).prob
  have h1 : ∀ z, ENNReal.ofReal (C.core j q z * C.P.V (C.nx j q z).1) = 1 := fun z => by
    have h2 : C.P.n ≤ (C.nx j q z).1.l := by
      change _ ≤ (C.P.next _ _ _).l
      by_cases hp : C.P.d q.1 ≤ ξ z
      · rw [Par.next_eq_pass _ hp]; simp only; omega
      · rw [Par.next_eq_stay _ hp]; exact hl
    have a1 : C.P.ch q.1 (ξ z) (e.Nf (C.Vs j) z.1) (C.φ j q z) = 0 := if_pos hl
    have a2 : C.P.pf q.1 (ξ z) = 1 := if_pos (Or.inl hl)
    have a3 : C.P.V (C.nx j q z).1 = 1 := if_pos h2
    rw [core, a1, a2, a3]; simp
  have a4 : C.P.V q.1 = 1 := if_pos hl
  simp only [h1, lintegral_const, measure_univ, mul_one, a4, ENNReal.ofReal_one, le_refl]

/-- **One step.** -/
theorem hstep (O : C.Ok M' mm δ) (j : ℕ) (q : e.Q) (hq : C.Inv j q) :
    ∫⁻ z, C.fac j q z * ENNReal.ofReal (C.P.V (C.nx j q z).1) ∂e.nu ≤ ENNReal.ofReal (C.P.V q.1) := by
  rw [to_tilt O]
  by_cases hl : q.1.l < C.P.n
  · exact step_lt O j q hq hl
  · exact step_ge O j q (not_lt.1 hl)

end CriticalFK.P348.Ch
