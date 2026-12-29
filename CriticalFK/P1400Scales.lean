import CriticalFK.P1400Reference
import CriticalFK.P1398Lift
import CriticalFK.P395LiftEntropy
import CriticalFK.P1398Count

/-! P1400: the constants of the levels, the biased lift for functions, and the exponential
moment under the lifted law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BigOperators Classical
namespace CriticalFK.P1400
open I01 S08 P574 P577

/-- The biased lift for functions. -/
theorem lift_fun {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] (μ : Measure X) [IsProbabilityMeasure μ] {E : Set X}
    {bad : X → Finset A} (candidates : Finset A) (d : ℕ) (hE : MeasurableSet E)
    (hbad : ∀ a, MeasurableSet {x | a ∈ bad x}) (hc : ∀ x, bad x ⊆ candidates)
    (hne : ∀ x ∈ E, (bad x).Nonempty) (hPE : μ E ≠ 0) {G : X × (Fin d → A) → ℝ≥0∞}
    (hG : Measurable G) {β : ℝ≥0∞} (hβ : ∀ t, ∫⁻ x, G (x,t) ∂μ ≤ β) :
    ∫⁻ z, G z ∂S20.badAddressLift μ E bad d ≤ (μ E)⁻¹ * (candidates.card : ℝ≥0∞)^d * β := by
  obtain ⟨x₀,hx₀⟩ := nonempty_of_measure_ne_zero hPE
  have hcn : candidates.Nonempty := (hne x₀ hx₀).mono (hc x₀)
  have i2 : IsProbabilityMeasure (S20.tupleUniform candidates d) := P395.tupleUniform_prob hcn d
  have hrm := P395.measurable_refDensity (P := μ) (candidates := candidates) (d := d) hE hbad
  rw [P395.lift_eq_ref hE hbad hcn hc hPE, lintegral_withDensity_eq_lintegral_mul _ hrm hG]
  calc _ ≤ ∫⁻ z, ((μ E)⁻¹ * (candidates.card : ℝ≥0∞)^d) * G z
        ∂S20.addressReference μ candidates d := by
        refine lintegral_mono fun z => mul_le_mul_left ?_ _
        unfold P395.refDensity
        split_ifs with h
        · gcongr
          have h1 : (1 : ℝ≥0∞) ≤ (bad z.1).card := by
            exact_mod_cast Finset.card_pos.2 (hne _ h.1)
          exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' h1)
        · exact zero_le
    _ = ((μ E)⁻¹ * (candidates.card : ℝ≥0∞)^d) * ∫⁻ z, G z ∂S20.addressReference μ candidates d :=
        lintegral_const_mul _ hG
    _ ≤ _ := by
        gcongr
        rw [S20.addressReference, lintegral_prod_symm' _ hG]
        calc _ ≤ ∫⁻ _, β ∂S20.tupleUniform candidates d := lintegral_mono hβ
          _ = β := by simp

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

theorem lifted_fun (hs : S20.AdmissibleSequence c s) (hf : PersistentFailure c buffers s interval) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ᶠ n in atTop, IsProbabilityMeasure (finiteBalancedLaw (s n).p) ∧
      ∀ (G : HelperSample × (Fin c.moment → ℤ) → ℝ≥0∞) (β : ℝ≥0∞),
        (∀ t, ∫⁻ x, G (x,t) ∂helperLaw c.moment (s n).p ≤ β) →
        ∫⁻ z, G z ∂S20.liftedLaw c (helperExperiment c buffers s interval) n ≤
          ENNReal.ofReal (Real.exp (c₀ * (s n).N)) * β := by
  obtain ⟨C₁,hC,h⟩ := liftFacts c buffers s interval hs hf
  have hv := P398.valid_facts hs.1
  have hfe : 0 < c.failureExponent := hs.1.2.2.2.2.2.1
  have hb : 0 < c.exponents.b - 1 := by linarith [hv.2.1]
  refine ⟨c.failureExponent + c.moment * (C₁ + (c.exponents.b - 1)), by positivity, ?_⟩
  filter_upwards [h, hs.2.2.2.1.eventually_ge_atTop 1] with n ⟨h1,h2,h3,h4⟩ hN
  refine ⟨inferInstance, fun G β hβ => ?_⟩
  set E := helperExperiment c buffers s interval with hE
  have hN' : (1:ℝ) ≤ (s n).N := by exact_mod_cast hN
  have hPE : helperLaw c.moment (s n).p (S20.liftEvent c E n) ≠ 0 := fun h0 => by
    rw [h0] at h4
    exact absurd h4 (not_le.mpr (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
  have hne : ∀ x ∈ S20.liftEvent c E n, (E.bad n x).Nonempty := fun x hx => by
    have : (0:ℝ) < ((E.bad n x).card : ℝ) := (Real.exp_pos _).trans hx
    exact Finset.card_pos.mp (by exact_mod_cast this)
  refine (lift_fun (helperLaw c.moment (s n).p) (E.candidates n) c.moment .of_discrete
    (fun _ => .of_discrete) h2 hne hPE (measurable_of_countable G) hβ).trans (mul_le_mul_left ?_ _)
  have e1 : (helperLaw c.moment (s n).p (S20.liftEvent c E n))⁻¹ ≤
      ENNReal.ofReal (Real.exp (c.failureExponent * (s n).N)) := by
    refine (ENNReal.inv_le_inv.mpr h4).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
    congr 2; ring
  have e2 : ((E.candidates n).card : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp ((C₁ + (c.exponents.b - 1)) * (s n).N)) := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal (h3.trans ?_)
    rw [add_mul, Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have := Real.add_one_le_exp (C₁ * (s n).N)
    nlinarith
  calc _ ≤ ENNReal.ofReal (Real.exp (c.failureExponent * (s n).N)) *
        ENNReal.ofReal (Real.exp ((C₁ + (c.exponents.b - 1)) * (s n).N)) ^ c.moment := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring

/-! ### Constants -/

/-- The levels of a spaced list are separated, with one constant. -/
theorem separated (hs : S20.AdmissibleSequence c s) {e : PassageCase} (he : e.regime.Valid)
    (hb : 0 < e.bound) (hh : e.hasHelper = true) (p₀ : ℕ) :
    ∃ (m : ℕ) (K : ℝ≥0∞), 0 < m ∧ K < ∞ ∧ ∀ᶠ n in atTop, ∀ S ⊆ S20.logLevels c (s n),
      (∀ i ∈ S, ∀ j ∈ S, i < j → i + m ≤ j) →
      ∀ h : ℤ → MainContents → HelperPart → ℝ≥0∞,
        (∀ i m, ∫⁻ R, h i m (helperPart R)
          ∂referenceRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) ≤ 1) →
        ∃ κ, Separated e p₀ S (levelTime c (s n)) (levelPerimeter c (s n)) h κ K := by
  have hη : (0:ℝ) < e.regime.helperEta := by exact_mod_cast he.2.2.1
  have hηo : (e.regime.helperEta : ℝ) < e.regime.helperOuter := by exact_mod_cast he.2.2.2.1
  set η : ℝ := (e.regime.helperEta : ℝ) with hηd
  set o : ℝ := (e.regime.helperOuter : ℝ) with hod
  have ho : 0 < o := hη.trans hηo
  have hR : 0 < Real.log c.shellRatio :=
    Real.log_pos (by exact_mod_cast (show 1 < c.shellRatio from hs.1.2.2.2.2.2.2.2))
  obtain ⟨C,r₀,hC,-,hmass⟩ := walk_mass (lam := η/4) (Λ := η) (by positivity) (by linarith)
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (Real.log (4*o/η) / Real.log c.shellRatio))
  have hm0 : 0 < m := by exact_mod_cast (le_max_left _ _).trans_lt hm
  have hmR : 2 * o * Real.exp (-(Real.log c.shellRatio * m)) ≤ η / 2 := by
    have h1 := (div_lt_iff₀ hR).1 ((le_max_right _ _).trans_lt hm)
    have h2 : Real.exp (-(Real.log c.shellRatio * m)) ≤ (4*o/η)⁻¹ := by
      rw [← Real.exp_log (show 0 < 4*o/η by positivity), ← Real.exp_neg]
      exact Real.exp_le_exp.2 (by linarith)
    calc _ ≤ 2 * o * (4*o/η)⁻¹ := by gcongr
      _ = _ := by field_simp; norm_num
  refine ⟨m, ENNReal.ofReal (C * (2 * e.bound + 3)^2), hm0, ENNReal.ofReal_lt_top, ?_⟩
  filter_upwards [P1398.units_large hs (max (max r₀ (Real.exp 8)) (max (4/η) ((smallBudget p₀ + 1)/o)))]
    with n hn S hSL hsp h hh1
  obtain ⟨hT,hn⟩ := hn
  set r := levelTime c (s n) with hr
  set P := levelPerimeter c (s n) with hP
  have hrf : ∀ i ∈ S, r₀ ≤ r i ∧ Real.exp 8 ≤ r i ∧ 4 ≤ η * r i ∧ smallBudget p₀ + 1 ≤ o * r i := by
    intro i hi
    have h1 := hn i (hSL hi)
    simp only [max_le_iff] at h1
    obtain ⟨⟨a1,a2⟩,a3,a4⟩ := h1
    rw [div_le_iff₀ hη] at a3
    rw [div_le_iff₀ ho] at a4
    exact ⟨a1,a2,by linarith,by linarith⟩
  have hr0 : ∀ i ∈ S, 0 < r i := fun i hi => (Real.exp_pos 8).trans_le (hrf i hi).2.1
  have hP1 : ∀ i ∈ S, 1 ≤ P i := fun i hi => by
    have h1 := (P393.clock_upper (hrf i hi).2.1).1
    have h2 : (1:ℝ) ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
    exact (h2.trans (hrf i hi).2.1).trans h1
  have hhi : ∀ i ∈ S, (helperInner e (r i) : ℝ) ≤ η * r i ∧ η * r i < helperInner e (r i) + 1 :=
    fun i hi => ⟨Nat.floor_le (mul_pos hη (hr0 i hi)).le, Nat.lt_floor_add_one _⟩
  refine ⟨fun i => ENNReal.ofReal (C / P i ^ 2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => Nat.floor_le_floor (mul_le_mul_of_nonneg_right hηo.le (hr0 i hi).le)
  · exact fun i hi => P1398.cut_le he (hr0 i hi) true
  · intro i hi
    refine Nat.lt_of_succ_le (Nat.le_floor ?_)
    push_cast
    exact (hrf i hi).2.2.2
  · intro i hi j hj hij
    have h1 := P1398.level_ratio c (s n) hT hR (hsp i hi j hj hij)
    have h2 : (helperOuterCut e (r j) : ℝ) ≤ o * r j := Nat.floor_le (mul_pos ho (hr0 j hj)).le
    have h3 : 2 * (o * r j) ≤ η / 2 * r i := by
      calc 2 * (o * r j) ≤ 2 * (o * (Real.exp (-(Real.log c.shellRatio * m)) * r i)) := by gcongr
        _ = (2 * o * Real.exp (-(Real.log c.shellRatio * m))) * r i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hmR (hr0 i hi).le
    have h4 := (hhi i hi).2
    have h5 := (hrf i hi).2.2.1
    have h6 : ((2 * helperOuterCut e (r j) : ℕ) : ℝ) < ((helperInner e (r i) + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h6)
  · intro i hi T hTi z
    have h4 := hhi i hi
    have h5 := (hrf i hi).2.2.1
    have hTi' : 2 * (T:ℝ) ≤ helperInner e (r i) := by exact_mod_cast hTi
    have hsub : ((helperInner e (r i) - T : ℕ) : ℝ) = helperInner e (r i) - T :=
      Nat.cast_sub (by omega)
    have hT0 : (0:ℝ) ≤ T := Nat.cast_nonneg _
    exact hmass (r i) (hrf i hi).1 _ (by rw [hsub]; linarith) (by rw [hsub]; linarith) z
  · intro i hi m
    have h1 := reference_mean e (r i) (P i) hh (h i m)
    have hP0 : 0 < P i := by linarith [hP1 i hi]
    have hbox := P1398.boxCard_le hb (hP1 i hi)
    calc _ ≤ ENNReal.ofReal (C / P i ^ 2) * ((P1398.boxCard e (P i) : ℝ≥0∞)^2 * 1) := by
          gcongr
          exact h1.trans (by gcongr; exact hh1 i m)
      _ = ENNReal.ofReal (C / P i ^ 2 * (P1398.boxCard e (P i) : ℝ)^2) := by
          rw [mul_one, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc C / P i ^ 2 * (P1398.boxCard e (P i) : ℝ)^2 ≤
                C / P i ^ 2 * ((2 * e.bound + 3) * P i)^2 := by gcongr
            _ = _ := by field_simp

/-! ### The factors of the lifted sample -/

/-- The retained part of a level. -/
def Kept (e : PassageCase) (r P : ℝ) (grid : ℕ) {d : ℕ} (a : Fin d)
    (x : HelperSample × (Fin d → ℤ)) : Prop :=
  S20.Buffered e.regime r P (buffersOf e r P grid (actualView e r a x))
    e.hasHelper (decide (e.kind ≠ .none)) false ∧
  RegularRecord e r P (passageRecord e r P (actualView e r a x))

def y (e : PassageCase) (r P : ℝ) (grid : ℕ) {d : ℕ} (a : Fin d)
    (h : MainContents → HelperPart → ℝ≥0∞) (x : HelperSample × (Fin d → ℤ)) : ℝ≥0∞ :=
  if Kept e r P grid a x then h (mainContents (passageRecord e r P (actualView e r a x)))
    (helperPart (passageRecord e r P (actualView e r a x))) else 0

lemma kept_good {e : PassageCase} (he : e.regime.Valid) (hh : e.hasHelper = true) {r P : ℝ}
    (hP : 1 ≤ e.regime.v * P) {grid d : ℕ} {t : Fin d → ℤ} {a : Fin d} {x : HelperSample}
    (hK : Kept e r P grid a (x,t)) : Good e r P t a x := by
  obtain ⟨hB,hR⟩ := hK
  have hv0 : (0:ℝ) < e.regime.v := by exact_mod_cast he.2.2.2.2.1
  have hvD : 20 * (e.regime.v : ℝ) < e.regime.D := by exact_mod_cast he.2.2.2.2.2.1
  have hDx : 10 * (e.regime.D : ℝ) < e.regime.exterior := by exact_mod_cast he.2.2.2.2.2.2.1
  have hDs : 2 * (e.regime.D : ℝ) < e.regime.separation := by exact_mod_cast he.2.2.2.2.2.2.2.1
  have hin : (0:ℝ) < e.regime.inset := by exact_mod_cast he.2.2.2.2.2.2.2.2.1
  have hP0 : 0 < P := hB.2.1
  have hr0 : 0 < r := hB.1
  have hkn : e.kind ≠ .none := by
    intro h; simp [PassageCase.hasHelper, h] at hh
  have hfit : (actualView e r a (x,t)).Fits e := by
    by_contra hn
    unfold buffersOf at hB
    rw [ite_eq_left hn] at hB
    refine failedBuffers_fail e.regime ?_ ?_ r P hP0 _ _ _ hB
    · have : (0:ℝ) ≤ e.regime.exterior := by linarith
      exact_mod_cast this
    · exact he.2.2.2.2.2.2.2.2.1.le
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.1 (hfit.2 hh)
  unfold buffersOf at hB
  rw [ite_eq_right (not_not.2 hfit)] at hB
  simp only [hh, ite_true, hq] at hB
  obtain ⟨-,-,-,-,-,hW,-,hcen,-⟩ := hB
  have hW' := (hW (by simpa using hkn)).2.2
  have hbase : outerCut e r false ≤ (t a).toNat := by
    refine Nat.floor_le_of_le ?_
    have : (actualView e r a (x,t)).base = (t a).toNat := rfl
    simp only [this, Nat.cast_zero, zero_add, Int.cast_natCast] at hcen
    simpa using hcen.le
  refine ⟨q,hq,?_,hbase,?_⟩
  · by_contra hn
    rw [not_le] at hn
    rw [ite_eq_left hn] at hW'
    simp only [Nat.cast_zero, Bool.false_eq_true, ite_false, add_zero] at hW'
    have : 0 < (e.regime.separation : ℝ) * P := mul_pos (by linarith) hP0
    linarith
  · intro b
    have hR' := hR.2.2.2.2.2.2.2.2.2.2.2
    rw [ite_eq_left hh] at hR'
    obtain ⟨B,-,-,-,ho,hw⟩ := hR'
    obtain ⟨hw1,j,hj,hw2⟩ := hw b
    have h1 := hw1 j hj
    have h2 := ho b
    set off := (passageRecord e r P (actualView e r a (x,t))).helperOffsets b
    have hD0 : 0 < (e.regime.D : ℝ) := by linarith
    have hbd : 10 * (e.regime.D : ℝ) * P < e.bound * P := by
      have := (abs_lt.1 h1).1; linarith
    have hnear : (seamNear e P : ℝ) < e.regime.v * P + 1 := Nat.ceil_lt_add_one (by positivity)
    have hB1 : (e.bound : ℝ) * P ≤ recordBound e P := Nat.le_ceil _
    have hv200 : 20 * (e.regime.v * P) < e.regime.D * P := by
      have := mul_lt_mul_of_pos_right hvD hP0; linarith
    obtain ⟨g1,g2⟩ := abs_lt.1 h2
    have hn0 : (0:ℝ) ≤ seamNear e P := Nat.cast_nonneg _
    have hvP : 0 < (e.regime.v : ℝ) * P := mul_pos hv0 hP0
    have : |(off : ℝ)| ≤ recordBound e P := by
      rw [abs_le]
      constructor <;> nlinarith
    exact_mod_cast this

lemma y_none {e : PassageCase} (hh : e.hasHelper = false) {r P : ℝ} {grid d : ℕ} {a : Fin d}
    {h : MainContents → HelperPart → ℝ≥0∞} (h1 : ∀ m, h m ⟨none,0⟩ ≤ 1)
    (x : HelperSample × (Fin d → ℤ)) : y e r P grid a h x ≤ 1 := by
  unfold y
  split_ifs
  · have : helperPart (passageRecord e r P (actualView e r a x)) = ⟨none,0⟩ := by
      simp only [helperPart, passageRecord, hh, Bool.false_eq_true, ite_false, Option.map_none,
        Option.getD_none]
      rfl
    rw [this]; exact h1 _
  · exact zero_le

/-- The exponential moment of the densities under the lifted law. -/
theorem lifted_moment (hU : U10_3_helpers_actual) (hs : S20.AdmissibleSequence c s)
    (hf : PersistentFailure c buffers s interval) {e : PassageCase} (he : e.Valid c.moment)
    (a : Fin c.moment) : ∃ (m : ℕ) (U V : ℝ), 0 < m ∧ 0 ≤ U ∧ 0 ≤ V ∧ ∀ᶠ n in atTop,
      ∀ S ⊆ S20.logLevels c (s n), (∀ i ∈ S, ∀ j ∈ S, i < j → i + m ≤ j) →
      ∀ h : ℤ → MainContents → HelperPart → ℝ≥0∞,
        (∀ i m, ∫⁻ R, h i m (helperPart R)
          ∂referenceRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) ≤ 1) →
        ∫⁻ x, ∏ i ∈ S, (1 + y e (levelTime c (s n) i) (levelPerimeter c (s n) i)
            (testGrid c (s n)) a (h i) x)
          ∂S20.liftedLaw c (helperExperiment c buffers s interval) n ≤
            ENNReal.ofReal (Real.exp (U * (s n).N + V * S.card)) := by
  obtain ⟨c₀,hc₀,hlift⟩ := lifted_fun hs hf
  -- it is enough to bound the moment at fixed addresses
  suffices H : ∃ (m : ℕ) (A : ℝ≥0∞), 0 < m ∧ 1 ≤ A ∧ A < ∞ ∧ ∀ᶠ n in atTop,
      IsProbabilityMeasure (finiteBalancedLaw (s n).p) →
      ∀ S ⊆ S20.logLevels c (s n), (∀ i ∈ S, ∀ j ∈ S, i < j → i + m ≤ j) →
      ∀ h : ℤ → MainContents → HelperPart → ℝ≥0∞,
        (∀ i m, ∫⁻ R, h i m (helperPart R)
          ∂referenceRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) ≤ 1) →
        ∀ t, ∫⁻ x, ∏ i ∈ S, (1 + y e (levelTime c (s n) i) (levelPerimeter c (s n) i)
            (testGrid c (s n)) a (h i) (x,t)) ∂helperLaw c.moment (s n).p ≤ A^S.card by
    obtain ⟨m,A,hm,hA1,hA,H⟩ := H
    have hAr : 1 ≤ A.toReal := by
      rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hA.ne hA1
    refine ⟨m, c₀, Real.log A.toReal, hm, hc₀, Real.log_nonneg hAr, ?_⟩
    filter_upwards [hlift, H] with n ⟨i1,h1⟩ h2 S hS hsp h hh
    refine (h1 _ _ (h2 i1 S hS hsp h hh)).trans (le_of_eq ?_)
    have hAe : A = ENNReal.ofReal (Real.exp (Real.log A.toReal)) := by
      rw [Real.exp_log (by linarith), ENNReal.ofReal_toReal hA.ne]
    conv_lhs => rw [hAe]
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_comm (S.card : ℝ)]
  by_cases hh : e.hasHelper = true
  · obtain ⟨C,p₀,hC,hfresh⟩ := hU
    have hF : Fresh C p₀ := fun d p t u hp k => (hfresh d p t u hp k).2.2
    obtain ⟨m,K,hm,hK,hsep⟩ := separated hs he.1 he.2.1 hh p₀
    refine ⟨m, (C+1)*(1+K), hm, one_le_mul le_add_self le_self_add, by finiteness, ?_⟩
    have hv0 : (0:ℝ) < e.regime.v := by exact_mod_cast he.1.2.2.2.2.1
    filter_upwards [hsep, hs.2.2.1.eventually_ge_atTop 1,
      P1398.units_large hs (max (Real.exp 8) (1/e.regime.v))] with n h1 hp h2 i1 S hS hsp h hh1 t
    obtain ⟨κ,hκ⟩ := h1 S hS hsp h hh1
    refine le_trans ?_ (levels_moment hF hp hh he.2.2.2.1 hκ t a)
    refine lintegral_mono fun x => Finset.prod_le_prod fun i hi => add_le_add_right ?_ 1
    have hr := h2.2 i (hS hi)
    rw [max_le_iff] at hr
    have hP := (P393.clock_upper hr.1).1.trans_eq' rfl
    have hvP : 1 ≤ e.regime.v * levelPerimeter c (s n) i := by
      have h3 := (div_le_iff₀ hv0).1 hr.2
      have h4 : levelTime c (s n) i ≤ levelPerimeter c (s n) i := (P393.clock_upper hr.1).1
      nlinarith
    unfold y Y
    split_ifs with g1 g2 g2
    · exact le_rfl
    · exact absurd (kept_good he.1 hh hvP g1) g2
    · exact zero_le
    · exact le_rfl
  · have hh' : e.hasHelper = false := by simpa using hh
    refine ⟨1, 2, one_pos, by norm_num, by norm_num, Eventually.of_forall fun n i1 S _ _ h hh1 t => ?_⟩
    calc _ ≤ ∫⁻ _, (2:ℝ≥0∞)^S.card ∂helperLaw c.moment (s n).p := by
          refine lintegral_mono fun x => Finset.prod_le_pow_card _ _ _ fun i hi => ?_
          rw [← one_add_one_eq_two]
          refine add_le_add_right (y_none hh' (fun m => ?_) _) 1
          have := hh1 i m
          rwa [reference_none _ _ _ hh'] at this
      _ = _ := by simp

end CriticalFK.P1400
