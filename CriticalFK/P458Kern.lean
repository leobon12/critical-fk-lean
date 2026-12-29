import CriticalFK.P458Free

/-! P458, part 5: almost every chain under the kernels is good, has the prescribed trunk length and has its beads in a given set of full measure.
The condition is written with countably many rectangles, because the clauses of `Family` test the lengths and the chain separately. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P458
open S42 S41

abbrev OChain := Chain (ℝ × ℝ)

/-- The good chains with beads in `A`. -/
def CGood (A : Set (ℝ × ℝ)) : Set OChain := {y | ∃ r : LChain, Chain.mk r = y ∧ Good r ∧ ∀ n p, r n = some p → p.2 ∈ A}

theorem mk_good {A : Set (ℝ × ℝ)} {r : LChain} : Chain.mk r ∈ CGood A ↔ Good r ∧ ∀ n p, r n = some p → p.2 ∈ A := by
  refine ⟨fun ⟨s, h, h1, h2⟩ => ?_, fun h => ⟨r, rfl, h⟩⟩
  have hs : SameChain s r := Quotient.exact h
  refine ⟨h1.same hs, fun n p hp => ?_⟩
  obtain ⟨e, he⟩ := same_iff.1 hs.symm
  have hn : (r n).isSome := by rw [hp]; rfl
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (e ⟨n, hn⟩).2
  rw [← he.obj ⟨n, hn⟩ p q hp hq]
  exact h2 _ _ hq

theorem meas_beads {A : Set (ℝ × ℝ)} (mA : MeasurableSet A) : MeasurableSet {r : LChain | ∀ n p, r n = some p → p.2 ∈ A} := by
  have : {r : LChain | ∀ n p, r n = some p → p.2 ∈ A} = ⋂ n, {r | ∀ p, r n = some p → p ∈ (Prod.snd ⁻¹' A : Set (ℝ × (ℝ × ℝ)))} := by
    ext r; simp only [mem_iInter]; rfl
  rw [this]
  exact MeasurableSet.iInter fun n => meas_entry n (measurable_snd mA)

theorem meas_cgood {A : Set (ℝ × ℝ)} (mA : MeasurableSet A) : MeasurableSet (CGood A) := by
  refine measurableSet_quotient.2 ?_
  have : (Quotient.mk'' : LChain → Quotient (chainSetoid (ℝ × ℝ))) ⁻¹' CGood A = {r | Good r} ∩ {r | ∀ n p, r n = some p → p.2 ∈ A} := by
    ext r; exact mk_good
  exact this ▸ meas_good.inter (meas_beads mA)

/-- The trunk length of an ordered chain. -/
def ctrunk : OChain → ℝ≥0∞ := Quotient.lift trunk fun _ _ h => by obtain ⟨e, he⟩ := same_iff.1 h; exact he.trunk

theorem ctrunk_mk (r : LChain) : ctrunk (Chain.mk r) = trunk r := rfl

theorem meas_ctrunk : Measurable ctrunk := measurable_from_quotient.2 meas_trunk

/-! ## The rectangles -/

abbrev Idx := Option (Bool × ℚ)

def U : Idx → Set ℝ≥0∞
  | none => univ
  | some (true, q) => Iio (ENNReal.ofReal q)
  | some (false, q) => Ioi (ENNReal.ofReal q)

def V (A : Set (ℝ × ℝ)) : Idx → Set OChain
  | none => (CGood A)ᶜ
  | some (true, q) => {y | ENNReal.ofReal q ≤ ctrunk y}
  | some (false, q) => {y | ctrunk y ≤ ENNReal.ofReal q}

theorem meas_U (j : Idx) : MeasurableSet (U j) := by
  rcases j with _ | ⟨_ | _, q⟩
  · exact MeasurableSet.univ
  · exact measurableSet_Ioi
  · exact measurableSet_Iio

theorem meas_V {A : Set (ℝ × ℝ)} (mA : MeasurableSet A) (j : Idx) : MeasurableSet (V A j) := by
  rcases j with _ | ⟨_ | _, q⟩
  · exact (meas_cgood mA).compl
  · exact measurableSet_le meas_ctrunk measurable_const
  · exact measurableSet_le measurable_const meas_ctrunk

theorem rect_iff {A : Set (ℝ × ℝ)} {t : ℝ≥0∞} {y : OChain} : (∀ j, t ∈ U j → y ∉ V A j) ↔ y ∈ CGood A ∧ ctrunk y = t := by
  constructor
  · intro h
    refine ⟨not_not.1 (h none trivial), le_antisymm (not_lt.1 fun hl => ?_) (not_lt.1 fun hl => ?_)⟩
    · obtain ⟨q, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hl
      exact h (some (true, q)) h1 h2.le
    · obtain ⟨q, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hl
      exact h (some (false, q)) h2 h1.le
  · rintro ⟨h, rfl⟩ (_ | ⟨_ | _, q⟩) h1 h2
    · exact h2 h
    · exact (not_lt.2 h2) (show ENNReal.ofReal q < ctrunk y from h1)
    · exact (not_lt.2 h2) (show ctrunk y < ENNReal.ofReal q from h1)

/-- The condition on the kernels at the lengths `p`. -/
def Nice (K : ℝ × ℝ → Measure OChain) (A : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop := ∀ j, ENNReal.ofReal p.2 ∈ U j → K p (V A j) = 0

/-- The indicator of a set as a test. -/
abbrev ind {X : Type} (s : Set X) : X → ℝ≥0∞ := s.indicator 1

theorem nice_of {K : ℝ × ℝ → Measure OChain} (hK : Measurable K) {A : Set (ℝ × ℝ)} (mA : MeasurableSet A) {m : Measure (ℝ × ℝ)}
    (h : ∀ j, ∫⁻ p, ind (U j) (ENNReal.ofReal p.2) * ∫⁻ y, ind (V A j) y ∂K p ∂m = 0) : ∀ᵐ p ∂m, Nice K A p := by
  refine ae_all_iff.2 fun j => ?_
  have mG : Measurable fun p : ℝ × ℝ => ind (U j) (ENNReal.ofReal p.2) := (measurable_one.indicator (meas_U j)).comp (by fun_prop)
  have mF : Measurable fun p : ℝ × ℝ => ∫⁻ y, ind (V A j) y ∂K p := by
    simp only [ind, lintegral_indicator_one (meas_V mA j)]
    exact (Measure.measurable_coe (meas_V mA j)).comp hK
  have h1 := (lintegral_eq_zero_iff (mG.mul mF)).1 (h j)
  filter_upwards [h1] with p hp hU
  have hp' : ind (U j) (ENNReal.ofReal p.2) * ∫⁻ y, ind (V A j) y ∂K p = 0 := hp
  rw [ind, indicator_of_mem hU, Pi.one_apply, one_mul, ind, lintegral_indicator_one (meas_V mA j)] at hp'
  exact hp'

/-- On a good chain one of the two tests is 0. -/
theorem test_zero {A : Set (ℝ × ℝ)} {r : LChain} (h : Good r ∧ ∀ n p, r n = some p → p.2 ∈ A) (j : Idx) :
    ind (U j) (ENNReal.ofReal (lens r).2) * ind (V A j) (Chain.mk r) = 0 := by
  have e : ENNReal.ofReal (lens r).2 = trunk r := ENNReal.ofReal_toReal h.1.trunk.ne
  rw [e]
  by_cases h1 : trunk r ∈ U j
  · have h2 := (rect_iff (A := A) (t := trunk r) (y := Chain.mk r)).2 ⟨mk_good.2 h, rfl⟩ j h1
    rw [ind, ind, indicator_of_notMem h2, mul_zero]
  · rw [ind, indicator_of_notMem h1, zero_mul]

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {Q B : ℝ × ℝ → Measure OChain}

theorem nice_Q (H : Masses n1 n3 c) (hQ : IsChainKernel n1 n3 Q) {A : Set (ℝ × ℝ)} (mA : MeasurableSet A) (hA : ∀ᵐ p ∂beadM n3, p ∈ A) :
    ∀ᵐ p ∂beadM n1, Nice Q A p := by
  refine nice_of hQ.meas mA fun j => ?_
  have mG : Measurable fun p : ℝ × ℝ => ind (U j) (ENNReal.ofReal p.2) := (measurable_one.indicator (meas_U j)).comp (by fun_prop)
  have mV : Measurable (ind (V A j)) := measurable_one.indicator (meas_V mA j)
  have mF : Measurable fun p : ℝ × ℝ => ∫⁻ y, ind (V A j) y ∂Q p := (Measure.measurable_lintegral mV).comp hQ.meas
  have mGF : Measurable fun p : ℝ × ℝ => ind (U j) (ENNReal.ofReal p.2) * ∫⁻ y, ind (V A j) y ∂Q p := mG.mul mF
  have h := hQ.eq _ _ mG mV
  rw [lintegral_withDensity_eq_lintegral_mul _ H.meas1 mGF]
  refine h.symm.trans ?_
  rw [lintegral_congr_ae ((free_good H mA hA).mono fun r hr => test_zero hr j), lintegral_zero]

theorem nice_B (H : Masses n1 n3 c) (hB : IsBeadKernel n3 B) {A : Set (ℝ × ℝ)} (mA : MeasurableSet A) (hA : ∀ᵐ p ∂beadM n3, p ∈ A) :
    ∀ᵐ p ∂beadM n3, Nice B A p := by
  refine nice_of hB.meas mA fun j => ?_
  have mG : Measurable fun p : ℝ × ℝ => ind (U j) (ENNReal.ofReal p.2) := (measurable_one.indicator (meas_U j)).comp (by fun_prop)
  have mV : Measurable (ind (V A j)) := measurable_one.indicator (meas_V mA j)
  have mF : Measurable fun p : ℝ × ℝ => ∫⁻ y, ind (V A j) y ∂B p := (Measure.measurable_lintegral mV).comp hB.meas
  have mGF : Measurable fun p : ℝ × ℝ => ind (U j) (ENNReal.ofReal p.2) * ∫⁻ y, ind (V A j) y ∂B p := mG.mul mF
  obtain ⟨k, -, -, hk⟩ := hB.eq
  have h := hk _ _ mG mV
  rw [lintegral_withDensity_eq_lintegral_mul _ H.meas3 mGF]
  refine h.trans ?_
  have h0 : ∀ l : ℝ, ∫⁻ r, ENNReal.ofReal ((l + (lens r).1) ^ (-2 : ℝ)) * (ind (U j) (ENNReal.ofReal (l, (lens r).2).2) * ind (V A j) (Chain.mk r)) ∂freeChain n3 = 0 :=
    fun l => by
      rw [lintegral_congr_ae ((free_good H mA hA).mono fun r hr => show _ = (0 : ℝ≥0∞) by rw [test_zero hr j, mul_zero]), lintegral_zero]
  simp only [h0, lintegral_zero, mul_zero]

end CriticalFK.P458
