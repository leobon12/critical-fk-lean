import CriticalFK.P1210Indep

/-! P1348, 2: from the fibres over a countably generated record back to the law: null sets, and
equality of the masses of two events. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace CriticalFK.P1348
open P1210

variable {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {κ : Ω → Measure Ω}

omit [IsProbabilityMeasure P] in
/-- A measurable event which is null on almost every fibre is null. -/
theorem null_of_fibres (hκ : Fibres m P κ) {N : Set Ω} (hN : MeasurableSet N)
    (h : ∀ᵐ x ∂P, κ x N = 0) : P N = 0 := by
  by_contra hp
  obtain ⟨x, h1, h2⟩ := hκ.positive N hN (pos_iff_ne_zero.2 hp) _ h
  exact h2.ne' h1

/-- A variable of a trivial record is its mean. -/
theorem condProb_const (hm : m ≤ mΩ) {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hf : ∀ E : Set Ω, MeasurableSet[m] E → Q E = 0 ∨ Q E = 1) {N : Set Ω} (hN : MeasurableSet N) :
    Q⟦N | m⟧ =ᵐ[Q] fun _ => Q.real N := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm ((integrable_const _).indicator hN)
    (fun _ _ _ => integrableOn_const (measure_ne_top _ _)) (fun E hE _ => ?_)
    (@stronglyMeasurable_const _ _ m _ _).aestronglyMeasurable
  rw [setIntegral_const, setIntegral_indicator hN, setIntegral_const, smul_eq_mul, smul_eq_mul,
    mul_one]
  rcases hf E hE with h | h
  · have h1 : Q (E ∩ N) = 0 := measure_mono_null inter_subset_left h
    simp [Measure.real, h, h1]
  · have h1 : Q (E ∩ N) = Q N := by
      have h2 : ∀ᵐ x ∂Q, x ∈ E := (prob_compl_eq_zero_iff (hm _ hE)).2 h
      exact measure_congr (h2.mono fun x hx => propext ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩)
    simp [Measure.real, h, h1]

/-- **Two events with equal masses on almost every fibre have equal masses.** -/
theorem mass_of_fibres (hκ : Fibres m P κ) (hm : m ≤ mΩ)
    (hc : @MeasurableSpace.CountablyGenerated Ω m) {N N' : Set Ω} (hN : MeasurableSet N)
    (hN' : MeasurableSet N') (h : ∀ᵐ x ∂P, κ x N = κ x N') : P N = P N' := by
  let E : Bool → Set Ω := fun b => if b then N else N'
  have hE : ∀ b, MeasurableSet (E b) := by rintro (_ | _); exacts [hN', hN]
  have h1 := condProb_fibre m m hκ le_rfl hm hc E hE
  have h2 : ∀ᵐ x ∂P, κ x {y | (P⟦N | m⟧) y ≠ (P⟦N' | m⟧) y} = 0 := by
    filter_upwards [h1, hκ.frozen, h] with x h1 h2 h3
    have := hκ.prob x
    have a1 := (h1 true).trans (condProb_const hm h2 hN)
    have a2 := (h1 false).trans (condProb_const hm h2 hN')
    refine ae_iff.1 ?_
    filter_upwards [a1, a2] with y b1 b2
    refine b1.trans (Eq.trans ?_ b2.symm)
    show (κ x).real N = (κ x).real N'
    rw [Measure.real, Measure.real, h3]
  have hme : MeasurableSet {y | (P⟦N | m⟧) y ≠ (P⟦N' | m⟧) y} :=
    (measurableSet_eq_fun (stronglyMeasurable_condExp.measurable.mono hm le_rfl)
      (stronglyMeasurable_condExp.measurable.mono hm le_rfl)).compl
  have h3 : P⟦N | m⟧ =ᵐ[P] P⟦N' | m⟧ := ae_iff.2 (null_of_fibres hκ hme h2)
  have key : ∀ M : Set Ω, MeasurableSet M → ∫ x, (P⟦M | m⟧) x ∂P = P.real M := fun M hM => by
    rw [integral_condExp hm, integral_indicator_const _ hM, smul_eq_mul, mul_one]
  have h4 : P.real N = P.real N' := by
    rw [← key N hN, ← key N' hN', integral_congr_ae h3]
  exact (measureReal_eq_measureReal_iff).1 h4

/-- A recorded variable with values in a standard Borel space is constant on a fibre. -/
theorem const_of_frozen {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {Q : Measure Ω}
    [IsProbabilityMeasure Q] (hm : m ≤ mΩ) (hf : ∀ E : Set Ω, MeasurableSet[m] E → Q E = 0 ∨ Q E = 1)
    {f : Ω → Y} (hY : Measurable[m] f) : ∃ y, ∀ᵐ x ∂Q, f x = y := by
  refine Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
  rcases hf _ (hY hU) with h | h
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h)
  · refine Or.inl ((prob_compl_eq_zero_iff (hm _ (hY hU))).2 h)

end CriticalFK.P1348
