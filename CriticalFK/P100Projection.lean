import CriticalFK.S05DefsTransfer
import CriticalFK.P90Strip
import CriticalFK.P91Circle
import CriticalFK.S04DefsChecks2

/-! The length projection of strip outputs is a Borel map, everywhere (not only almost
everywhere), and it is a function of the invariant cut observations and the field. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P100
open CriticalFK.S05

/-! ## Integrals against a varying measure -/

theorem integral_formula {X : Type*} [MeasurableSpace X] (μ : Measure X) {f : X → ℝ}
    (hf : Measurable f) : ∫ x, f x ∂μ = if ∫⁻ x, ‖f x‖ₑ ∂μ < ⊤ then
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal - (∫⁻ x, ENNReal.ofReal (-f x) ∂μ).toReal else 0 := by
  split_ifs with h
  · exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part ⟨hf.aestronglyMeasurable, h⟩
  · exact integral_undef fun hi => h hi.2

theorem measurable_integral_measure {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) : Measurable fun μ : Measure X => ∫ x, f x ∂μ := by
  simp_rw [integral_formula _ hf]
  exact Measurable.ite (measurableSet_lt (Measure.measurable_lintegral hf.enorm) measurable_const)
    ((Measure.measurable_lintegral hf.ennreal_ofReal).ennreal_toReal.sub
      (Measure.measurable_lintegral hf.neg.ennreal_ofReal).ennreal_toReal) measurable_const

theorem integral_same {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {f : X → ℝ}
    (hf : Measurable f) (h : ∀ g : ℝ → ℝ≥0∞, Measurable g → ∫⁻ x, g (f x) ∂μ = ∫⁻ x, g (f x) ∂ν) :
    ∫ x, f x ∂μ = ∫ x, f x ∂ν := by
  rw [integral_formula μ hf, integral_formula ν hf, h (fun r => ‖r‖ₑ) measurable_enorm,
    h ENNReal.ofReal ENNReal.measurable_ofReal,
    h (fun r => ENNReal.ofReal (-r)) measurable_neg.ennreal_ofReal]

/-! ## The compensated change read from the cuts -/

def cutSet (i : Bool) (t : ℝ≥0) (n : ℕ) : Set CutAtom :=
  {a | a.1 ≤ t ∧ a.2.1 = i ∧ (1 / 2 : ℝ) ^ n < a.2.2.2.1}
def signedSize (a : CutAtom) : ℝ := if a.2.2.1 then a.2.2.2.1 else -a.2.2.2.1

theorem measurableSet_cutSet (i : Bool) (t : ℝ≥0) (n : ℕ) : MeasurableSet (cutSet i t n) :=
  (measurableSet_le measurable_fst measurable_const).inter
    ((measurable_snd.fst (measurableSet_singleton i)).inter
      (measurableSet_lt measurable_const measurable_snd.snd.snd.fst))

theorem measurable_signedSize : Measurable signedSize := by
  refine Measurable.ite ?_ measurable_snd.snd.snd.fst measurable_snd.snd.snd.fst.neg
  exact measurable_snd.snd.fst (measurableSet_singleton true)

def cutTerm (i : Bool) (t : ℝ≥0) (n : ℕ) : CutAtom → ℝ := (cutSet i t n).indicator signedSize

theorem measurable_cutTerm (i : Bool) (t : ℝ≥0) (n : ℕ) : Measurable (cutTerm i t n) :=
  measurable_signedSize.indicator (measurableSet_cutSet i t n)

theorem cutsChange_eq (γ : ℝ) (C : CutConfiguration) (i : Bool) (t : ℝ≥0) :
    cutsChange γ C i t = limUnder atTop fun n : ℕ => (∫ a, cutTerm i t n a ∂C) -
      (t : ℝ) * ((jumpCoefficient γ true - jumpCoefficient γ false) /
        (index γ - 1) * ((1 / 2 : ℝ) ^ n) ^ (1 - index γ)) := by
  unfold cutsChange cutTerm
  simp_rw [integral_indicator (measurableSet_cutSet i t _)]
  rfl

theorem measurable_cutsChange (γ : ℝ) (i : Bool) (t : ℝ≥0) :
    Measurable fun C : CutConfiguration => cutsChange γ C i t := by
  simp_rw [cutsChange_eq]
  exact (StronglyMeasurable.limUnder fun n =>
    ((measurable_integral_measure (measurable_cutTerm i t n)).sub_const _).stronglyMeasurable).measurable

theorem cutsChange_same (γ : ℝ) {C C' : CutConfiguration} (h : SameCutObservations γ C C')
    (i : Bool) (t : ℝ≥0) : cutsChange γ C i t = cutsChange γ C' i t := by
  rw [cutsChange_eq, cutsChange_eq]
  congr 1
  funext n
  rw [integral_same (measurable_cutTerm i t n) fun g hg =>
    h _ (hg.comp (measurable_cutTerm i t n)) ?_]
  intro s j p l d d' f _ _ _ _ _ _ _
  rfl

/-! ## The split of the field -/

theorem measurable_compactify : Measurable S04.compactify := by
  unfold S04.compactify S04.cayley
  exact ((Complex.measurable_exp.sub_const _).div (Complex.measurable_exp.add_const _))

theorem measurable_stripLength {γ : ℝ} (hγ : γ ≠ 2) : Measurable (S04.stripLength γ) := by
  have h1 : Measurable (S04.stripRawBoundary γ) :=
    (Measure.measurable_map _ P90.measurable_stripBoundary).comp
      ((S04C3.meas_qLen γ).comp (measurable_chg γ S06P9.conf_log))
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e : (fun h => S04.stripLength γ h s) = fun h => ENNReal.ofReal (S04.boundaryScale γ) *
      ((ENNReal.ofReal (S04.gap γ))⁻¹ * S04.stripRawBoundary γ h s) := by
    funext h
    simp only [S04.stripLength, S04.stripLengthInitial, ite_eq_right hγ, S04.stripBoundaryBelow,
      Measure.smul_apply, smul_eq_mul]
  rw [e]
  exact (((Measure.measurable_coe hs).comp h1).const_mul _).const_mul _

theorem finiteVersion_apply {X : Type*} [MeasurableSpace X] (μ : Measure X) (s : Set X) :
    (S04.finiteVersion μ : Measure X) s = if μ univ < ⊤ then μ s else 0 := by
  by_cases h : IsFiniteMeasure μ
  · rw [S04.finiteVersion_eq μ, ite_eq_left h.measure_univ_lt_top]
  · have e : S04.finiteVersion μ = 0 := by
      unfold S04.finiteVersion
      exact dite_eq_right h
    rw [e, ite_eq_right fun k => h ⟨k⟩]
    rfl

theorem measurable_boundaryMass {γ : ℝ} (hγ : γ ≠ 2) {s : Set ℂ} (hs : MeasurableSet s) :
    Measurable fun h : S04.StripField => ((S04.diskState γ h).2.2 : Measure ℂ) s := by
  have h1 : Measurable fun h => (S04.stripLength γ h).map S04.compactify :=
    (Measure.measurable_map _ measurable_compactify).comp (measurable_stripLength hγ)
  have e : (fun h : S04.StripField => ((S04.diskState γ h).2.2 : Measure ℂ) s) = fun h =>
      if ((S04.stripLength γ h).map S04.compactify) univ < ⊤ then
        ((S04.stripLength γ h).map S04.compactify) s else 0 := by
    funext h
    exact finiteVersion_apply _ s
  rw [e]
  exact Measurable.ite (measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp h1)
    measurable_const) ((Measure.measurable_coe hs).comp h1) measurable_const

theorem measurable_splitOfField {γ : ℝ} (hγ : γ ≠ 2) : Measurable (splitOfField γ) := by
  have mA : MeasurableSet (S04.initialArc (-1) (S04.turn (-1) 1)) :=
    (measurableSet_eq_fun measurable_norm measurable_const).inter
      (measurableSet_lt (P91.measurable_turn_right (-1)) measurable_const)
  have hx : Measurable fun h : S04.StripField =>
      (S04.arcMeasure (S04.diskState γ h).2.2 (-1) 1 univ).toReal := by
    simp only [S04.arcMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measurable_boundaryMass hγ mA).ennreal_toReal
  have ht : Measurable fun h : S04.StripField =>
      (((S04.diskState γ h).2.2 : Measure ℂ) univ).toReal :=
    (measurable_boundaryMass hγ MeasurableSet.univ).ennreal_toReal
  exact hx.prodMk (ht.sub hx)

/-! ## The projection -/

theorem measurable_increments (γ : ℝ) (s : ℝ≥0) :
    Measurable fun o : StripOutput => outputIncrements γ o s :=
  ((measurable_cutsChange γ false s).comp measurable_fst).prodMk
    ((measurable_cutsChange γ true s).comp measurable_fst)

theorem measurable_backtracked {γ : ℝ} (hγ : γ ≠ 2) (t s : ℝ≥0) :
    Measurable fun o : StripOutput => backtracked γ t o s :=
  (((measurable_splitOfField hγ).comp measurable_snd).sub (measurable_increments γ t)).add
    (measurable_increments γ s)

theorem measurable_outputProjection {γ : ℝ} (hγ : γ ≠ 2) (t : ℝ≥0) :
    Measurable (outputProjection γ t) :=
  (measurable_backtracked hγ t 0).prodMk
    (measurable_pi_iff.2 fun s => measurable_increments γ (min s t))

/-- Two outputs with the same field and the same invariant cut observations. -/
def SameOutput (γ : ℝ) (o o' : StripOutput) : Prop :=
  SameCutObservations γ o.1 o'.1 ∧ o.2 = o'.2

theorem increments_same (γ : ℝ) {o o' : StripOutput} (h : SameOutput γ o o') (s : ℝ≥0) :
    outputIncrements γ o s = outputIncrements γ o' s := by
  unfold outputIncrements
  rw [cutsChange_same γ h.1, cutsChange_same γ h.1]

theorem projection_same (γ : ℝ) (t : ℝ≥0) {o o' : StripOutput} (h : SameOutput γ o o') :
    outputProjection γ t o = outputProjection γ t o' := by
  unfold outputProjection backtracked
  simp only [increments_same γ h, h.2]

theorem valid_same (γ : ℝ) (t : ℝ≥0) {o o' : StripOutput} (h : SameOutput γ o o') :
    o ∈ validOutput γ t ↔ o' ∈ validOutput γ t := by
  unfold validOutput backtracked
  simp only [mem_ofPred_eq, increments_same γ h, h.2]

theorem invariant_iff (γ : ℝ) (f : StripOutput → ℝ≥0∞) :
    OutputInvariant γ f ↔ ∀ o o', SameOutput γ o o' → f o = f o' := by
  constructor
  · rintro h ⟨a, x⟩ ⟨b, y⟩ ⟨h1, h2⟩
    obtain rfl : x = y := h2
    exact h a b x h1
  · exact fun h a b x hab => h (a, x) (b, x) ⟨hab, rfl⟩

end CriticalFK.P100
