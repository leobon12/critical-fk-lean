import CriticalFK.P100CutPoisson
import CriticalFK.P100Paths
import CriticalFK.P100Reference

/-! The projected law of the valid product outputs is the reference law, once the law of the
split of the field in the gauge window is known. Positivity at ALL real times is compared with
a bound at rational times: the two differ on lines of starting splits only. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P100
open CriticalFK.S05 CriticalFK.P102

/-! ## Positivity at all times and at rational times -/

abbrev RawPath := ℝ≥0 → Split

/-- `x + u s` is positive for all `s ≤ t`. -/
def Pos (t : ℝ≥0) (x : Split) (u : RawPath) : Prop := ∀ s ∈ Icc 0 t, x + u s ∈ positiveSplits

/-- a uniform bound at rational times and at `t` -/
def PosRat (t : ℝ≥0) (x : Split) (u : RawPath) : Prop :=
  ∃ n : ℕ, ∀ i, ∀ q : ℚ, 1 / ((n : ℝ) + 1) ≤ sideValue (x + u (min (rat q) t)) i

theorem sideValue_add (x y : Split) (i : Bool) : sideValue (x + y) i = sideValue x i + sideValue y i := by
  cases i <;> simp [sideValue]

theorem pos_iff (x : Split) : x ∈ positiveSplits ↔ ∀ i, 0 < sideValue x i := by
  simp [positiveSplits, sideValue, Bool.forall_bool, and_comm]

theorem continuous_side (i : Bool) : Continuous fun z : Split => sideValue z i := by
  cases i
  · exact continuous_fst
  · exact continuous_snd

theorem pos_of_posRat {t : ℝ≥0} {x : Split} {u : RawPath}
    (hr : ∀ s, ContinuousWithinAt (fun s => u (min s t)) (Ioi s) s) (h : PosRat t x u) : Pos t x u := by
  obtain ⟨n, hn⟩ := h
  intro s hs
  refine (pos_iff _).2 fun i => ?_
  have h1 : ContinuousWithinAt (fun s => -sideValue (x + u (min s t)) i) (Ioi s) s :=
    ((continuous_side i).continuousAt.comp_continuousWithinAt
      (continuousWithinAt_const.add (hr s))).neg
  have h2 := le_of_right_dense h1 (c := -(1 / ((n : ℝ) + 1))) fun q => neg_le_neg (hn i q)
  rw [min_eq_left hs.2] at h2
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- the infimum over rational times is zero in one coordinate -/
def Touch (t : ℝ≥0) (x : Split) (u : RawPath) : Prop :=
  ∃ i, (∀ q : ℚ, 0 ≤ sideValue (x + u (min (rat q) t)) i) ∧
    ∀ n : ℕ, ∃ q : ℚ, sideValue (x + u (min (rat q) t)) i < 1 / ((n : ℝ) + 1)

theorem posRat_or_touch {t : ℝ≥0} {x : Split} {u : RawPath} (h : Pos t x u) :
    PosRat t x u ∨ Touch t x u := by
  by_contra hc
  rw [not_or] at hc
  have p : ∀ i q, 0 < sideValue (x + u (min (rat q) t)) i := fun i q =>
    (pos_iff _).1 (h _ ⟨bot_le, min_le_right _ _⟩) i
  have b : ∀ i, ∃ n : ℕ, ∀ q, 1 / ((n : ℝ) + 1) ≤ sideValue (x + u (min (rat q) t)) i := by
    intro i
    by_contra hi
    push Not at hi
    exact hc.2 ⟨i, fun q => (p i q).le, hi⟩
  obtain ⟨n, hn⟩ := b false
  obtain ⟨m, hm⟩ := b true
  refine hc.1 ⟨max n m, fun i q => ?_⟩
  have mono : ∀ {k : ℕ}, k ≤ max n m → 1 / (((max n m : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
    intro k hk
    have : (k : ℝ) ≤ ((max n m : ℕ) : ℝ) := by exact_mod_cast hk
    gcongr
  cases i
  · exact (mono (le_max_left n m)).trans (hn q)
  · exact (mono (le_max_right n m)).trans (hm q)

theorem touch_line {t : ℝ≥0} {u : RawPath} {x : Split} (h : Touch t x u) :
    ∃ i, sideValue x i = -(⨅ q : ℚ, sideValue (u (min (rat q) t)) i) := by
  obtain ⟨i, h0, h1⟩ := h
  refine ⟨i, ?_⟩
  simp only [sideValue_add] at h0 h1
  have bdd : BddBelow (range fun q : ℚ => sideValue (u (min (rat q) t)) i) :=
    ⟨-sideValue x i, by rintro _ ⟨q, rfl⟩; linarith [h0 q]⟩
  have a : -sideValue x i ≤ ⨅ q : ℚ, sideValue (u (min (rat q) t)) i :=
    le_ciInf fun q => by linarith [h0 q]
  have b : ⨅ q : ℚ, sideValue (u (min (rat q) t)) i ≤ -sideValue x i := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨q, hq⟩ := h1 n
    exact (ciInf_le bdd q).trans (by linarith)
  linarith

theorem volume_line (i : Bool) (c : ℝ) : (volume : Measure Split) {x | sideValue x i = c} = 0 := by
  cases i
  · have : {x : Split | sideValue x false = c} = {c} ×ˢ univ := by ext; simp [sideValue]
    rw [this, Measure.volume_eq_prod, Measure.prod_prod]; simp
  · have : {x : Split | sideValue x true = c} = univ ×ˢ {c} := by ext; simp [sideValue]
    rw [this, Measure.volume_eq_prod, Measure.prod_prod]; simp

theorem touch_null (t : ℝ≥0) (u : RawPath) : (volume : Measure Split) {x | Touch t x u} = 0 := by
  refine measure_mono_null (t := ⋃ i : Bool, {x | sideValue x i =
    -(⨅ q : ℚ, sideValue (u (min (rat q) t)) i)}) (fun x hx => mem_iUnion.2 (touch_line hx)) ?_
  exact measure_iUnion_null fun i => volume_line i _

theorem measurable_rat (t : ℝ≥0) (i : Bool) (q : ℚ) :
    Measurable fun p : Split × RawPath => sideValue (p.1 + p.2 (min (rat q) t)) i :=
  (measurable_side i).comp (measurable_fst.add ((measurable_pi_apply _).comp measurable_snd))

theorem measurableSet_posRat (t : ℝ≥0) : MeasurableSet {p : Split × RawPath | PosRat t p.1 p.2} := by
  refine measurableSet_setOf.2 (Measurable.exists fun n => Measurable.forall fun i =>
    Measurable.forall fun q => ?_)
  exact measurableSet_setOf.1 (measurableSet_le measurable_const (measurable_rat t i q))

theorem measurableSet_touch (t : ℝ≥0) : MeasurableSet {p : Split × RawPath | Touch t p.1 p.2} := by
  refine measurableSet_setOf.2 (Measurable.exists fun i => Measurable.and
    (Measurable.forall fun q => ?_) (Measurable.forall fun n => Measurable.exists fun q => ?_))
  · exact measurableSet_setOf.1 (measurableSet_le measurable_const (measurable_rat t i q))
  · exact measurableSet_setOf.1 (measurableSet_lt (measurable_rat t i q) measurable_const)

/-- For paths which are right continuous almost surely and starting splits with a density, the
two notions of positivity agree almost surely. -/
theorem pos_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {ν : Measure Split}
    [SFinite ν] (hν : ν ≪ volume) (t : ℝ≥0) {U : Ω → RawPath} (hU : Measurable U)
    (hr : ∀ᵐ ω ∂P, ∀ s, ContinuousWithinAt (fun s => U ω (min s t)) (Ioi s) s) :
    ∀ᵐ p ∂ν.prod P, Pos t p.1 (U p.2) ↔ PosRat t p.1 (U p.2) := by
  have m : MeasurableSet {p : Split × Ω | Touch t p.1 (U p.2)} :=
    (measurable_fst.prodMk (hU.comp measurable_snd)) (measurableSet_touch t)
  have h0 : ∀ᵐ p ∂ν.prod P, ¬ Touch t p.1 (U p.2) := by
    rw [ae_iff]
    simp only [not_not]
    rw [Measure.prod_apply_symm m]
    simp only [lintegral_eq_zero_iff (measurable_measure_prodMk_right m)]
    exact Eventually.of_forall fun ω => hν (touch_null t (U ω))
  filter_upwards [h0, Measure.quasiMeasurePreserving_snd.ae hr] with p hp hrp
  exact ⟨fun h => (posRat_or_touch h).resolve_right hp, fun h => pos_of_posRat hrp h⟩

end CriticalFK.P100
#print axioms CriticalFK.P100.pos_ae
