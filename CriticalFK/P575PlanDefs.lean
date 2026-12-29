import CriticalFK.P574Selection
import CriticalFK.P575Dilation
import CriticalFK.I01StatementsS20General1
import CriticalFK.I01StatementsWitnessAnalysis

/-! Measurable scalar readings and the deterministic selection interfaces for P575. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P575

def shift {d : ℕ} (w : I01.PassageArray d) : I01.PassageArray d :=
  fun h => w (h + 1)

def selected {d : ℕ} (x : I01.BaseReading d) : I01.ApertureReading d :=
  let b := I01.positiveHalf x.main
  x.aperture b.coordinate (!b.forward)

def marginScore {d : ℕ} (x : I01.BaseReading d) : ℝ≥0∞ :=
  if S20.ExactlyOnePositive x.main then ⨆ K, (selected x).margin K else 0

/-- The event on which the interference assertion is required. -/
def Guard {d : ℕ} (x : I01.BaseReading d) : Prop :=
  S20.ExactlyOnePositive x.main ∧ S20.Protected (I01.passageOf x) ∧
    (I01.passageOf x).transfer ≠ .initialWall

/-- Mask outside the protected event, so that stationarity applies to a scalar
on the whole probability space. `false` reads seeds; `true` reads consumption. -/
def helperScore {d : ℕ} (q : Bool) (k : Fin (2*d)) (x : I01.BaseReading d) : ℝ≥0∞ :=
  if Guard x then
    if q then ((selected x).helper k).consumption else ((selected x).helper k).seedDistance
  else 0

def HelperDichotomy {d : ℕ} (g : I01.ApertureReading d) : Prop :=
  ∀ k, ((g.helper k).seedDistance = 0 ∨ (g.helper k).seedDistance = ∞) ∧
    ((g.helper k).consumption = 0 ∨ (g.helper k).consumption = ∞)

/-- An array-level assertion along every actual joint extraction. -/
def ForArrays (Q : (c : S20.ScaleParameters) → Measure (I01.PassageArray c.moment) → Prop) :
    Prop :=
  I01.ForFailure fun c buffers s interval => ∀ φ ν,
    I01.IsPassageExtraction c buffers s interval φ ν → Q c ν

def NearLinkBound (S : S20.TangentSystem I01.HelperSample) : Prop :=
  ∀ M ε : ℝ, 0 < M → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    S.limitLaw {x | S20.ExactlyOnePositive x.main ∧ x.exteriorMargin = 0} ≤
      S20.typicalLaw S.scales S.mainExperiment n (S.nearLinkEvent n M C) + ENNReal.ofReal ε

def ApertureConclusion (x : S20.PassageObservation) : Prop :=
  S20.ExactlyOnePositive x.main → x.crossingDistance = ∞ ∧
    (x.exteriorMargin = 0 ∨ S20.Protected x) ∧ x.transfer ≠ .none

def InterferenceConclusion (x : S20.PassageObservation) : Prop :=
  S20.ExactlyOnePositive x.main → S20.Protected x → x.transfer ≠ .initialWall →
    (x.accessible = true ∧ x.helperStartOffset = 0 ∧ x.helperStartPerimeter = ∞) ∨
    (x.earlierConsumption = true ∧ (∀ a, x.sourceDistances a = ∞) ∧ x.ladderError < ∞)

def observationTuple (x : S20.PassageObservation) :=
  (x.main, x.helper, x.transfer, x.protectedDirection, x.crossingDistance, x.exteriorMargin,
    x.helperStartPerimeter, x.helperStartOffset, x.helperExecutedTime,
    x.accessible, x.earlierConsumption, x.sourceDistances, x.ladderError)

lemma measurable_observationTuple : Measurable observationTuple :=
  measurable_comap_iff.mp measurable_id

lemma measurableSet_apertureConclusion : MeasurableSet {x | ApertureConclusion x} := by
  have h := measurable_observationTuple
  have hmain := h.fst P574.measurableSet_onePositive
  have hcross := h.snd.snd.snd.snd.fst (measurableSet_singleton ∞)
  have hmargin := h.snd.snd.snd.snd.snd.fst
  have hkind := (h.snd.snd.fst (measurableSet_singleton S20.TransferKind.none)).compl
  exact hmain.imp (hcross.inter
    (((hmargin (measurableSet_singleton 0)).union
      (hmargin (measurableSet_singleton ∞))).inter hkind))

lemma measurableSet_interferenceConclusion : MeasurableSet {x | InterferenceConclusion x} := by
  have h := measurable_observationTuple
  have hmain := h.fst P574.measurableSet_onePositive
  have hmargin := h.snd.snd.snd.snd.snd.fst (measurableSet_singleton ∞)
  have hkind := (h.snd.snd.fst (measurableSet_singleton S20.TransferKind.initialWall)).compl
  have hper := h.snd.snd.snd.snd.snd.snd.fst (measurableSet_singleton ∞)
  have hoff := h.snd.snd.snd.snd.snd.snd.snd.fst (measurableSet_singleton (0 : ℝ))
  have hav := h.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (measurableSet_singleton true)
  have hearly := h.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (measurableSet_singleton true)
  have hsource : MeasurableSet {x : S20.PassageObservation | ∀ a, x.sourceDistances a = ∞} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun a =>
      ((measurable_pi_apply a).comp h.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst)
        (measurableSet_singleton ∞)
  have hladder : MeasurableSet {x : S20.PassageObservation | x.ladderError < ∞} := measurableSet_lt
    h.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd measurable_const
  exact hmain.imp (hmargin.imp (hkind.imp
    ((hav.inter (hoff.inter hper)).union (hearly.inter (hsource.inter hladder)))))

lemma measurable_shift {d : ℕ} : Measurable (shift (d := d)) :=
  Measurable.of_eval fun h => measurable_pi_apply (h + 1)

lemma measurable_base {d : ℕ} (h : ℤ) (a : Fin d) :
    Measurable (fun w : I01.PassageArray d => w h a) :=
  (measurable_pi_apply a).comp (measurable_pi_apply h)

lemma measurable_selected {d : ℕ} : Measurable (selected (d := d)) := by
  apply P574.measurable_cases (fun x : I01.BaseReading d => I01.positiveHalf x.main)
    (fun b => P574.measurable_main (P574.measurableSet_half b))
    (fun b x => x.aperture b.coordinate (!b.forward))
  exact fun b => P574.measurable_aperture b.coordinate (!b.forward)

lemma measurableSet_positive {d : ℕ} :
    MeasurableSet {x : I01.BaseReading d | S20.ExactlyOnePositive x.main} :=
  P574.measurable_main P574.measurableSet_onePositive

lemma measurable_margin {d : ℕ} :
    Measurable (fun x : I01.BaseReading d => (I01.passageOf x).exteriorMargin) :=
  Measurable.iSup fun K => (P574.measurable_margin K).comp measurable_selected

lemma measurableSet_guard {d : ℕ} : MeasurableSet {x : I01.BaseReading d | Guard x} := by
  have hkind := P574.measurable_kind.comp (measurable_selected (d := d))
  exact measurableSet_positive.inter ((measurable_margin (measurableSet_singleton ∞)).inter
    ((hkind (measurableSet_singleton S20.TransferKind.initialWall)).compl))

lemma measurable_marginScore {d : ℕ} : Measurable (marginScore (d := d)) :=
  measurable_margin.ite measurableSet_positive measurable_const

lemma measurable_helperScore {d : ℕ} (q : Bool) (k : Fin (2*d)) :
    Measurable (helperScore q k) := by
  have hm := P574.measurable_helperTuple.comp
    ((P574.measurable_helper k).comp measurable_selected)
  have hs : Measurable (fun x : I01.BaseReading d => ((selected x).helper k).seedDistance) :=
    hm.snd.snd.snd.snd.snd.fst
  have hc : Measurable (fun x : I01.BaseReading d => ((selected x).helper k).consumption) :=
    hm.snd.snd.snd.snd.snd.snd.fst
  cases q
  · exact hs.ite measurableSet_guard measurable_const
  · exact hc.ite measurableSet_guard measurable_const

lemma shellRatio_gt_one {c : S20.ScaleParameters} (hc : c.Valid) :
    (1 : ℝ≥0∞) < c.shellRatio := by
  have h : 2 ≤ c.shellRatio := hc.2.2.2.2.2.2.2
  exact_mod_cast (show 1 < c.shellRatio by omega)

/-- Turn covariance of the masked margin into the margin alternative. -/
lemma margin_alternative {c : S20.ScaleParameters}
    (ν : Measure (I01.PassageArray c.moment)) [IsFiniteMeasure ν]
    (hc : c.Valid) (hν : ν.map shift = ν) (a : Fin c.moment)
    (hd : ∀ᵐ w ∂ν, marginScore (w 1 a) = c.shellRatio * marginScore (w 0 a)) :
    ∀ᵐ w ∂ν, S20.ExactlyOnePositive (w 0 a).main →
      (I01.passageOf (w 0 a)).exteriorMargin = 0 ∨ S20.Protected (I01.passageOf (w 0 a)) := by
  have h := stationary_dilation_zero_or_top ν shift measurable_shift hν
    (fun w => marginScore (w 0 a)) (measurable_marginScore.comp (measurable_base 0 a))
    c.shellRatio (shellRatio_gt_one hc) hd
  filter_upwards [h] with w hw
  intro hp
  simpa only [marginScore, ite_eq_left hp, S20.Protected, I01.passageOf, selected] using hw

/-- Every helper distance is zero or infinite on the protected event. -/
lemma helper_dichotomy {c : S20.ScaleParameters}
    (ν : Measure (I01.PassageArray c.moment)) [IsFiniteMeasure ν]
    (hc : c.Valid) (hν : ν.map shift = ν) (a : Fin c.moment)
    (hd : ∀ q k, ∀ᵐ w ∂ν,
      helperScore q k (w 1 a) = c.shellRatio * helperScore q k (w 0 a)) :
    ∀ᵐ w ∂ν, Guard (w 0 a) → HelperDichotomy (selected (w 0 a)) := by
  have h : ∀ q k, ∀ᵐ w ∂ν,
      helperScore q k (w 0 a) = 0 ∨ helperScore q k (w 0 a) = ∞ := by
    intro q k
    exact stationary_dilation_zero_or_top ν shift measurable_shift hν
      (fun w => helperScore q k (w 0 a))
      ((measurable_helperScore q k).comp (measurable_base 0 a))
      c.shellRatio (shellRatio_gt_one hc) (hd q k)
  have hall := ae_all_iff.mpr fun q => ae_all_iff.mpr (h q)
  filter_upwards [hall] with w hw
  intro hg k
  constructor
  · simpa [helperScore, hg] using hw false k
  · simpa [helperScore, hg] using hw true k

/-- No first consumption and a surviving selected seed imply accessibility. -/
lemma accessible_of_selected {d : ℕ} (x : I01.BaseReading d)
    (hp : S20.ExactlyOnePositive x.main) (j : Fin (2*d))
    (hn : I01.nearHelper (selected x) = some j)
    (he : I01.interferingHelper (selected x) = none)
    (hj : ((selected x).helper j).available = true ∧
      ((selected x).helper j).offset.toReal = 0 ∧ ((selected x).helper j).perimeter = ∞) :
    (I01.passageOf x).accessible = true ∧ (I01.passageOf x).helperStartOffset = 0 ∧
      (I01.passageOf x).helperStartPerimeter = ∞ := by
  simp only [selected] at hn he hj
  simpa [I01.passageOf, hn, he, hp] using hj

lemma consumption_of_selected {d : ℕ} (x : I01.BaseReading d) (k : Fin (2*d))
    (he : I01.interferingHelper (selected x) = some k)
    (hs : ∀ i, ((selected x).helper k).source i = ∞)
    (hl : ((selected x).helper k).ladder < ∞) :
    (I01.passageOf x).earlierConsumption = true ∧
      (∀ i, (I01.passageOf x).sourceDistances i = ∞) ∧ (I01.passageOf x).ladderError < ∞ := by
  simp only [selected] at he hs hl
  simpa [I01.passageOf, he] using And.intro hs hl

end CriticalFK.P575
