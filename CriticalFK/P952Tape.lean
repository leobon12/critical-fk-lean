import CriticalFK.P480Core

/-! P952: the word of the finished exploration of one fixed disk, driven by independent coins. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P952
open S48 F14 P480

/-- The probability of a word, for a fixed disk. -/
def tapeMass (b : S08.SideLengths) (D : S08.Filling) (w : List Step) : ℝ≥0∞ :=
  seqLaw {v | ∃ l, Full (coinsOf v) D b w l}

theorem tapeMass_nil {b : S08.SideLengths} {D : S08.Filling} (hD : D.1=b.perimeter) :
    (volume : Measure unitInterval) {c | HaltS (coin c) b D} ≤ tapeMass b D [] := by
  have h := seq_head_tail (haltS_measurable b D) MeasurableSet.univ
  rw [measure_univ,mul_one] at h
  rw [← h]
  exact measure_mono fun v hv => ⟨[D],hD,rfl,hv.1⟩

theorem words_measurable (b : S08.SideLengths) (D : S08.Filling) (w : List Step) :
    MeasurableSet {v | ∃ l, Full (coinsOf v) D b w l} := by
  simp only [ofPred_exists]
  exact .iUnion fun l => coinsOf_measurable (full_measurable w D b l)

theorem tapeMass_cons {b c : S08.SideLengths} {D C E : S08.Filling} {a : Step}
    (hD : D.1=b.perimeter) (hc : S08.lengthStep b a=some c) (h : FAttach D a C E) (w : List Step) :
    (volume : Measure unitInterval) (fitSet a)*tapeMass c E w ≤ tapeMass b D (a::w) := by
  rw [tapeMass,← seq_head_tail (fitSet_measurable a) (words_measurable c E w)]
  apply measure_mono
  rintro v ⟨hv,l,hl⟩
  exact ⟨C::l,C,l,E,c,rfl,hD,hc,hv,h,hl⟩

/-- Averaging over the critical disk gives at most the stopped word law. -/
theorem tapeMass_average (b : S08.SideLengths) (w : List Step) :
    ∫⁻ D, tapeMass b D w ∂crit b.perimeter ≤ stopLaw b {w} := by
  let S : Set Sample := {x | ∃ l, Full (coinsOf x.2) x.1 b w l}
  have hS : MeasurableSet S := countable_fst_measurable fun D => words_measurable b D w
  have h1 : ∫⁻ D, tapeMass b D w ∂crit b.perimeter=sampleLaw b.perimeter S := by
    rw [sampleLaw,Measure.prod_apply hS]
    rfl
  have hj : Measurable asSeq := measurable_of_countable _
  have h2 : runLaw b (Prod.fst ⁻¹' {w})=stopLaw b {w} := by
    rw [runLaw,Measure.bind_apply (measurable_fst (measurableSet_singleton _))
      (measurable_of_countable _).aemeasurable]
    have : ∀ v : List Step, ((Measure.infinitePi (fillLaw b v)).map (Prod.mk v)) (Prod.fst ⁻¹' {w})=
        ({w} : Set (List Step)).indicator 1 v := by
      intro v
      rw [Measure.map_apply measurable_prodMk_left (measurable_fst (measurableSet_singleton _))]
      by_cases hv : v=w
      · subst hv
        rw [show Prod.mk v ⁻¹' (Prod.fst ⁻¹' {v})=(univ : Set (ℕ → S08.Filling)) from by ext; simp]
        simp
      · rw [show Prod.mk v ⁻¹' (Prod.fst ⁻¹' {w})=(∅ : Set (ℕ → S08.Filling)) from by ext; simp [hv]]
        simp [hv]
    simp only [this]
    exact lintegral_indicator_one (measurableSet_singleton _)
  rw [h1,← h2,← core b,Measure.map_apply hj (measurable_fst (measurableSet_singleton _)),
    Measure.map_apply (ex_measurable b) .of_discrete]
  apply measure_mono
  rintro x ⟨l,hl⟩
  change (ex b x).1=w
  rw [ex_eq hl]

end CriticalFK.P952
