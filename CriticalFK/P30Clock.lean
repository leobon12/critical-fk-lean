import CriticalFK.P30Len
import CriticalFK.P30EL

/-! P30: change of the clock, subpaths, comparison and the series law. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Times at which a monotone clock stands still. -/
def stops (f : C(Time, Time)) : Set Time := {c | ∃ x y, x < y ∧ f x = c ∧ f y = c}

theorem countable_stops {f : C(Time, Time)} (hf : Monotone f ∨ Antitone f) :
    (stops f).Countable := by
  rcases hf with hf | hf
  · exact hf.countable_setOfPred_two_preimages
  · exact hf.countable_setOfPred_two_preimages

omit [MeasurableSpace X] [BorelSpace X] in
theorem injOn_fibre (γ : Curve X) (f : C(Time, Time)) {x : X} (hx : x ∉ γ '' stops f) :
    InjOn f ((γ.comp f) ⁻¹' {x}) := by
  intro s hs t ht e
  by_contra hne
  refine hx ⟨f s, ?_, hs⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨s, t, h, rfl, e.symm⟩
  · exact ⟨t, s, h, e.symm, rfl⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem mult_comp_le (γ : Curve X) (f : C(Time, Time)) {x : X} (hx : x ∉ γ '' stops f) :
    S15.multiplicity (γ.comp f) x ≤ S15.multiplicity γ x :=
  ENat.toENNReal_le.2 (encard_le_encard_of_injOn (fun _ ht => ht) (injOn_fibre γ f hx))

omit [MeasurableSpace X] [BorelSpace X] in
theorem mult_comp_eq (γ : Curve X) (f : C(Time, Time)) (hs : Function.Surjective f) {x : X}
    (hx : x ∉ γ '' stops f) : S15.multiplicity (γ.comp f) x = S15.multiplicity γ x := by
  have h : f '' ((γ.comp f) ⁻¹' {x}) = γ ⁻¹' {x} := by
    ext t; constructor
    · rintro ⟨s, hs, rfl⟩; exact hs
    · intro ht; obtain ⟨s, rfl⟩ := hs t; exact ⟨s, ht, rfl⟩
  simp only [S15.multiplicity]
  rw [← h, (injOn_fibre γ f hx).encard_image]

theorem ae_notMem_countable {S : Set X} (h : S.Countable) :
    ∀ᵐ x ∂(Measure.hausdorffMeasure 1 : Measure X), x ∉ S :=
  compl_mem_ae_iff.2 (by simpa using hausdorff_countable h)

theorem arcMeasure_comp_le (γ : Curve X) (f : C(Time, Time)) (hf : Monotone f ∨ Antitone f) :
    arcMeasure (γ.comp f) ≤ arcMeasure γ := by
  refine withDensity_mono ?_
  filter_upwards [ae_notMem_countable ((countable_stops hf).image γ)] with x hx
  exact mult_comp_le γ f hx

theorem arcMeasure_comp_eq (γ : Curve X) (f : C(Time, Time)) (hs : Function.Surjective f)
    (hf : Monotone f ∨ Antitone f) : arcMeasure (γ.comp f) = arcMeasure γ := by
  refine withDensity_congr_ae ?_
  filter_upwards [ae_notMem_countable ((countable_stops hf).image γ)] with x hx
  exact mult_comp_eq γ f hs hx

theorem arcMeasure_subcurve {η γ : Curve X} (h : IsSubcurve η γ) :
    arcMeasure η ≤ arcMeasure γ := by
  obtain ⟨f, hf, rfl⟩ := h; exact arcMeasure_comp_le γ f hf

theorem comparison' (A : Measure X) {Γ Δ : Set (Curve X)} (h : MandatorySubcrossing Γ Δ) :
    extremalLength A Δ ≤ extremalLength A Γ :=
  extremalLength_le_of_arcMeasure_le fun γ hγ => by
    obtain ⟨η, h1, h2⟩ := h γ hγ; exact ⟨η, h1, arcMeasure_subcurve h2⟩

theorem series_general' (A : Measure X) (m : ℕ) (U : Fin m → Set X) (Δ : Fin m → Set (Curve X))
    (Γ : Set (Curve X)) (hU : ∀ i, MeasurableSet (U i))
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hΔ : ∀ i, ∀ γ ∈ Δ i, ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → γ t ∈ U i)
    (hΓ : ∀ i, MandatorySubcrossing Γ (Δ i)) :
    ∑ i, extremalLength A (Δ i) ≤ extremalLength A Γ :=
  series_of_arcMeasure_le hU hd (fun i γ hγ => arcMeasure_compl_of_open_part γ (hΔ i γ hγ))
    fun i γ hγ => by obtain ⟨η, h1, h2⟩ := hΓ i γ hγ; exact ⟨η, h1, arcMeasure_subcurve h2⟩

theorem arcMeasure_const (x : X) : arcMeasure (ContinuousMap.const Time x) = 0 := by
  rw [← Measure.measure_univ_eq_zero, arcMeasure_univ_eq]
  exact eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)

end CriticalFK.P30
