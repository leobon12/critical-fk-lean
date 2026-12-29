import CriticalFK.S05DefsLimits
import MoT.Pf.S18_N7ma
import IGBlueprint.Lib.N76_1ScalarReadings

/-! P101: infima over measurable families of real sets are measurable up to null sets (projection theorem).
Applied to the horizontal centering `S05.fieldGauge` of a strip field. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P101

section Inf
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- The real infimum, with its value zero for the empty set and for sets without lower bound. -/
theorem aemeasurable_sInf {E : X → Set ℝ} (H : ∀ c : ℝ, NullMeasurableSet {x | ∃ u ∈ E x, u < c} ν) :
    AEMeasurable (fun x => sInf (E x)) ν := by
  have h1 : NullMeasurableSet {x | (E x).Nonempty} ν := by
    have e : {x | (E x).Nonempty} = ⋃ n : ℕ, {x | ∃ u ∈ E x, u < (n : ℝ)} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨n, hn⟩ := exists_nat_gt u
        exact ⟨n, u, hu, hn⟩
      · rintro ⟨n, u, hu, -⟩
        exact ⟨u, hu⟩
    rw [e]; exact NullMeasurableSet.iUnion fun n => H n
  have h2 : NullMeasurableSet {x | BddBelow (E x)} ν := by
    have e : {x | BddBelow (E x)} = ⋃ n : ℕ, {x | ∃ u ∈ E x, u < -(n : ℝ)}ᶜ := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, mem_compl_iff, not_exists, not_and, not_lt]
      constructor
      · rintro ⟨b, hb⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (-b)
        exact ⟨n, fun u hu => by have := hb hu; linarith⟩
      · rintro ⟨n, hn⟩
        exact ⟨-(n : ℝ), fun u hu => hn u hu⟩
    rw [e]; exact NullMeasurableSet.iUnion fun n => (H _).compl
  have h3 : NullMeasurable (fun x => sInf (E x)) ν := by
    refine @measurable_of_Iio ℝ (NullMeasurableSpace X ν) _ _ _ _ _ _ _ _ fun c => ?_
    have e : {x | sInf (E x) < c} = {x | (E x).Nonempty ∧ BddBelow (E x)} ∩ {x | ∃ u ∈ E x, u < c} ∪
          {x | (E x).Nonempty ∧ BddBelow (E x)}ᶜ ∩ {_x | 0 < c} := by
      ext x
      by_cases hx : (E x).Nonempty ∧ BddBelow (E x)
      · refine (csInf_lt_iff hx.2 hx.1).trans ⟨fun h => Or.inl ⟨hx, h⟩, ?_⟩
        rintro (h | h)
        exacts [h.2, absurd hx h.1]
      · have h0 : sInf (E x) = 0 := by
          by_cases h : (E x).Nonempty
          · exact Real.sInf_of_not_bddBelow fun h' => hx ⟨h, h'⟩
          · rw [not_nonempty_iff_eq_empty.1 h, Real.sInf_empty]
        show sInf (E x) < c ↔ _
        rw [h0]
        refine ⟨fun h => Or.inr ⟨hx, h⟩, ?_⟩
        rintro (h | h)
        exacts [absurd h.1 hx, h.2]
    show NullMeasurableSet {x | sInf (E x) < c} ν
    rw [e]
    exact ((h1.inter h2).inter (H c)).union ((h1.inter h2).compl.inter (MeasurableSet.const _).nullMeasurableSet)
  exact h3.aemeasurable

variable [SFinite ν]

theorem aemeasurable_sInf_section {E : Set (X × ℝ)} (hE : MeasurableSet E) :
    AEMeasurable (fun x => sInf {u | (x, u) ∈ E}) ν := by
  refine aemeasurable_sInf fun c => ?_
  have h := MoT.Pf.S18_N7m.nullMeasurableSet_proj ν (hE.inter (measurableSet_lt measurable_snd (measurable_const (a := c))))
  exact h

theorem aemeasurable_sSup_range {A : X × ℝ → ℝ} (hA : Measurable A) :
    AEMeasurable (fun x => sSup (range fun u => A (x, u))) ν := by
  have h : AEMeasurable (fun x => sInf (range fun u => -A (x, u))) ν := by
    refine aemeasurable_sInf fun c => ?_
    have h := MoT.Pf.S18_N7m.nullMeasurableSet_proj ν (measurableSet_lt hA.neg (measurable_const (a := c)))
    convert h using 1
    ext x
    simp
  refine h.neg.congr (ae_of_all _ fun x => ?_)
  show -sInf (range fun u => -A (x, u)) = _
  rw [Real.sInf_def, neg_neg]
  congr 1
  ext v
  simp [neg_eq_iff_eq_neg]

/-- First place where a measurable function attains its supremum. -/
theorem aemeasurable_argmax {A : X × ℝ → ℝ} (hA : Measurable A) :
    AEMeasurable (fun x => sInf {u | A (x, u) = sSup (range fun u => A (x, u))}) ν := by
  have h1 := aemeasurable_sSup_range (ν := ν) hA
  have h2 := aemeasurable_sInf_section (ν := ν) (measurableSet_eq_fun hA (h1.measurable_mk.comp measurable_fst))
  refine h2.congr (h1.ae_eq_mk.mono fun x hx => ?_)
  show sInf {u | A (x, u) = h1.mk _ x} = _
  rw [← hx]

end Inf

/-! ## The centering of a strip field -/

theorem measurable_setIntegral {B : Type} [MeasurableSpace B] {F : B × ℝ → ℝ} (hF : Measurable F) (s : Set ℝ) :
    Measurable fun b => ∫ a in s, F (b, a) :=
  (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict s)).measurable

theorem measurable_circleAt (r : ℝ) : Measurable fun q : (S04.StripField × ℝ) × ℝ =>
    quantumCircle q.1.1 ((q.1.2 : ℂ) + (q.2 : ℂ) * Complex.I) r := by
  have h1 : Measurable fun q : (S04.StripField × ℝ) × ℝ => (q.1.2 : ℂ) + (q.2 : ℂ) * Complex.I :=
    (Complex.measurable_ofReal.comp measurable_fst.snd).add ((Complex.measurable_ofReal.comp measurable_snd).mul_const _)
  have h2 : Measurable fun q : (S04.StripField × ℝ) × ℝ => (q.1.1, (q.1.2 : ℂ) + (q.2 : ℂ) * Complex.I, r) :=
    measurable_fst.fst.prodMk (h1.prodMk measurable_const)
  exact (Lib.N76_1Readings.measurable_quantumCircle quantumStrip).comp h2

theorem measurable_transverse : Measurable fun q : S04.StripField × ℝ => S05.transverseAverage q.1 q.2 := by
  have h : ∀ n : ℕ, Measurable fun q : S04.StripField × ℝ =>
      (Real.pi)⁻¹ * ∫ a in Ioo (1 / ((n : ℝ) + 1)) (Real.pi - 1 / ((n : ℝ) + 1)),
        quantumCircle q.1 ((q.2 : ℂ) + (a : ℂ) * Complex.I) (1 / (2 * ((n : ℝ) + 1))) := fun n =>
    (measurable_setIntegral (measurable_circleAt (1 / (2 * ((n : ℝ) + 1)))) _).const_mul _
  exact measurable_limUnder h

theorem aemeasurable_gauge (ν : Measure S04.StripField) [SFinite ν] : AEMeasurable S05.fieldGauge ν :=
  aemeasurable_argmax measurable_transverse

end CriticalFK.P101
