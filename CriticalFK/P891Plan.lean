import CriticalFK.P891Codes

/-! Independent descriptive-set-theoretic obligations for P719.Gap4. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped Classical ENNReal

namespace CriticalFK.P891
open S49 ST3

/-- Borel regularity of continuous codes on the punctured closed disk.
Restrict to `ring 0` and use `MoT.Pf.S23_T1.isClosed_differentiable`.
Injectivity is the complement of countably many compact collision events,
as in `MoT.Pf.S23_T1.measurableSet_component` (S23_T1a.lean). -/
def Gap1 : Prop := MeasurableSet chartGood

/-- Borel image tests for a Borel family of conformal chart codes.
The interior image is open. Test inclusions using rational closed balls
and compact exhaustions, as in `MoT.Pf.S23_T1.subset_range_iff`.
Use `P170.measurableSet_inner` for the loop interior and the compact
trace reader `P39` for the boundary; boundary images are compact.
This job assumes regularity on an arbitrary Borel set B, independently
of Gap1. -/
def Gap2 : Prop := ∀ B : Set ChartCode, MeasurableSet B → B ⊆ chartGood →
  MeasurableSet {p : Loop × ChartCode | p.2 ∈ B ∧ imageMatch p.1 p.2}

/-- Transfer universal completion measurability to truncated loop failures.
Use `P140.enumerator_spec` (P140Loops) to express the occurrence quantifier
as a countable union. The simple-loop locus is analytic by projecting
injective parametrizations (`P38.measurableSet_injective_parametrization`).
Depth is Borel by `P613.measurable_depth` (P613Count); area is read by
integrating the Borel interior relation `P170.measurableSet_inner`.
Apply the supplied null-measurability to the image law of each reader. -/
def Gap3 : Prop := ∀ P : PField → Loop → Prop,
  (∀ ν : Measure (PField × Loop), SFinite ν →
    NullMeasurableSet {q | P q.1 q.2} ν) →
  ∀ (n : ℕ) (a b : ℝ), 0 < a → a < b →
    ∀ μ : Measure Core, SFinite μ → NullMeasurableSet (P719.failure P n a b) μ

abbrev PresentationWitness := chartGood × HField × H

theorem codedPresentation_null (hgood : MeasurableSet chartGood)
    (himages : MeasurableSet {p : Loop × ChartCode |
      p.2 ∈ chartGood ∧ imageMatch p.1 p.2})
    {G : Set HField} (hG : MeasurableSet G)
    (ν : Measure (PField × Loop)) [SFinite ν] :
    NullMeasurableSet {q : PField × Loop | codedPresentation G q.1 q.2} ν := by
  let : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  let : StandardBorelSpace PField := LQGMetric.standardBorelSpace_distOn pWin
  let : PolishSpace Loop := loop_polish
  let : StandardBorelSpace ChartCode := chartCode_standard
  let : StandardBorelSpace chartGood := hgood.standardBorel
  have hH : MeasurableSet H :=
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  let : StandardBorelSpace H := hH.standardBorel
  let R : Set ((PField × Loop) × PresentationWitness) := {q |
    imageMatch q.1.2 q.2.1.val ∧ q.2.2.1 ∈ G ∧
      chg 2 pWin (chart q.2.1.val) q.1.1 =
        chg 2 pWin (rootH q.2.2.2.val) q.2.2.1}
  have mleft : Measurable fun q : (PField × Loop) × PresentationWitness =>
      chg 2 pWin (chart q.2.1.val) q.1.1 := by
    have hm := S05M6.measurable_chg_family 2
      (F := fun f : chartGood => chart f.val)
      (fun f => chart_conf f.property)
      (fun z _ => (chart_eval z).comp measurable_subtype_coe)
    exact hm.comp (show Measurable (fun q : (PField × Loop) × PresentationWitness =>
      (q.1.1, q.2.1)) by fun_prop)
  have mright : Measurable fun q : (PField × Loop) × PresentationWitness =>
      chg 2 pWin (rootH q.2.2.2.val) q.2.2.1 := by
    have hm := S05M6.measurable_chg_family 2
      (F := fun w : H => rootH w.val)
      (fun w => P603.conf_rootH w.property)
      (fun z _ => by unfold rootH; fun_prop)
    exact hm.comp (show Measurable (fun q : (PField × Loop) × PresentationWitness =>
      (q.2.2.1, q.2.2.2)) by fun_prop)
  have mi : MeasurableSet {q : (PField × Loop) × PresentationWitness |
      imageMatch q.1.2 q.2.1.val} := by
    have hm : Measurable (fun q : (PField × Loop) × PresentationWitness =>
        (q.1.2, q.2.1.val)) := by fun_prop
    convert himages.preimage hm using 1
    ext q
    exact (and_iff_right q.2.1.property).symm
  have mk : Measurable (fun q : (PField × Loop) × PresentationWitness => q.2.2.1) :=
    by fun_prop
  have mR : MeasurableSet R :=
    mi.inter ((hG.preimage mk).inter (measurableSet_eq_fun mleft mright))
  have hn := S26TR11.null_bad (Q := ν) (f := id) aemeasurable_id mR
  convert hn using 1
  ext q
  constructor
  · rintro ⟨f, k, w, hf, hi, hk, hw, he⟩
    exact ⟨(⟨f, hf⟩, k, ⟨w, hw⟩), hi, hk, he⟩
  · rintro ⟨⟨f, k, w⟩, hi, hk, he⟩
    exact ⟨f.val, k, w.val, f.property, hi, hk, w.property, he⟩

theorem failure_coded (G : Set HField) (n : ℕ) (a b : ℝ) :
    P719.failure (codedPresentation G) n a b =
      P719.failure (P719.Presentation G) n a b := by
  ext y
  apply and_congr_right
  intro _
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  exact and_congr_right fun _ => and_congr_right fun _ =>
    not_congr (codedPresentation_iff hi.1 hi.2.1)

theorem Gap4_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) : P719.Gap4 := by
  intro G hG
  constructor
  · intro n a b ha hab μ hμ
    rw [← failure_coded G n a b]
    apply g3 (codedPresentation G) _ n a b ha hab μ hμ
    intro ν hν
    letI := hν
    exact codedPresentation_null g1 (g2 chartGood g1 subset_rfl) hG.measurable ν
  · intro h L hs hsub _ c
    exact P719.Presentation.shift_iff hG hs hsub c

end CriticalFK.P891

#print axioms CriticalFK.P891.codedPresentation_null
#print axioms CriticalFK.P891.failure_coded
#print axioms CriticalFK.P891.Gap4_plan
