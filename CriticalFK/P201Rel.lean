import CriticalFK.P201Code
import CriticalFK.P201Dens
import CriticalFK.P201Conn
import CriticalFK.P201Splice
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! P201: the two-valued prescription in codes is a Borel relation between the parameters (window,
constant, offsets) and the law of the pair (field, layer). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
  IGBlueprint.Lib.N79_1Field IGBlueprint.Lib.N79_1Lwc
open scoped Classical

namespace CriticalFK.P201

/-- Parameters: code of the window, constant, offsets. -/
abbrev TP := (ℕ → Bool) × ℝ × ℝ × ℝ

abbrev ZP := Code × LCode

/-- The sure properties of the layer, in normal form. -/
def GoodL (U : Window) (c a b : ℝ) (A : Layer) : Prop :=
  (frontier (points U) ⊆ A.trace ∧ A.trace ⊆ closure (points U)) ∧
  volume (A.trace ∩ points U) = 0 ∧ Ring (off U A) ∧
  (∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b) ∧
  ∀ n, ¬ CellIndex U A n → A.label n = 0

/-- The character with the mean of the layer. -/
def rchr (U : Window) (e : Comb) (A : Layer) : ℂ :=
  charGaussian (∫ w, layerMean U A w * comb e (fit e U) w)
    (greenCov (points (off U A)) (comb e (fit e U)) (comb e (fit e U)))

/-- The character of the field with a constant mean. -/
def fchr (U : Window) (c : ℝ) (e : Comb) : ℂ :=
  charGaussian (∫ w, c * comb e (fit e U) w) (greenCov (points U) (comb e (fit e U)) (comb e (fit e U)))

def Rel1 : Set (TP × ProbabilityMeasure ZP) :=
  {q | ∀ e : Comb, ∫ z, chr e z.1 ∂(q.2 : Measure ZP) = fchr (dw q.1.1) q.1.2.1 e}

def Rel2 : Set (TP × ProbabilityMeasure ZP) := {q | ∀ᵐ z ∂(q.2 : Measure ZP),
    GoodL (dw q.1.1) q.1.2.1 q.1.2.2.1 q.1.2.2.2 (dl z.2) ∧ cl (dl z.2) = z.2}

def Rel3 : Set (TP × ProbabilityMeasure ZP) := {q | ∀ (s : Finset ℕ) (e : Comb),
    ∫ z in Prod.snd ⁻¹' gset LCode s, chr e z.1 ∂(q.2 : Measure ZP) =
    ∫ z in Prod.snd ⁻¹' gset LCode s, rchr (dw q.1.1) e (dl z.2) ∂(q.2 : Measure ZP)}

/-- **The relation.** -/
def Rel : Set (TP × ProbabilityMeasure ZP) := Rel1 ∩ (Rel2 ∩ Rel3)

theorem meas_chr2 {X : Type} [MeasurableSpace X] {U W : X → Window} (hU : Measurable U) (hW : Measurable W)
    {M : X × ℂ → ℝ} (hM : Measurable M) (e : Comb) :
    Measurable fun x => charGaussian (∫ z, M (x, z) * comb e (fit e (U x)) z)
      (greenCov (points (W x)) (comb e (fit e (U x))) (comb e (fit e (U x)))) := by
  have h1 : Measurable fun q : (e.1 → Bool) × X => ∫ z, M (q.2, z) * comb e q.1 z := by
    refine measurable_from_prod_countable_right fun A => ?_
    have h2 : Measurable fun q : X × ℂ => M q * comb e A q.2 :=
      hM.mul ((measurable_comb e A).comp measurable_snd)
    exact (h2.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have h3 : Measurable fun q : (e.1 → Bool) × X => greenCov (points (W q.2)) (comb e q.1) (comb e q.1) :=
    measurable_from_prod_countable_right fun A => measurable_green hW (comb e A) (comb e A)
  have h4 : Measurable fun x => (fit e (U x), x) := ((measurable_fit e).comp hU).prodMk measurable_id
  exact charG_cont.measurable.comp ((h1.comp h4).prodMk (h3.comp h4))

theorem meas_rchr (e : Comb) : Measurable fun q : Window × Layer => rchr q.1 e q.2 :=
  meas_chr2 (U := fun q : Window × Layer => q.1) (W := fun q => off q.1 q.2)
    measurable_fst meas_off (M := fun q => layerMean q.1.1 q.1.2 q.2) meas_layerMean e

theorem meas_fchr (e : Comb) : Measurable fun q : Window × ℝ => fchr q.1 q.2 e :=
  meas_chr2 (U := fun q : Window × ℝ => q.1) (W := fun q => q.1)
    measurable_fst measurable_fst (M := fun q => q.1.2) (measurable_snd.comp measurable_fst) e

theorem meas_all {X ι : Type} [MeasurableSpace X] [Countable ι] {p : ι → X → Prop}
    (h : ∀ i, MeasurableSet {x | p i x}) : MeasurableSet {x | ∀ i, p i x} := by
  have e : {x | ∀ i, p i x} = ⋂ i, {x | p i x} := by ext x; simp
  rw [e]; exact MeasurableSet.iInter h

theorem meas_goodL : MeasurableSet {q : (Window × ℝ × ℝ × ℝ) × Layer |
    GoodL q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2} := by
  have h0 : Measurable fun q : (Window × ℝ × ℝ × ℝ) × Layer => (q.1.1, q.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hi : ∀ n, MeasurableSet {q : (Window × ℝ × ℝ × ℝ) × Layer | CellIndex q.1.1 q.2 n} :=
    fun n => (meas_off.comp h0) (meas_idx n)
  have hl : ∀ n, Measurable fun q : (Window × ℝ × ℝ × ℝ) × Layer => q.2.label n :=
    fun n => (meas_lab n).comp measurable_snd
  have hc : Measurable fun q : (Window × ℝ × ℝ × ℝ) × Layer => q.1.2.1 := by fun_prop
  have ha : Measurable fun q : (Window × ℝ × ℝ × ℝ) × Layer => q.1.2.2.1 := by fun_prop
  have hb : Measurable fun q : (Window × ℝ × ℝ × ℝ) × Layer => q.1.2.2.2 := by fun_prop
  refine ((h0 meas_fr).inter (h0 meas_incl)).inter ((h0 meas_nul).inter
    (((meas_off.comp h0) meas_ring).inter (MeasurableSet.inter ?_ ?_)))
  · refine meas_all fun n => ?_
    exact (hi n).imp ((measurableSet_eq_fun (hl n) (hc.sub ha)).union
      (measurableSet_eq_fun (hl n) (hc.add hb)))
  · refine meas_all fun n => ?_
    exact (hi n).compl.imp (measurableSet_eq_fun (hl n) measurable_const)

/-- The kernel which carries the law along. -/
def lawK (T Z : Type) [MeasurableSpace T] [MeasurableSpace Z] : Kernel (T × ProbabilityMeasure Z) Z :=
  ⟨fun q => (q.2 : Measure Z), measurable_subtype_coe.comp measurable_snd⟩

instance {T Z : Type} [MeasurableSpace T] [MeasurableSpace Z] : IsMarkovKernel (lawK T Z) :=
  ⟨fun q => q.2.2⟩

theorem meas_lawint {T Z : Type} [MeasurableSpace T] [MeasurableSpace Z] {f : T × Z → ℂ} (hf : Measurable f)
    {B : Set Z} (hB : MeasurableSet B) :
    Measurable fun q : T × ProbabilityMeasure Z => ∫ z in B, f (q.1, z) ∂(q.2 : Measure Z) := by
  have h1 : Measurable fun p : (T × ProbabilityMeasure Z) × Z => ((univ : Set (T × ProbabilityMeasure Z)) ×ˢ B).indicator
      (fun p : (T × ProbabilityMeasure Z) × Z => f (p.1.1, p.2)) p :=
    (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator (MeasurableSet.univ.prod hB)
  have h2 := (h1.stronglyMeasurable.integral_kernel_prod_right' (κ := lawK T Z)).measurable
  refine meas_eq h2 fun q => ?_
  rw [← integral_indicator (f := fun z => f (q.1, z)) hB]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show B.indicator (fun z => f (q.1, z)) z = ((univ : Set (T × ProbabilityMeasure Z)) ×ˢ B).indicator
    (fun p : (T × ProbabilityMeasure Z) × Z => f (p.1.1, p.2)) (q, z)
  by_cases hz : z ∈ B <;> simp [indicator, hz]

theorem meas_ae {T Z : Type} [MeasurableSpace T] [MeasurableSpace Z] {p : T × Z → Prop}
    (hp : MeasurableSet {q | p q}) :
    MeasurableSet {q : T × ProbabilityMeasure Z | ∀ᵐ z ∂(q.2 : Measure Z), p (q.1, z)} := by
  have h1 : MeasurableSet {r : (T × ProbabilityMeasure Z) × Z | ¬ p (r.1.1, r.2)} :=
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd) hp).compl
  exact Kernel.measurable_kernel_prodMk_left (κ := lawK T Z) h1 (measurableSet_singleton (0 : ENNReal))

theorem meas_dw1 : Measurable fun q : TP × ZP => dw q.1.1 :=
  meas_dw.comp (measurable_fst.comp measurable_fst)

theorem meas_dl2 : Measurable fun q : TP × ZP => dl q.2.2 :=
  meas_dl.comp (measurable_snd.comp measurable_snd)

theorem meas_chrZ (e : Comb) : Measurable fun q : TP × ZP => chr e q.2.1 :=
  (continuous_chr e).measurable.comp (measurable_fst.comp measurable_snd)

theorem meas_Rel1 : MeasurableSet Rel1 := by
  refine meas_all fun e => measurableSet_eq_fun ?_ ?_
  · have h := meas_lawint (meas_chrZ e) MeasurableSet.univ
    simpa only [Measure.restrict_univ] using h
  · have h1 : Measurable fun q : TP × ProbabilityMeasure ZP => (dw q.1.1, q.1.2.1) :=
      (meas_dw.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_fst))
    exact (meas_fchr e).comp h1

theorem meas_Rel2 : MeasurableSet Rel2 := by
  have h1 : Measurable fun q : TP × ZP => ((dw q.1.1, q.1.2), dl q.2.2) :=
    (meas_dw1.prodMk (measurable_snd.comp measurable_fst)).prodMk meas_dl2
  have h2 := h1 meas_goodL
  have h3 : MeasurableSet {q : TP × ZP | cl (dl q.2.2) = q.2.2} :=
    measurableSet_eq_fun (meas_cl.comp meas_dl2) (measurable_snd.comp measurable_snd)
  exact meas_ae (h2.inter h3)

theorem meas_Rel3 : MeasurableSet Rel3 := by
  refine meas_all fun s => meas_all fun e => measurableSet_eq_fun ?_ ?_
  · exact meas_lawint (meas_chrZ e) (measurable_snd (meas_gset LCode s))
  · have h := (meas_rchr e).comp (meas_dw1.prodMk meas_dl2)
    exact meas_lawint h (measurable_snd (meas_gset LCode s))

/-- **The relation is Borel.** -/
theorem meas_Rel : MeasurableSet Rel := meas_Rel1.inter (meas_Rel2.inter meas_Rel3)

theorem goodL_iff {U : Window} {c a b : ℝ} {A : Layer} : GoodL U c a b A ↔
    (frontier (points U) ⊆ A.trace ∧ A.trace ⊆ closure (points U)) ∧
    volume (A.trace ∩ points U) = 0 ∧ Ring (off U A) ∧
    (∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b) ∧
    ∀ n, ¬ CellIndex U A n → A.label n = 0 := Iff.rfl

theorem rchr_def (U : Window) (e : Comb) (A : Layer) : rchr U e A =
    charGaussian (∫ w, layerMean U A w * comb e (fit e U) w)
      (greenCov (points (off U A)) (comb e (fit e U)) (comb e (fit e U))) := rfl

attribute [irreducible] GoodL rchr

end CriticalFK.P201
