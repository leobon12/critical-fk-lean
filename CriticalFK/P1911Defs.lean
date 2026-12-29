import CriticalFK.H23Plan
import CriticalFK.P1828Main

/-! P1911: **the weight which takes the central loop away**, definitions. Two loops i, j of a collection have bounded sides of the same colour
(`Same`) when the number of loops which separate them is even, up to one if one of them surrounds the other. The colour of a loop compares it with a
reference loop: the only loop in the first set of a countable basis which holds exactly one loop. The weight of a loop is
s^5 exp(-s-1/s) / (area of the side of ∞), and `g` is the total mass divided by the sum over the loops with the colour of the marked one. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1911
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)
open S08 S09 I01

local instance : PolishSpace LoopCollection := ST3.collection_polish
local instance : PolishSpace Loop := ST3.loop_polish

/-- The loop i does not lie inside the loop l (so it lies on the side of ∞ of l, if the two are disjoint). -/
def Out (l i : Loop) : Prop := (l, i) ∉ P170.insidePairs

/-- The loop l is another loop and separates i from j. -/
def Between (i j l : Loop) : Prop := l ≠ i ∧ l ≠ j ∧ ¬ (Out l i ↔ Out l j)

def between (Γ : LoopCollection) (i j : Loop) : ℝ≥0∞ := loopCounting Γ {l | Between i j l}

/-- The bounded sides of i and j have the same colour. -/
def Same (Γ : LoopCollection) (i j : Loop) : Prop := (∃ m : ℕ, between Γ i j = 2 * m) ↔ (Out i j ↔ Out j i)

/-- A countable basis of the space of loops. -/
def basis (n : ℕ) : Set Loop := (TopologicalSpace.exists_seq_basis Loop).choose n

theorem basis_spec : TopologicalSpace.IsTopologicalBasis (range basis) := (TopologicalSpace.exists_seq_basis Loop).choose_spec

/-- Exactly one loop lies in the set number n. -/
def Alone (Γ : LoopCollection) (n : ℕ) : Prop := loopCounting Γ (basis n) = 1

/-- The loop i has the colour of the reference loop. -/
def LikeFirst (Γ : LoopCollection) (i : Loop) : Prop :=
  ∃ n, (Alone Γ n ∧ ∀ m < n, ¬ Alone Γ m) ∧ loopCounting Γ {r | r ∈ basis n ∧ Same Γ i r} ≠ 0

def colour (Γ : LoopCollection) (i : Loop) : Bool := decide (LikeFirst Γ i)

/-- s^5 exp(-s-1/s) / (area of the side of ∞) for the loop l of the state s. -/
def weight (ℓ : ST2.State × Loop → ℝ) (s : ST2.State) (l : Loop) : ℝ≥0∞ :=
  ENNReal.ofReal (P1816.shape.weight (ℓ (s, l))) / (s.2 : Measure ST3.Sphere) (sideDomain l true)

/-- The sum of the weights over the loops of one colour. -/
def mass (ℓ : ST2.State × Loop → ℝ) (T : ST2.State × LoopCollection) (b : Bool) : ℝ≥0∞ :=
  ∫⁻ l, (if colour T.2 l = b then weight ℓ T.1 l else 0) ∂loopCounting T.2

/-- The mass of the weighted law of the marked sphere. -/
def total (ℓ : ST2.State × Loop → ℝ) : ℝ≥0∞ :=
  ((sphereMarkedLaw.restrict {z | z.2.2 = false}).withDensity (H23.exactWeight ℓ)) univ

/-- The part of the weight which reads the sphere and one colour. -/
def part (ℓ : ST2.State × Loop → ℝ) (v : SphereSample × Bool) : ℝ≥0∞ := total ℓ / mass ℓ v.1.1 v.2

/-- The colour of the marked loop. -/
def markColour (z : SphereMarked) : Bool := colour z.1.1.2 z.2.1

/-- **The weight.** -/
def g (ℓ : ST2.State × Loop → ℝ) (z : SphereMarked) : ℝ≥0∞ := part ℓ (z.1, markColour z)

theorem exactWeight_eq (ℓ : ST2.State × Loop → ℝ) (z : SphereMarked) : H23.exactWeight ℓ z = weight ℓ z.1.1.1 z.2.1 := rfl

/-! Measurability. -/

theorem out_measurable : MeasurableSet {p : Loop × Loop | Out p.1 p.2} := P170.measurableSet_insidePairs.compl

/-- Counts and sums over the loops of a collection are measurable. -/
theorem sum_measurable {E : Type*} [MeasurableSpace E] {f : E → LoopCollection} (hf : Measurable f) {h : E × Loop → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun q => ∫⁻ l, h (q, l) ∂loopCounting (f q) := by
  have m : Measurable fun q => ∫⁻ l, h (q, l) ∂(P170.countingKernel.comap f hf) q := hh.lintegral_kernel_prod_right'
  exact m

theorem count_measurable {E : Type*} [MeasurableSpace E] {f : E → LoopCollection} (hf : Measurable f) {s : Set (E × Loop)} (hs : MeasurableSet s) :
    Measurable fun q => loopCounting (f q) {l | (q, l) ∈ s} := by
  have m : Measurable fun q => (P170.countingKernel.comap f hf) q (Prod.mk q ⁻¹' s) := Kernel.measurable_kernel_prodMk_left hs
  exact m

theorem between_set : MeasurableSet {q : (LoopCollection × Loop × Loop) × Loop | Between q.1.2.1 q.1.2.2 q.2} := by
  have m1 : MeasurableSet {q : (LoopCollection × Loop × Loop) × Loop | q.2 = q.1.2.1} := measurableSet_eq_fun measurable_snd (by fun_prop)
  have m2 : MeasurableSet {q : (LoopCollection × Loop × Loop) × Loop | q.2 = q.1.2.2} := measurableSet_eq_fun measurable_snd (by fun_prop)
  have m3 : MeasurableSet {q : (LoopCollection × Loop × Loop) × Loop | Out q.2 q.1.2.1} :=
    (by fun_prop : Measurable fun q : (LoopCollection × Loop × Loop) × Loop => (q.2, q.1.2.1)) out_measurable
  have m4 : MeasurableSet {q : (LoopCollection × Loop × Loop) × Loop | Out q.2 q.1.2.2} :=
    (by fun_prop : Measurable fun q : (LoopCollection × Loop × Loop) × Loop => (q.2, q.1.2.2)) out_measurable
  exact m1.compl.inter (m2.compl.inter (m3.iff m4).compl)

theorem between_measurable : Measurable fun q : LoopCollection × Loop × Loop => between q.1 q.2.1 q.2.2 := by
  have m := count_measurable (E := LoopCollection × Loop × Loop) (f := Prod.fst) measurable_fst between_set
  exact m

theorem same_measurable : MeasurableSet {q : LoopCollection × Loop × Loop | Same q.1 q.2.1 q.2.2} := by
  have m1 : MeasurableSet {q : LoopCollection × Loop × Loop | ∃ m : ℕ, between q.1 q.2.1 q.2.2 = 2 * m} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun m => between_measurable (measurableSet_singleton _)
  have m2 : MeasurableSet {q : LoopCollection × Loop × Loop | Out q.2.1 q.2.2} := measurable_snd out_measurable
  have m3 : MeasurableSet {q : LoopCollection × Loop × Loop | Out q.2.2 q.2.1} :=
    (by fun_prop : Measurable fun q : LoopCollection × Loop × Loop => (q.2.2, q.2.1)) out_measurable
  exact m1.iff (m2.iff m3)

theorem basis_open (n : ℕ) : IsOpen (basis n) := basis_spec.isOpen (mem_range_self n)

theorem alone_measurable (n : ℕ) : MeasurableSet {Γ : LoopCollection | Alone Γ n} :=
  ((Measure.measurable_coe (basis_open n).measurableSet).comp P13.counting_measurable) (measurableSet_singleton 1)

theorem likeFirst_measurable : MeasurableSet {q : LoopCollection × Loop | LikeFirst q.1 q.2} := by
  have h1 : ∀ n, MeasurableSet {q : LoopCollection × Loop | Alone q.1 n} := fun n => measurable_fst (alone_measurable n)
  have h2 : ∀ n, MeasurableSet {q : LoopCollection × Loop | loopCounting q.1 {r | r ∈ basis n ∧ Same q.1 q.2 r} ≠ 0} := fun n => by
    have hs : MeasurableSet {q : (LoopCollection × Loop) × Loop | q.2 ∈ basis n ∧ Same q.1.1 q.1.2 q.2} :=
      (measurable_snd (basis_open n).measurableSet).inter
        ((by fun_prop : Measurable fun q : (LoopCollection × Loop) × Loop => (q.1.1, q.1.2, q.2)) same_measurable)
    exact (count_measurable (f := fun q : LoopCollection × Loop => q.1) measurable_fst hs (measurableSet_singleton 0)).compl
  have e : {q : LoopCollection × Loop | LikeFirst q.1 q.2} = ⋃ n, ({q | Alone q.1 n} ∩ ⋂ m ∈ Iio n, {q : LoopCollection × Loop | Alone q.1 m}ᶜ) ∩
      {q | loopCounting q.1 {r | r ∈ basis n ∧ Same q.1 q.2 r} ≠ 0} := by
    ext q; simp [LikeFirst]
  rw [e]
  exact MeasurableSet.iUnion fun n => ((h1 n).inter (MeasurableSet.biInter (to_countable _) fun m _ => (h1 m).compl)).inter (h2 n)

theorem colour_measurable : Measurable fun q : LoopCollection × Loop => colour q.1 q.2 := by
  refine measurable_to_bool ?_
  convert likeFirst_measurable using 1
  ext q; simp [colour]

theorem outer_measurable : Measurable fun q : ST2.State × Loop => (q.1.2 : Measure ST3.Sphere) (sideDomain q.2 true) := by
  have h1 : Measurable fun s : ST2.State => (s.2 : Measure ST3.Sphere) :=
    P48.measurable_probability_coe.comp (show Measurable (fun s : ST2.State => s.2) from continuous_snd.measurable)
  let κ : Kernel (ST2.State × Loop) ST3.Sphere := ⟨fun q => (q.1.2 : Measure ST3.Sphere), h1.comp measurable_fst⟩
  have : IsMarkovKernel κ := ⟨fun q => inferInstanceAs (IsProbabilityMeasure (q.1.2 : Measure ST3.Sphere))⟩
  have m2 : MeasurableSet {q : (ST2.State × Loop) × ST3.Sphere | q.2 ∈ sideDomain q.1.2 true} :=
    (by fun_prop : Measurable fun q : (ST2.State × Loop) × ST3.Sphere => ((q.1.2, true), q.2)) P170.measurableSet_side
  have m : Measurable fun q => κ q (Prod.mk q ⁻¹' {q : (ST2.State × Loop) × ST3.Sphere | q.2 ∈ sideDomain q.1.2 true}) :=
    Kernel.measurable_kernel_prodMk_left m2
  exact m

variable {ℓ : ST2.State × Loop → ℝ}

theorem weight_measurable (hℓ : Measurable ℓ) : Measurable fun q : ST2.State × Loop => weight ℓ q.1 q.2 :=
  (((P1758.weight_measurable P1816.shape).comp hℓ).ennreal_ofReal).div outer_measurable

theorem colour_comp {E : Type*} [MeasurableSpace E] {f : E → LoopCollection} {h : E → Loop} (hf : Measurable f) (hh : Measurable h) :
    Measurable fun q => colour (f q) (h q) := by
  have m := colour_measurable.comp (hf.prodMk hh)
  exact m

theorem weight_comp (hℓ : Measurable ℓ) {E : Type*} [MeasurableSpace E] {f : E → ST2.State} {h : E → Loop} (hf : Measurable f)
    (hh : Measurable h) : Measurable fun q => weight ℓ (f q) (h q) := by
  have m := (weight_measurable hℓ).comp (hf.prodMk hh)
  exact m

theorem mass_measurable (hℓ : Measurable ℓ) (b : Bool) : Measurable fun T : ST2.State × LoopCollection => mass ℓ T b := by
  have c1 : Measurable fun q : (ST2.State × LoopCollection) × Loop => colour q.1.2 q.2 := colour_comp measurable_fst.snd measurable_snd
  have c2 : MeasurableSet {q : (ST2.State × LoopCollection) × Loop | colour q.1.2 q.2 = b} := c1 (measurableSet_singleton b)
  have w1 : Measurable fun q : (ST2.State × LoopCollection) × Loop => weight ℓ q.1.1 q.2 := weight_comp hℓ measurable_fst.fst measurable_snd
  have m1 : Measurable fun q : (ST2.State × LoopCollection) × Loop => (if colour q.1.2 q.2 = b then weight ℓ q.1.1 q.2 else 0 : ℝ≥0∞) :=
    Measurable.ite c2 w1 measurable_const
  have m := sum_measurable (E := ST2.State × LoopCollection) (f := Prod.snd) measurable_snd m1
  exact m

theorem part_measurable (hℓ : Measurable ℓ) : Measurable (part ℓ) := by
  refine measurable_from_prod_countable_left fun b => ?_
  have m : Measurable fun y : SphereSample => mass ℓ y.1 b := (mass_measurable hℓ b).comp measurable_fst
  exact measurable_const.div m

theorem markColour_measurable : Measurable markColour := colour_comp measurable_fst.fst.snd measurable_snd.fst

theorem g_measurable (hℓ : Measurable ℓ) : Measurable (g ℓ) := by
  have m := (part_measurable hℓ).comp (measurable_fst.prodMk markColour_measurable)
  exact m

theorem g_free (z : SphereMarked) (m : Fin 3 → ST3.Sphere) : g ℓ ((z.1.1, m), z.2) = g ℓ z := rfl

end CriticalFK.P1911
