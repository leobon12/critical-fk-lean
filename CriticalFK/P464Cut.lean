import CriticalFK.P464WeakMeas
import CriticalFK.P464Forest

/-! P464, `Q13_grid`, 8: **random splittings of the half-plane** (`Cut`) into cells with weak charts and given data; `Cut.glue`: a splitting of
each cell gives a finer splitting. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib CriticalFK.P25
open QuantumZipper (zeroGFFTestCov)
open scoped ENNReal
namespace CriticalFK.P464

variable {X ι : Type}

/-- The cell `i`, empty if it does not exist. -/
def cel (A : ι → Set X) (F : ι → X → ℂ → ℂ) (x : X) (i : ι) : Set ℂ := {z | x ∈ A i ∧ z ∈ Vw (F i x)}

/-- The union of the cells. -/
def rgn (A : ι → Set X) (F : ι → X → ℂ → ℂ) (x : X) : Set ℂ := ⋃ i, cel A F x i

/-- The data, seen in the half-plane. -/
def val (A : ι → Set X) (F : ι → X → ℂ → ℂ) (u : ι → ℂ → ℝ) (x : X) (z : ℂ) : ℝ :=
  ∑' i, (cel A F x i).indicator (fun z => u i (ivw (F i x) z)) z

/-- Cells with charts, disjoint, and bounded data. -/
structure Cls [MeasurableSpace X] (A : ι → Set X) (F : ι → X → ℂ → ℂ) (u : ι → ℂ → ℝ) (B : ℝ) : Prop where
  mA : ∀ i, MeasurableSet (A i)
  wk : ∀ i x, Wk (F i x)
  mF : ∀ i, ∀ z ∈ H, Measurable fun x => F i x z
  dj : ∀ x i j, i ≠ j → x ∈ A i → x ∈ A j → Disjoint (Vw (F i x)) (Vw (F j x))
  mu : ∀ i, Measurable (u i)
  bu : ∀ i, ∀ z ∈ H, |u i z| ≤ B
  B0 : 0 ≤ B

/-- **A random splitting** of the half-plane with the data `u0` into cells with the data `u i`. -/
structure Cut [MeasurableSpace X] (μ : Measure X) (A : ι → Set X) (F : ι → X → ℂ → ℂ) (u : ι → ℂ → ℝ) (u0 : ℂ → ℝ) (B : ℝ) : Prop
    extends Cls A F u B where
  prob : IsProbabilityMeasure μ
  mu0 : Measurable u0
  bu0 : ∀ z ∈ H, |u0 z| ≤ B
  hit : ∀ z ∈ H, ∀ᵐ x ∂μ, z ∈ rgn A F x
  id : ∀ Φ : HTest, ∫ x, gc (rgn A F x) (val A F u x) Φ ∂μ = gc H u0 Φ

section Basic
variable {A : ι → Set X} {F : ι → X → ℂ → ℂ} {u : ι → ℂ → ℝ} {B : ℝ}

theorem cel_of {x : X} {i : ι} (h : x ∈ A i) : cel A F x i = Vw (F i x) := by ext z; exact ⟨fun h => h.2, fun hz => ⟨h, hz⟩⟩

theorem cel_not {x : X} {i : ι} (h : x ∉ A i) : cel A F x i = ∅ := eq_empty_of_forall_notMem fun _ hz => h hz.1

variable [MeasurableSpace X]

theorem Cls.cel_open (h : Cls A F u B) (x : X) (i : ι) : IsOpen (cel A F x i) := by
  by_cases hx : x ∈ A i
  · rw [cel_of hx]; exact (h.wk i x).V_open
  · rw [cel_not hx]; exact isOpen_empty

theorem Cls.cel_sub (h : Cls A F u B) (x : X) (i : ι) : cel A F x i ⊆ H := fun _ hz => (h.wk i x).V_sub hz.2

theorem Cls.cel_disj (h : Cls A F u B) (x : X) : Pairwise fun i j => Disjoint (cel A F x i) (cel A F x j) := fun i j hij => by
  refine disjoint_left.2 fun z hz hz' => ?_
  exact disjoint_left.1 (h.dj x i j hij hz.1 hz'.1) hz.2 hz'.2

theorem Cls.op (h : Cls A F u B) (x : X) : IsOpen (rgn A F x) := isOpen_iUnion fun i => h.cel_open x i

theorem Cls.sub (h : Cls A F u B) (x : X) : rgn A F x ⊆ H := iUnion_subset fun i => h.cel_sub x i

/-- The value in a cell. -/
theorem Cls.val_eq (h : Cls A F u B) {x : X} {i : ι} {z : ℂ} (hz : z ∈ cel A F x i) : val A F u x z = u i (ivw (F i x) z) := by
  unfold val
  rw [tsum_eq_single i fun j hj => indicator_of_notMem (fun hz' => disjoint_left.1 (h.cel_disj x hj) hz' hz) _, indicator_of_mem hz]

theorem val_off {x : X} {z : ℂ} (hz : z ∉ rgn A F x) : val A F u x z = 0 :=
  (tsum_congr fun i => indicator_of_notMem (fun h => hz (mem_iUnion.2 ⟨i, h⟩)) _).trans tsum_zero

theorem Cls.val_le (h : Cls A F u B) (x : X) (z : ℂ) : |val A F u x z| ≤ B := by
  by_cases hz : z ∈ rgn A F x
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    rw [h.val_eq hi]; exact h.bu i _ (ivw_mem hi.2).1
  · rw [val_off hz, abs_zero]; exact h.B0

variable [StandardBorelSpace X] [Countable ι]

theorem Cls.mcel (h : Cls A F u B) (i : ι) : MeasurableSet {p : X × ℂ | p.2 ∈ cel A F p.1 i} := by
  have h1 := w_image (h.wk i) (h.mF i) QuantumZipper.isOpen_H.measurableSet subset_rfl
  exact (measurable_fst (h.mA i)).inter h1

theorem Cls.mval (h : Cls A F u B) : Measurable fun p : X × ℂ => val A F u p.1 p.2 := by
  have h1 : ∀ i, Measurable fun p : X × ℂ => (cel A F p.1 i).indicator (fun z => u i (ivw (F i p.1) z)) p.2 := fun i => by
    have h2 := (w_mean (h.wk i) (h.mF i) (h.mu i)).indicator (measurable_fst (h.mA i) : MeasurableSet (Prod.fst ⁻¹' A i : Set (X × ℂ)))
    convert h2 using 1
    funext p
    by_cases hp : p.1 ∈ A i
    · rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' A i from hp), cel_of hp]
    · rw [indicator_of_notMem (show p ∉ Prod.fst ⁻¹' A i from hp), cel_not hp, indicator_empty]
  exact Measurable.tsum h1

theorem Cls.comp (h : Cls A F u B) {K : Set ℂ} (hK : IsCompact K) : MeasurableSet {x | K ⊆ rgn A F x} := by
  have h1 := w_compact h.wk h.mF h.mA hK
  have e : ∀ x, rgn A F x = ⋃ i, ⋃ _ : x ∈ A i, Vw (F i x) := fun x => by
    ext z; simp only [rgn, cel, mem_iUnion, mem_ofPred_eq, exists_prop]
  simpa only [e] using h1

theorem Cls.mgc (h : Cls A F u B) (Φ : HTest) : Measurable fun x => gc (rgn A F x) (val A F u x) Φ := by
  have h1 : Measurable fun x => ∫ z, val A F u x z * Φ z :=
    (h.mval.mul (Φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have e : ∀ x, ∫ z in rgn A F x, val A F u x z * Φ z = ∫ z, val A F u x z * Φ z := fun x => by
    rw [← integral_indicator (h.op x).measurableSet]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ rgn A F x
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz, val_off hz, zero_mul]
  have h2 : Measurable fun x => zeroGFFTestCov (rgn A F x) Φ Φ :=
    InteractingSLE.LocalExt.measurable_zeroGFFTestCov_random (ψ₁ := fun _ => Φ) (ψ₂ := fun _ => Φ)
      (fun x => ⟨h.op x, h.sub x⟩) (fun j => h.comp (QuantumZipper.K3.testFamily_mem j).2.1) (fun _ => measurable_const)
      fun _ => measurable_const
  unfold gc
  simp only [e]
  exact Complex.measurable_exp.comp (((Complex.measurable_ofReal.comp h1).const_mul _).sub
    (Complex.measurable_ofReal.comp (h2.const_mul _)))

omit [StandardBorelSpace X] [Countable ι] in
theorem Cls.intg (h : Cls A F u B) (hm : ∀ x, Measurable (val A F u x)) (x : X) (Φ : HTest) (E : Set ℂ) : IntegrableOn (fun z => val A F u x z * Φ z) E := by
  have h1 : Integrable (fun z => val A F u x z * Φ z) :=
    (Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport).bdd_mul (c := B) (hm x).aestronglyMeasurable
      (ae_of_all _ fun z => h.val_le x z)
  exact h1.integrableOn

end Basic

end CriticalFK.P464
