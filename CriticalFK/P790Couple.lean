import CriticalFK.P605Modes
import MoT.S06P6A

/-! Total variation of countable products through maximal couplings, and the
rearrangement of a product of pairs into a pair of products. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P790
open CriticalFK.P605

/-- A coupling which fails with probability at most `t`. -/
def Coupled {X : Type} [MeasurableSpace X] (μ ν : Measure X) (t : ℝ≥0∞) : Prop :=
  ∃ q : Measure (X × X), IsProbabilityMeasure q ∧ q.map Prod.fst = μ ∧ q.map Prod.snd = ν ∧
    q {p | p.1 ≠ p.2} ≤ t

theorem coupled_of {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ≥0∞}
    (h : ∀ B, MeasurableSet B → μ B ≤ ν B + t) : Coupled μ ν t := by
  obtain ⟨θ, h1, h2, h3, h4⟩ :=
    MoT.S06P6.exists_max_coupling (Kernel.const Unit μ) (Kernel.const Unit ν)
  exact ⟨θ (), inferInstance, h2 (), h3 (), h4 () _ h⟩

theorem Coupled.pi {ι X : Type} [Countable ι] [MeasurableSpace X] [StandardBorelSpace X]
    {m₁ m₂ : ι → Measure X} [∀ n, IsProbabilityMeasure (m₁ n)] [∀ n, IsProbabilityMeasure (m₂ n)]
    {t : ι → ℝ≥0∞} (h : ∀ n, Coupled (m₁ n) (m₂ n) (t n)) :
    Coupled (Measure.infinitePi m₁) (Measure.infinitePi m₂) (∑' n, t n) := by
  choose q hq h1 h2 h3 using h
  have ma : Measurable fun (x : ι → X × X) n => (x n).1 :=
    measurable_pi_iff.2 fun n => (measurable_pi_apply n).fst
  have mb : Measurable fun (x : ι → X × X) n => (x n).2 :=
    measurable_pi_iff.2 fun n => (measurable_pi_apply n).snd
  have mne : MeasurableSet {p : X × X | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have mne' : MeasurableSet {p : (ι → X) × (ι → X) | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  refine ⟨(Measure.infinitePi q).map fun x => (fun n => (x n).1, fun n => (x n).2),
    inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst (ma.prodMk mb)]
    show (Measure.infinitePi q).map (fun x n => (x n).1) = _
    rw [Measure.infinitePi_map_pi _ fun n => measurable_fst]; simp only [h1]
  · rw [Measure.map_map measurable_snd (ma.prodMk mb)]
    show (Measure.infinitePi q).map (fun x n => (x n).2) = _
    rw [Measure.infinitePi_map_pi _ fun n => measurable_snd]; simp only [h2]
  · rw [Measure.map_apply (ma.prodMk mb) mne']
    calc _ ≤ Measure.infinitePi q (⋃ n, (fun x : ι → X × X => x n) ⁻¹' {p | p.1 ≠ p.2}) := by
          refine measure_mono fun x hx => ?_
          by_contra hc
          refine hx (funext fun n => ?_)
          by_contra hn
          exact hc (mem_iUnion.2 ⟨n, hn⟩)
      _ ≤ _ := by
          refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => ?_)
          rw [← Measure.map_apply (measurable_pi_apply n) mne, Measure.infinitePi_map_eval]
          exact h3 n

theorem Coupled.symm {X : Type} [MeasurableSpace X] {μ ν : Measure X} {t : ℝ≥0∞}
    (h : Coupled μ ν t) (hd : MeasurableSet {p : X × X | p.1 ≠ p.2}) : Coupled ν μ t := by
  obtain ⟨q, hq, h1, h2, h3⟩ := h
  refine ⟨q.map Prod.swap, inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst measurable_swap]; exact h2
  · rw [Measure.map_map measurable_snd measurable_swap]; exact h1
  · rw [Measure.map_apply measurable_swap hd]
    refine (measure_mono fun p hp => ?_).trans h3
    exact fun h => hp h.symm

theorem Coupled.le {X : Type} [MeasurableSpace X] {μ ν : Measure X} {t : ℝ≥0∞}
    (h : Coupled μ ν t) (hd : MeasurableSet {p : X × X | p.1 ≠ p.2}) {F : X → ℝ≥0∞}
    (hF : Measurable F) (hF1 : ∀ x, F x ≤ 1) : ∫⁻ x, F x ∂μ ≤ ∫⁻ x, F x ∂ν + t := by
  obtain ⟨q, hq, rfl, rfl, h3⟩ := h
  rw [lintegral_map hF measurable_fst, lintegral_map hF measurable_snd]
  calc ∫⁻ p, F p.1 ∂q ≤ ∫⁻ p, (F p.2 + ({p : X × X | p.1 ≠ p.2}).indicator 1 p) ∂q := by
        refine lintegral_mono fun p => ?_
        by_cases hp : p.1 = p.2
        · rw [hp]; exact le_self_add
        · rw [indicator_of_mem (show p ∈ {p : X × X | p.1 ≠ p.2} from hp)]
          exact (hF1 _).trans le_add_self
    _ = ∫⁻ p, F p.2 ∂q + q {p | p.1 ≠ p.2} := by
        rw [lintegral_add_right _ (measurable_one.indicator hd), lintegral_indicator_one hd]
    _ ≤ _ := by gcongr

theorem Coupled.close {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {μ ν : Measure X}
    {t : ℝ≥0∞} (h : Coupled μ ν t) : TestClose μ ν t := by
  have hd : MeasurableSet {p : X × X | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  exact fun F hF hF1 => ⟨h.le hd hF hF1, (h.symm hd).le hd hF hF1⟩

/-- A family of pairs as a pair of families. -/
def unzip {ι A B : Type} (x : ι → A × B) : (ι → A) × (ι → B) := (fun i => (x i).1, fun i => (x i).2)

theorem measurable_unzip {ι A B : Type} [MeasurableSpace A] [MeasurableSpace B] :
    Measurable (unzip : (ι → A × B) → _) :=
  (measurable_pi_iff.2 fun n => (measurable_pi_apply n).fst).prodMk
    (measurable_pi_iff.2 fun n => (measurable_pi_apply n).snd)

theorem unzip_pi {ι A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (m : ι → Measure A) (n : ι → Measure B) [∀ i, IsProbabilityMeasure (m i)]
    [∀ i, IsProbabilityMeasure (n i)] :
    (Measure.infinitePi fun i => (m i).prod (n i)).map unzip =
      (Measure.infinitePi m).prod (Measure.infinitePi n) := by
  classical
  let CA : Set (Set (ι → A)) := squareCylinders fun _ : ι => {s : Set A | MeasurableSet s}
  let CB : Set (Set (ι → B)) := squareCylinders fun _ : ι => {s : Set B | MeasurableSet s}
  have uA : (univ : Set (ι → A)) ∈ CA := ⟨∅, fun _ => univ, by simp, by simp⟩
  have uB : (univ : Set (ι → B)) ∈ CB := ⟨∅, fun _ => univ, by simp, by simp⟩
  have fA : (Measure.infinitePi m).FiniteSpanningSetsIn CA :=
    ⟨fun _ => univ, fun _ => uA, fun _ => measure_lt_top _ _, iUnion_const _⟩
  have fB : (Measure.infinitePi n).FiniteSpanningSetsIn CB :=
    ⟨fun _ => univ, fun _ => uB, fun _ => measure_lt_top _ _, iUnion_const _⟩
  refine (Measure.prod_eq_generateFrom generateFrom_squareCylinders generateFrom_squareCylinders
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) fun _ => MeasurableSet.univ)
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) fun _ => MeasurableSet.univ)
    fA fB ?_).symm
  rintro _ ⟨s, a, ha, rfl⟩ _ ⟨r, b, hb, rfl⟩
  have ha' : ∀ i, MeasurableSet (a i) := fun i => ha i (mem_univ i)
  have hb' : ∀ i, MeasurableSet (b i) := fun i => hb i (mem_univ i)
  let a' : ι → Set A := fun i => if i ∈ s then a i else univ
  let b' : ι → Set B := fun i => if i ∈ r then b i else univ
  have ma : ∀ i, MeasurableSet (a' i) := fun i => by
    by_cases h : i ∈ s <;> simp [a', h, ha' i]
  have mb : ∀ i, MeasurableSet (b' i) := fun i => by
    by_cases h : i ∈ r <;> simp [b', h, hb' i]
  have ea : (s : Set ι).pi a = ((s ∪ r : Finset ι) : Set ι).pi a' := by
    ext x
    constructor
    · intro h i _
      by_cases hi : i ∈ s
      · simpa [a', hi] using h i hi
      · simp [a', hi]
    · intro h i hi
      have := h i (by simp [Finset.mem_coe.1 hi])
      simpa [a', Finset.mem_coe.1 hi] using this
  have eb : (r : Set ι).pi b = ((s ∪ r : Finset ι) : Set ι).pi b' := by
    ext x
    constructor
    · intro h i _
      by_cases hi : i ∈ r
      · simpa [b', hi] using h i hi
      · simp [b', hi]
    · intro h i hi
      have := h i (by simp [Finset.mem_coe.1 hi])
      simpa [b', Finset.mem_coe.1 hi] using this
  rw [ea, eb, Measure.map_apply measurable_unzip
    ((MeasurableSet.pi (Finset.countable_toSet _) fun i _ => ma i).prod
      (MeasurableSet.pi (Finset.countable_toSet _) fun i _ => mb i))]
  have e : unzip ⁻¹' ((((s ∪ r : Finset ι) : Set ι).pi a') ×ˢ (((s ∪ r : Finset ι) : Set ι).pi b')) =
      ((s ∪ r : Finset ι) : Set ι).pi fun i => a' i ×ˢ b' i := by
    ext x
    exact ⟨fun h i hi => ⟨h.1 i hi, h.2 i hi⟩, fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩⟩
  rw [e, Measure.infinitePi_pi _ fun i _ => (ma i).prod (mb i), Measure.infinitePi_pi _ fun i _ => ma i,
    Measure.infinitePi_pi _ fun i _ => mb i, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Measure.prod_prod _ _

end CriticalFK.P790
