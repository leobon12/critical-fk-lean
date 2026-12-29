import CriticalFK.I01StatementsSpine
import CriticalFK.P397Laws

/-! The fixed tape has fair finite cylinders. The disk reader uses only the
finite prefix indexed by the number of physical loops in its input. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P504
open I01 F14 S19

def coinLaw : Measure Bool :=
  (1/2 : ℝ≥0∞) • Measure.dirac false + (1/2 : ℝ≥0∞) • Measure.dirac true

instance coin_probability : IsProbabilityMeasure coinLaw := by
  constructor
  simpa only [coinLaw, Measure.add_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one] using ENNReal.add_halves (1 : ℝ≥0∞)

theorem coin_singleton (b : Bool) : coinLaw {b} = 1/2 := by
  cases b <;> norm_num [coinLaw, Measure.add_apply, Measure.smul_apply]

instance direction_probability : IsProbabilityMeasure directionLaw := by
  change IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => coinLaw)
  infer_instance

instance disk_probability (p : ℕ) : IsProbabilityMeasure (diskLaw p) := by
  unfold diskLaw
  infer_instance

def prefixEvent (n : ℕ) (b : Fin n → Bool) : Set (ℕ → Bool) :=
  {u | ∀ i : Fin n, u i = b i}

theorem prefix_measurable (n : ℕ) (b : Fin n → Bool) :
    MeasurableSet (prefixEvent n b) := by
  have he : prefixEvent n b = ⋂ i : Fin n, (fun u : ℕ → Bool => u i.val) ⁻¹' {b i} := by
    ext u
    simp [prefixEvent]
  rw [he]
  exact MeasurableSet.iInter fun i : Fin n =>
    (measurable_pi_apply i.val) (measurableSet_singleton (b i))

theorem prefix_mass (n : ℕ) (b : Fin n → Bool) :
    directionLaw (prefixEvent n b) = (1/2 : ℝ≥0∞)^n := by
  let v : ℕ → Set Bool := fun i => if h : i < n then {b ⟨i,h⟩} else univ
  have he : prefixEvent n b = Set.pi (Finset.range n) v := by
    ext u
    simp only [prefixEvent, mem_setOf_eq, mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · intro h i hi
      simpa [v,hi] using h ⟨i,hi⟩
    · intro h i
      simpa [v,i.isLt] using h i i.isLt
  rw [he]
  change (Measure.infinitePi fun _ : ℕ => coinLaw) _ = _
  rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  have hv : ∀ i ∈ Finset.range n, coinLaw (v i) = 1/2 := by
    intro i hi
    simp only [v, Finset.mem_range.mp hi, dite_true, coin_singleton]
  simp only [Finset.prod_congr rfl hv, Finset.prod_const, Finset.card_range]

theorem fair_directions (p : ℕ) : FairDirections p (diskRealization p) := by
  intro A n b
  change (diskLaw p) (A ×ˢ prefixEvent n b) = _
  rw [diskLaw, Measure.prod_prod, prefix_mass]

theorem encodes_prefix (h : DiskEncoding) {p : ℕ} (D : S03.Disk p)
    (u v : ℕ → Bool) (huv : ∀ i < S03.diskLoops D, u i = v i)
    (c : DiskCode) : Encodes D u c ↔ Encodes D v c := by
  have hs (hc : Represents c ⟨p,D⟩) : (ringSides c).length = S03.diskLoops D :=
    (h.2.2 c ⟨p,D⟩ hc).2.2
  constructor <;> rintro ⟨hw,hr,hc⟩ <;> refine ⟨hw,hr,fun i => ?_⟩
  · rw [hc i,huv i (hs hr ▸ i.isLt)]
  · rw [hc i,huv i (hs hr ▸ i.isLt)]

theorem code_prefix (h : DiskEncoding) {p : ℕ} (D : S03.Disk p)
    (u v : ℕ → Bool) (huv : ∀ i < S03.diskLoops D, u i = v i) :
    diskCode D u = diskCode D v := by
  have he : Encodes D u = Encodes D v :=
    funext fun c => propext (encodes_prefix h D u v huv c)
  unfold diskCode
  rw [he]

def extendPrefix {n : ℕ} (b : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n then b ⟨i,h⟩ else false

theorem code_measurable (h : DiskEncoding) (p : ℕ) :
    Measurable (fun x : S03.Disk p × (ℕ → Bool) => diskCode x.1 x.2) := by
  apply measurable_from_prod_countable_right
  intro D
  let r : (ℕ → Bool) → (Fin (S03.diskLoops D) → Bool) := fun u i => u i
  have hm : Measurable r := Measurable.of_eval fun i => measurable_pi_apply i.val
  have he : (fun u => diskCode D u) =
      (fun b => diskCode D (extendPrefix b)) ∘ r := by
    funext u
    exact code_prefix h D u _ (fun i hi => by simp [extendPrefix,r,hi])
  rw [he]
  exact (measurable_of_countable _).comp hm

theorem realization_measurable (h : DiskEncoding) (p : ℕ) :
    Measurable (diskRealization p).code ∧
    Measurable (diskRealization p).recursion ∧
    Measurable (diskRealization p).fillings :=
  ⟨code_measurable h p, (measurable_of_countable diskRecursion).comp (code_measurable h p),
    (measurable_of_countable (fun d : DiskCode =>
      decodedFillings (balancedSegment d).fillings)).comp (code_measurable h p)⟩

end CriticalFK.P504
