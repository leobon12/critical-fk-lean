import CriticalFK.P659Law
import CriticalFK.P659Seeds

/-! The independent fair sign in the freely mixed cut law. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P659
open I01 ST1

def readBit (x : PalmSample) : Bool := physicalDirection x.2.1 x.2.2

theorem finiteBit_measurable (k : ℕ) (t : Flag (ST4.size k)) :
    Measurable (fun x : FiniteSample k => physicalDirection x t) := by
  have h : Measurable (fun x : ST1.F (ST4.size k) × Seeds =>
      loopSign x.2 (physicalLoopKey (representative x.1) t)) :=
    measurable_from_prod_countable_right fun M => loopSign_measurable
      (physicalLoopKey (representative M) t)
  exact h.comp (((sample_class_measurable _).comp measurable_fst).prodMk measurable_snd)

theorem readBit_measurable : Measurable readBit := by
  apply P191.measurable_sigma_out
  intro k
  exact measurable_from_prod_countable_left (finiteBit_measurable k)

theorem dirac_pair_atom {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] (a a' : A) (b b' : B) :
    Measure.dirac (a,b) {(a',b')} = Measure.dirac a {a'} * Measure.dirac b {b'} := by
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha,hb]

theorem loopSign_integral (i : ℕ) (b : Bool) :
    (∫⁻ u, Measure.dirac (loopSign u i) {b} ∂seedsLaw) = S48.fairBit {b} := by
  have h := lintegral_map (μ := seedsLaw) (measurable_of_countable
    (fun c : Bool => Measure.dirac c {b})) (loopSign_measurable i)
  rw [loopSign_law] at h
  rw [← h]
  have he : (fun c : Bool => Measure.dirac c {b}) = ({b} : Set Bool).indicator (fun _ => 1) := by
    funext c
    by_cases hc : c = b <;> simp [hc]
  rw [he]
  simpa using lintegral_indicator_one (μ := S48.fairBit) (measurableSet_singleton b)

theorem finite_bit_atom (hr : S03.U3_ring) (P : ℝ) (k : ℕ) (b : Bool) (c : P191.CutCode) :
    (∫⁻ z : FiniteSample k × Flag (ST4.size k),
      palmWeight P ⟨k,z⟩ * Measure.dirac (readBit ⟨k,z⟩,readCode ⟨k,z⟩) {(b,c)}
      ∂(finiteLaw k).prod Measure.count) =
        S48.fairBit {b} * (cutBias P (k+1) c * P191.fillingIntensity (k+1) {c}) := by
  have : IsProbabilityMeasure seedsLaw := seeds_probability
  have : IsProbabilityMeasure (finiteLaw k) := by unfold finiteLaw; infer_instance
  let H : PalmSample → ℝ≥0∞ := fun x => palmWeight P x * Measure.dirac (readCode x) {c}
  have hH : Measurable H := (palmWeight_measurable P).mul
    ((measurable_of_countable (fun d : P191.CutCode => Measure.dirac d {c})).comp readCode_measurable)
  have hB : Measurable (fun x : PalmSample => Measure.dirac (readBit x) {b}) :=
    (measurable_of_countable (fun v : Bool => Measure.dirac v {b})).comp readBit_measurable
  have hmul : Measurable (fun z : FiniteSample k × Flag (ST4.size k) =>
      Measure.dirac (readBit ⟨k,z⟩) {b} * H ⟨k,z⟩) :=
    (hB.mul hH).comp (P191.measurable_sigma_in k)
  simp_rw [dirac_pair_atom,mul_left_comm (palmWeight P _)]
  change (∫⁻ z, Measure.dirac (readBit ⟨k,z⟩) {b} * H ⟨k,z⟩
    ∂(finiteLaw k).prod Measure.count) = _
  rw [lintegral_prod_symm _ hmul.aemeasurable]
  have hseed (t : Flag (ST4.size k)) :
      (∫⁻ y : FiniteSample k, Measure.dirac (readBit ⟨k,y,t⟩) {b} * H ⟨k,y,t⟩ ∂finiteLaw k) =
        S48.fairBit {b} * ∫⁻ y : FiniteSample k, H ⟨k,y,t⟩ ∂finiteLaw k := by
    have ht : Measurable (fun y : FiniteSample k => H ⟨k,y,t⟩) :=
      hH.comp ((P191.measurable_sigma_in k).comp (measurable_id.prodMk measurable_const))
    have hb : Measurable (fun y : FiniteSample k => Measure.dirac (readBit ⟨k,y,t⟩) {b}) :=
      (measurable_of_countable (fun v : Bool => Measure.dirac v {b})).comp (finiteBit_measurable k t)
    have hm' : Measurable (fun y : FiniteSample k =>
        Measure.dirac (readBit ⟨k,y,t⟩) {b} * H ⟨k,y,t⟩) := hb.mul ht
    rw [finiteLaw,lintegral_prod _ hm'.aemeasurable,
      lintegral_prod _ ht.aemeasurable]
    rw [← lintegral_const_mul _ (Measurable.lintegral_prod_right' ht)]
    apply lintegral_congr
    intro y
    let a := H ⟨k,(y,fun _ => 0),t⟩
    change (∫⁻ u, Measure.dirac (loopSign u (physicalLoopKey (representative y.1) t)) {b} * a ∂seedsLaw) =
      S48.fairBit {b} * ∫⁻ _ : Seeds, a ∂seedsLaw
    have : IsProbabilityMeasure seedsLaw := seeds_probability
    have hdir : Measurable (fun u : Seeds =>
        Measure.dirac (loopSign u (physicalLoopKey (representative y.1) t)) {b}) :=
      (measurable_of_countable (fun v : Bool => Measure.dirac v {b})).comp
        (loopSign_measurable (physicalLoopKey (representative y.1) t))
    rw [lintegral_mul_const a hdir,
      loopSign_integral,lintegral_const,measure_univ,mul_one]
  simp_rw [hseed]
  rw [lintegral_const_mul _ (measurable_of_countable
    (fun t : Flag (ST4.size k) => ∫⁻ y : FiniteSample k, H ⟨k,y,t⟩ ∂finiteLaw k))]
  have hfin : Measurable (fun z : FiniteSample k × Flag (ST4.size k) => H ⟨k,z⟩) :=
    hH.comp (P191.measurable_sigma_in k)
  rw [← lintegral_prod_symm _ hfin.aemeasurable]
  exact congrArg (S48.fairBit {b} * ·) (finite_weighted_atom hr P k c)

end CriticalFK.P659

#print axioms CriticalFK.P659.finite_bit_atom
