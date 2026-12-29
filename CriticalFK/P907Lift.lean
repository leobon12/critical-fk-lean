import CriticalFK.P488Tools
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! P907: samples with given laws are put over a space which carries only their readouts: each is drawn from its conditional
law given the readout, with its own uniform number. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval
namespace CriticalFK.P907

variable {X A Y B M : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace B] [MeasurableSpace M]

/-- One sample from its readout and a uniform number. -/
theorem lift_one [StandardBorelSpace X] [StandardBorelSpace A] (ν : Measure X) [IsProbabilityMeasure ν] {g : X → A} (hg : Measurable g) :
    ∃ F : A × I → X, Measurable F ∧ ((ν.map g).prod volume).map F = ν ∧ ∀ᵐ p ∂(ν.map g).prod (volume : Measure I), g (F p) = p.1 := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure ν
  have hj : Measurable fun x => (g x, x) := hg.prodMk measurable_id
  let ρ : Measure (A × X) := ν.map fun x => (g x, x)
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hj.aemeasurable).2 inferInstance
  have hf : ρ.fst = ν.map g := by
    rw [Measure.fst, Measure.map_map measurable_fst hj]; rfl
  obtain ⟨f, hm, hκ⟩ := Kernel.exists_measurable_map_eq_unitInterval ρ.condKernel
  have hG : Measurable fun p : A × I => (p.1, f p.1 p.2) := measurable_fst.prodMk hm
  have : IsProbabilityMeasure (ν.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have key : ((ν.map g).prod volume).map (fun p : A × I => (p.1, f p.1 p.2)) = ρ := by
    conv_rhs => rw [← ρ.disintegrate ρ.condKernel, hf]
    ext S hS
    rw [Measure.map_apply hG hS, Measure.prod_apply (hG hS), Measure.compProd_apply hS]
    refine lintegral_congr fun a => ?_
    have ha : Measurable (f a) := hm.comp measurable_prodMk_left
    rw [← hκ a, Measure.map_apply ha (measurable_prodMk_left hS)]
    rfl
  refine ⟨fun p => f p.1 p.2, hm, ?_, ?_⟩
  · have h1 := congrArg (Measure.map Prod.snd) key
    rw [Measure.map_map measurable_snd hG, Measure.map_map measurable_snd hj] at h1
    exact h1.trans Measure.map_id
  · have hS : MeasurableSet {p : A × X | g p.2 = p.1} := measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst
    have h1 : ∀ᵐ p ∂ρ, g p.2 = p.1 := (ae_map_iff hj.aemeasurable hS).2 (.of_forall fun x => rfl)
    rw [← key] at h1
    exact (ae_map_iff hG.aemeasurable hS).1 h1

abbrev Over (M : Type) := M × ((ℕ → I) × I)
def overLaw (μ : Measure M) : Measure (Over M) := μ.prod ((Measure.infinitePi fun _ : ℕ => (volume : Measure I)).prod volume)
instance (μ : Measure M) [IsProbabilityMeasure μ] : IsProbabilityMeasure (overLaw μ) := by unfold overLaw; infer_instance

theorem over_ae (μ : Measure M) [IsProbabilityMeasure μ] {P : M → Prop} (h : ∀ᵐ m ∂μ, P m) : ∀ᵐ y ∂overLaw μ, P y.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

/-- **All samples over one space.** -/
theorem lift_all [StandardBorelSpace X] [StandardBorelSpace A] [StandardBorelSpace Y] [StandardBorelSpace B]
    (μ : Measure M) [IsProbabilityMeasure μ] (ν : ℕ → Measure X) [∀ n, IsProbabilityMeasure (ν n)] {g : ℕ → X → A}
    (hg : ∀ n, Measurable (g n)) {r : ℕ → M → A} (hr : ∀ n, Measurable (r n)) (h : ∀ n, μ.map (r n) = (ν n).map (g n))
    (η : Measure Y) [IsProbabilityMeasure η] {g' : Y → B} (hg' : Measurable g') {r' : M → B} (hr' : Measurable r')
    (h' : μ.map r' = η.map g') :
    ∃ (x : Over M → ℕ → X) (y : Over M → Y), Measurable x ∧ Measurable y ∧ (∀ n, (overLaw μ).map (fun p => x p n) = ν n) ∧
      (overLaw μ).map y = η ∧ ∀ᵐ p ∂overLaw μ, (∀ n, g n (x p n) = r n p.1) ∧ g' (y p) = r' p.1 := by
  choose F hF hF1 hF2 using fun n => lift_one (ν n) (hg n)
  obtain ⟨G, hG, hG1, hG2⟩ := lift_one η hg'
  have e1 (n : ℕ) : MeasurePreserving (fun p : Over M => (r n p.1, p.2.1 n)) (overLaw μ) (((ν n).map (g n)).prod volume) := by
    rw [← h n]
    exact (MeasurePreserving.prod ⟨hr n, rfl⟩ ((measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) n).comp
      measurePreserving_fst))
  have e2 : MeasurePreserving (fun p : Over M => (r' p.1, p.2.2)) (overLaw μ) ((η.map g').prod volume) := by
    rw [← h']
    exact (MeasurePreserving.prod ⟨hr', rfl⟩ measurePreserving_snd)
  refine ⟨fun p n => F n (r n p.1, p.2.1 n), fun p => G (r' p.1, p.2.2), Measurable.of_eval fun n => (hF n).comp (e1 n).measurable,
    hG.comp e2.measurable, fun n => ?_, ?_, ?_⟩
  · have : (fun p : Over M => F n (r n p.1, p.2.1 n)) = F n ∘ fun p => (r n p.1, p.2.1 n) := rfl
    rw [this, ← Measure.map_map (hF n) (e1 n).measurable, (e1 n).map_eq, hF1]
  · have : (fun p : Over M => G (r' p.1, p.2.2)) = G ∘ fun p => (r' p.1, p.2.2) := rfl
    rw [this, ← Measure.map_map hG e2.measurable, e2.map_eq, hG1]
  · exact (ae_all_iff.2 fun n => (e1 n).quasiMeasurePreserving.ae (hF2 n)).and (e2.quasiMeasurePreserving.ae hG2)

end CriticalFK.P907
#print axioms CriticalFK.P907.lift_all
