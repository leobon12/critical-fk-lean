import CriticalFK.P1894Coins

/-! P1894: the pool which shows a list of properties, one seed for each. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1894
open CriticalFK.I01 P1759

section draw
variable {X : Type} [MeasurableSpace X] {P Q : SeedKey → X → Prop}

/-- Tilted seeds. -/
def tilted (P Q : SeedKey → X → Prop) (r : X × Seeds) : Seeds := fun k => tilt (P k r.1) (Q k r.1) (r.2 k)

theorem tilted_measurable (hP : ∀ k, MeasurableSet {x | P k x}) (hQ : ∀ k, MeasurableSet {x | Q k x}) : Measurable (tilted P Q) :=
  measurable_pi_iff.2 fun k => tilt_measurable (measurable_fst (hP k)) (measurable_fst (hQ k)) ((measurable_pi_apply k).comp measurable_snd)

/-- The pool which shows P and Q. -/
def draw (hP : ∀ k, MeasurableSet {x | P k x}) (hQ : ∀ k, MeasurableSet {x | Q k x}) : Kernel X Seeds :=
  ⟨fun x => seedsLaw.map fun s => tilted P Q (x,s), by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have h := tilted_measurable hP hQ
    have e : (fun x => (seedsLaw.map fun s => tilted P Q (x,s)) A) = fun x => seedsLaw (Prod.mk x ⁻¹' (tilted P Q ⁻¹' A)) :=
      funext fun x => Measure.map_apply (h.comp measurable_prodMk_left) hA
    rw [e]; exact measurable_measure_prodMk_left (h hA)⟩

theorem draw_apply (hP : ∀ k, MeasurableSet {x | P k x}) (hQ : ∀ k, MeasurableSet {x | Q k x}) (x : X) :
    draw hP hQ x = seedsLaw.map fun s => tilted P Q (x,s) := rfl

theorem draw_markov (hP : ∀ k, MeasurableSet {x | P k x}) (hQ : ∀ k, MeasurableSet {x | Q k x}) : IsMarkovKernel (draw hP hQ) :=
  ⟨fun x => (Measure.isProbabilityMeasure_map_iff ((tilted_measurable hP hQ).comp measurable_prodMk_left).aemeasurable).2 inferInstance⟩

theorem draw_congr (hP : ∀ k, MeasurableSet {x | P k x}) (hQ : ∀ k, MeasurableSet {x | Q k x}) {P' Q' : SeedKey → X → Prop}
    (hP' : ∀ k, MeasurableSet {x | P' k x}) (hQ' : ∀ k, MeasurableSet {x | Q' k x}) {x x' : X} (h1 : ∀ k, P k x ↔ P' k x') (h2 : ∀ k, Q k x ↔ Q' k x') :
    draw hP hQ x = draw hP' hQ' x' := by
  rw [draw_apply, draw_apply]; congr 1; funext s k; simp only [tilted, h1 k, h2 k]

/-- What the pool shows. -/
theorem draw_shows (hP : ∀ k, MeasurableSet {x | P k x}) (hQ : ∀ k, MeasurableSet {x | Q k x}) {x : X} (h : ∀ k, P k x → ¬ Q k x) :
    ∀ᵐ s ∂draw hP hQ x, ∀ k, (P k x → s k < 1/2) ∧ (Q k x → 1/2 ≤ s k) := by
  refine ae_all_iff.2 fun k => ?_
  have hm : Measurable fun s => tilted P Q (x,s) := (tilted_measurable hP hQ).comp measurable_prodMk_left
  have hs : MeasurableSet {s : Seeds | (P k x → s k < 1/2) ∧ (Q k x → 1/2 ≤ s k)} :=
    ((MeasurableSet.const _).imp (measurableSet_lt (measurable_pi_apply k) measurable_const)).inter
      ((MeasurableSet.const _).imp (measurableSet_le measurable_const (measurable_pi_apply k)))
  rw [draw_apply]
  refine (ae_map_iff hm.aemeasurable hs).2 ?_
  have h1 : ∀ᵐ s ∂seedsLaw, s k ∈ Ico (0:ℝ) 1 := by
    have h2 : ∀ᵐ c ∂seedLaw, c ∈ Ico (0:ℝ) 1 := ae_restrict_mem measurableSet_Ico
    rw [← Measure.infinitePi_map_eval (fun _ : SeedKey => seedLaw) k] at h2
    exact ae_of_ae_map (measurable_pi_apply k).aemeasurable h2
  filter_upwards [h1] with s h3
  refine ⟨fun hp => ?_, fun hq => ?_⟩
  · simp only [tilted, tilt, if_pos hp]; linarith [h3.2]
  · simp only [tilted, tilt, if_neg fun hp => h k hp hq, if_pos hq]; linarith [h3.1]

end draw

end CriticalFK.P1894
