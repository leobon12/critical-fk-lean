import CriticalFK.P579PlanDefs
import CriticalFK.P191MarkedBundle
import CriticalFK.P397Laws
import CriticalFK.P574Tape
import CriticalFK.P395Lift
import CriticalFK.P509Words

/-! H19: the paired law of P579 is a bind with a MEASURABLE kernel. Without this lemma nothing can be
said about `pairedLaw` (a bind with a kernel which is not measurable is junk). -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace CriticalFK.H19
open I01 P579

theorem zDisk_measurable (red : Bool) : Measurable (zDisk red) := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  have h : Measurable fun y : ST1.Sample (ST4.size k) =>
      zDisk red ⟨k, (y, fun _ => 0), t⟩ := by
    apply P191.measurable_sigma_out
    intro c
    let m : S03.MarkedLoop (ST4.size k) := ⟨c, (ST1.interfaceGraph (ST1.representative c).1.val
      (ST1.representative c).2).connectedComponentMk t, t, rfl⟩
    let v : S08.Filling := ((embeddedCut m).map fun q => (cutSide red q).filling).getD pointFilling
    exact (measurable_const : Measurable fun _ : ST1.MarkTriple (ST1.representative c).1.val => v)
  exact h.comp measurable_fst

theorem uniformBelow_probability (n : ℕ) : IsProbabilityMeasure (uniformBelow n) := by
  unfold uniformBelow
  split_ifs with h
  · infer_instance
  · exact P395.uniformOn_prob ⟨0, by simp; omega⟩

theorem coin_probability : IsProbabilityMeasure I01.coinLaw := P574.coin_prob

theorem explore_probability (δ : TargetedDesign) (r : ℝ) (T : S08.Filling) :
    IsProbabilityMeasure (exploreMain δ r T) := by
  have := coin_probability
  have := uniformBelow_probability (T.1-1)
  unfold exploreMain
  exact (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).2 inferInstance

theorem inner_probability (e : PassageCase) (r : ℝ) (y : TargetedSample) :
    IsProbabilityMeasure (targetedInner e r y) := by
  have := coin_probability
  have := uniformBelow_probability (y.offspring e r).1
  have := uniformBelow_probability ((y.offspring e r).1-1)
  have := P509.rawWord_prob (F14.segmentBudget (y.offspring e r).1)
  unfold targetedInner
  exact (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).2 inferInstance

/-- The conditional law of the targeted sample, given the disk. -/
def inner (e : PassageCase) (δ : TargetedDesign) (r : ℝ) (T : S08.Filling) : Measure TargetedSample :=
  (exploreMain δ r T).bind (targetedInner e r)

theorem inner_law (e : PassageCase) (δ : TargetedDesign) (r : ℝ) (T : S08.Filling) :
    IsProbabilityMeasure (inner e δ r T) := by
  have := explore_probability δ r T
  constructor
  unfold inner
  rw [Measure.bind_apply MeasurableSet.univ (Measurable.of_discrete).aemeasurable]
  have : ∀ y, targetedInner e r y univ = 1 := fun y => (inner_probability e r y).measure_univ
  simp [this]

/-- A kernel which reads its first variable through a countable label. -/
theorem label_kernel {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Countable γ] [MeasurableSingletonClass γ] (κ : γ → Measure β) (hκ : ∀ c, IsProbabilityMeasure (κ c))
    {T : α → γ} (hT : Measurable T) : Measurable fun z => (κ (T z)).map (Prod.mk z) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have h0 : ∀ z, (κ (T z)).map (Prod.mk z) E = κ (T z) (Prod.mk z ⁻¹' E) := fun z =>
    Measure.map_apply measurable_prodMk_left hE
  simp_rw [h0]
  have h1 : ∀ c : γ, Measurable fun z : α => κ c (Prod.mk z ⁻¹' E) := fun c => by
    have := hκ c
    exact measurable_measure_prodMk_left hE
  have h : Measurable fun p : γ × α => κ p.1 (Prod.mk p.2 ⁻¹' E) :=
    measurable_from_prod_countable_right h1
  exact h.comp (hT.prodMk measurable_id)

/-- The kernel of `pairedLaw`. -/
def kernel (red : Bool) (e : PassageCase) (δ : TargetedDesign) (r : ℝ) (z : PalmSample) :
    Measure (PalmSample × TargetedSample) := (inner e δ r (zDisk red z)).map (Prod.mk z)

theorem kernel_apply (red : Bool) (e : PassageCase) (δ : TargetedDesign) (r : ℝ) (z : PalmSample)
    {E : Set (PalmSample × TargetedSample)} (hE : MeasurableSet E) :
    kernel red e δ r z E = inner e δ r (zDisk red z) (Prod.mk z ⁻¹' E) :=
  Measure.map_apply measurable_prodMk_left hE

theorem kernel_measurable (red : Bool) (e : PassageCase) (δ : TargetedDesign) (r : ℝ) :
    Measurable (kernel red e δ r) :=
  label_kernel (inner e δ r) (inner_law e δ r) (zDisk_measurable red)

theorem paired_eq (red : Bool) (e : PassageCase) (δ : TargetedDesign) (r P : ℝ) :
    pairedLaw red e δ r P = (ordinaryLaw ((2:ℝ)^(S18.dyadicIndex P))).bind (kernel red e δ r) := rfl

theorem paired_apply (red : Bool) (e : PassageCase) (δ : TargetedDesign) (r P : ℝ)
    {E : Set (PalmSample × TargetedSample)} (hE : MeasurableSet E) :
    pairedLaw red e δ r P E = ∫⁻ z, inner e δ r (zDisk red z) (Prod.mk z ⁻¹' E)
      ∂ordinaryLaw ((2:ℝ)^(S18.dyadicIndex P)) := by
  rw [paired_eq, Measure.bind_apply hE (kernel_measurable red e δ r).aemeasurable]
  exact lintegral_congr fun z => kernel_apply red e δ r z hE

/-- **First clause of `P579.GapLaw`**, for every set. -/
theorem paired_fst (red : Bool) (e : PassageCase) (δ : TargetedDesign) (r P : ℝ) (S : Set PalmSample) :
    pairedLaw red e δ r P (Prod.fst ⁻¹' S) ≤ ordinaryLaw ((2:ℝ)^(S18.dyadicIndex P)) S := by
  set μ := ordinaryLaw ((2:ℝ)^(S18.dyadicIndex P))
  have hT : MeasurableSet (toMeasurable μ S) := measurableSet_toMeasurable _ _
  calc pairedLaw red e δ r P (Prod.fst ⁻¹' S)
      ≤ pairedLaw red e δ r P (Prod.fst ⁻¹' toMeasurable μ S) :=
        measure_mono (preimage_mono (subset_toMeasurable _ _))
    _ = ∫⁻ z, (toMeasurable μ S).indicator 1 z ∂μ := by
        rw [paired_apply red e δ r P (measurable_fst hT)]
        refine lintegral_congr fun z => ?_
        have := inner_law e δ r (zDisk red z)
        by_cases hz : z ∈ toMeasurable μ S
        · have : Prod.mk z ⁻¹' (Prod.fst ⁻¹' toMeasurable μ S) = (univ : Set TargetedSample) :=
            eq_univ_of_forall fun _ => hz
          rw [this, measure_univ, indicator_of_mem hz]; rfl
        · have : Prod.mk z ⁻¹' (Prod.fst ⁻¹' toMeasurable μ S) = (∅ : Set TargetedSample) :=
            eq_empty_of_forall_notMem fun _ h => hz h
          rw [this, measure_empty, indicator_of_notMem hz]
    _ = μ S := by rw [lintegral_indicator_one hT, measure_toMeasurable]

/-- The main disk of the second coordinate is the disk of the first one. -/
theorem inner_main (e : PassageCase) (δ : TargetedDesign) (r : ℝ) (T : S08.Filling) :
    inner e δ r T {y | y.main = T} = 1 := by
  have := explore_probability δ r T
  unfold inner
  rw [Measure.bind_apply (MeasurableSet.of_discrete) (Measurable.of_discrete).aemeasurable]
  have h1 : ∀ y : TargetedSample, y.main = T → targetedInner e r y {y | y.main = T} = 1 := by
    intro y hy
    have := inner_probability e r y
    refine le_antisymm prob_le_one ?_
    have h2 : targetedInner e r y {y | y.main = T}ᶜ = 0 := by
      unfold targetedInner
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      refine measure_mono_null (t := ∅) (fun w hw => ?_) measure_empty
      exact (hw hy).elim
    rw [(prob_compl_eq_zero_iff MeasurableSet.of_discrete).1 h2]
  have h3 : ∀ᵐ y ∂exploreMain δ r T, y.main = T := by
    unfold exploreMain
    rw [ae_map_iff (Measurable.of_discrete).aemeasurable MeasurableSet.of_discrete]
    exact Filter.Eventually.of_forall fun _ => rfl
  rw [lintegral_congr_ae (h3.mono h1)]
  simp

end CriticalFK.H19
