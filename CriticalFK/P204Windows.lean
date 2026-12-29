import CriticalFK.P204Measure
import CriticalFK.P204Interface
import CriticalFK.P206Coding
import IGBlueprint.Lib.N22_1AeMapSourceSigma

/-! Observation windows and disintegration from the part-F marginal input.
The general descent lemmas are also used elsewhere in the project. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P204

/-- On a sigma-finite standard Borel source, the outer measure of an
arbitrary target set equals that of its preimage. -/
theorem map_apply_of_standardBorel_source
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [MeasurableEq Y]
    (μ : Measure X) [SigmaFinite μ] {f : X → Y} (hf : Measurable f)
    (s : Set Y) : μ.map f s = μ (f ⁻¹' s) := by
  apply le_antisymm ?_ (Measure.le_map_apply hf.aemeasurable s)
  let H := toMeasurable μ (f ⁻¹' s)
  have hH : MeasurableSet H := measurableSet_toMeasurable _ _
  have hnot : ∀ᵐ x ∂μ.restrict Hᶜ, f x ∉ s := by
    apply (ae_restrict_iff' hH.compl).2
    exact Filter.Eventually.of_forall fun x hx hs => hx (subset_toMeasurable μ _ hs)
  have hzero : (μ.restrict Hᶜ).map f s = 0 := by
    have h := Lib.N22_1.ae_map_pred_source_sigmaFinite
      (P := μ.restrict Hᶜ) (p := fun y => y ∉ s) hf hnot
    simpa only [not_not, ofPred_mem_eq] using (ae_iff.mp h)
  calc
    μ.map f s = ((μ.restrict H).map f + (μ.restrict Hᶜ).map f) s := by
      rw [← Measure.map_add _ _ hf, Measure.restrict_add_restrict_compl hH]
    _ = (μ.restrict H).map f s := by rw [Measure.add_apply, hzero, add_zero]
    _ ≤ (μ.restrict H).map f univ := measure_mono (subset_univ _)
    _ = μ (f ⁻¹' s) := by
      rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact measure_toMeasurable _

/-- Saturated finite windows and their almost-everywhere cover give
sigma-finiteness of the observation, not only of the source. -/
theorem sigmaFinite_map_of_ae_cover
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [MeasurableEq Y]
    (μ : Measure X) [SigmaFinite μ] {f : X → Y} (hf : Measurable f)
    (s : ℕ → Set Y) (hfin : ∀ n, μ (f ⁻¹' s n) < ∞)
    (hcover : ∀ᵐ x ∂μ, ∃ n, f x ∈ s n) : SigmaFinite (μ.map f) := by
  apply sigmaFinite_of_ae_cover (μ.map f) s
  · intro n
    rw [map_apply_of_standardBorel_source μ hf]
    exact hfin n
  · exact Lib.N22_1.ae_map_pred_source_sigmaFinite hf hcover

/-- Expose HF6 at a fixed parity and coordinate ball. -/
theorem arcMarginal_sigmaFinite_of (h : ArcMarginalSigmaFinite) (p : Bool)
    (B : Window) (hB : S10.CoordinateBall B) :
    SigmaFinite ((S10.arcCampbell p B).map Prod.snd) := h p B hB

/-- Measurable windows on the retained arc, with finite Campbell mass,
cover the entire observation space, including exceptional values. -/
theorem arcObservation_windows_of (h : ArcMarginalSigmaFinite) (p : Bool)
    (B : Window) (hB : S10.CoordinateBall B) :
    ∃ E : ℕ → Set S10.ArcData,
      (∀ n, MeasurableSet (E n)) ∧
      (∀ n, S10.arcCampbell p B (Prod.snd ⁻¹' E n) < ∞) ∧
      ⋃ n, E n = univ := by
  let μ := (S10.arcCampbell p B).map Prod.snd
  let : SigmaFinite μ := arcMarginal_sigmaFinite_of h p B hB
  refine ⟨spanningSets μ, measurableSet_spanningSets μ, ?_, iUnion_spanningSets μ⟩
  intro n
  rw [← Measure.map_apply measurable_snd (measurableSet_spanningSets μ n)]
  exact measure_spanningSets_lt_top μ n

/-- Any measurable record which retains the initial observation inherits
its sigma-finite windows, even after an arbitrary restriction. -/
theorem sigmaFinite_retained_record
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) [SigmaFinite (μ.map f)]
    {R : X → Z} (hR : Measurable R) {q : Z → Y} (hq : Measurable q)
    (hretain : q ∘ R = f) (A : Set X) : SigmaFinite ((μ.restrict A).map R) := by
  have hle : (μ.restrict A).map f ≤ μ.map f :=
    Measure.map_mono (Measure.restrict_le_self) hf
  let : SigmaFinite ((μ.restrict A).map f) := Measure.sigmaFinite_of_le _ hle
  have heq : (((μ.restrict A).map R).map q) = (μ.restrict A).map f := by
    rw [Measure.map_map hq hR, hretain]
  apply SigmaFinite.of_map _ hq.aemeasurable
  rw [heq]
  infer_instance

/-- The marked arc observation retains its arc coordinate. -/
theorem markedArcMarginal_sigmaFinite_of (h : ArcMarginalSigmaFinite) (p : Bool)
    (B : Window) (hB : S10.CoordinateBall B) :
    SigmaFinite ((S10.arcCampbell p B).map
      (fun x => (x.1.2, x.2))) := by
  let := arcMarginal_sigmaFinite_of h p B hB
  simpa only [Measure.restrict_univ, Function.comp_def] using
    sigmaFinite_retained_record (S10.arcCampbell p B) measurable_snd
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      measurable_snd rfl univ

/-- Once the stopped record is proved measurable, its finite observation
windows follow from the retained initial arc. No future coordinate is used. -/
theorem stoppedArcMarginal_sigmaFinite_of (h : ArcMarginalSigmaFinite) (p : Bool)
    (B : Window) (hB : S10.CoordinateBall B) (S : PrefixStop)
    (hR : Measurable (fun x : S10.ArcSample => S10.arcPrefixRecord x S)) :
    SigmaFinite (((S10.arcCampbell p B).restrict
      {x | S10.arcRemainder x ∈ S.live}).map (fun x => S10.arcPrefixRecord x S)) := by
  let := arcMarginal_sigmaFinite_of h p B hB
  exact sigmaFinite_retained_record (S10.arcCampbell p B) measurable_snd
    hR measurable_fst rfl _

/-- Disintegration over the actual initial arc is justified by its finite
windows. Identifying this kernel with the SLE/GFF prescription is separate. -/
theorem arcObservation_disintegration_of (h : ArcMarginalSigmaFinite) (p : Bool)
    (B : Window) (hB : S10.CoordinateBall B) :
    ∃ K : Kernel S10.ArcData S10.ArcSample, IsMarkovKernel K ∧
      (S10.arcCampbell p B).map (fun x => (x.2, x)) =
        ((S10.arcCampbell p B).map Prod.snd).compProd K := by
  let := P206.arcSample_standardBorel
  let : Nonempty S10.ArcData := ⟨⟨Curve.const (pt 0), 0⟩⟩
  let : Nonempty S10.ArcSample := inferInstance
  let := arcMarginal_sigmaFinite_of h p B hB
  obtain ⟨K, hK, hG⟩ := Lib.N22_1.exists_sigmaFinite_given
    (P := S10.arcCampbell p B) measurable_snd measurable_id
  exact ⟨K, hK, Lib.N22_1.given_sigmaFinite_pair measurable_snd measurable_id hG⟩

end CriticalFK.P204
