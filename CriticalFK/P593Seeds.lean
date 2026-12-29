import CriticalFK.P593Unit

/-! P593: the marks which a chart uses, and the law of all other marks. The seeds are independent: given the used ones the
others are a fresh copy. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P593
open I01

/-- The seed of a cut at a mark. -/
def timeKey : MosaicTime → Option SeedKey
  | .mark _ _ k => some (4,[],k)
  | _ => none

/-- The seeds which the requests of the chart use. -/
def usedKeys (c : FiniteChartCode) : Finset SeedKey :=
  (((mosaicRequests c.key.requests).flatMap MosaicRequest.times).filterMap timeKey).toFinset

/-- The marks which the chart uses; the other seeds are put to 0. -/
def usedMarks (c : FiniteChartCode) (m : MosaicMarks) : MosaicMarks := (fun k => if k ∈ usedKeys c then m.1 k else 0,m.2)

/-- Used seeds from s, the others from s'. -/
def splice (U : Finset SeedKey) (s s' : Seeds) : Seeds := fun k => if k ∈ U then s k else s' k

theorem usedMarks_measurable (c : FiniteChartCode) : Measurable (usedMarks c) := by
  refine (measurable_pi_iff.2 fun k => ?_).prodMk measurable_snd
  by_cases h : k ∈ usedKeys c
  · simp only [h, ite_true]; exact (measurable_pi_apply k).comp measurable_fst
  · simp only [h, ite_false]; exact measurable_const

theorem splice_measurable (U : Finset SeedKey) : Measurable fun q : Seeds × Seeds => splice U q.1 q.2 :=
  measurable_pi_iff.2 fun k => by
    by_cases h : k ∈ U
    · simp only [splice, h, ite_true]; exact (measurable_pi_apply k).comp measurable_fst
    · simp only [splice, h, ite_false]; exact (measurable_pi_apply k).comp measurable_snd

theorem splice_used (c : FiniteChartCode) (m : MosaicMarks) (s : Seeds) :
    splice (usedKeys c) (usedMarks c m).1 s = splice (usedKeys c) m.1 s := by
  funext k
  by_cases h : k ∈ usedKeys c <;> simp [splice, usedMarks, h]

theorem used_splice (c : FiniteChartCode) (m : MosaicMarks) (s : Seeds) :
    usedMarks c (splice (usedKeys c) m.1 s,m.2) = usedMarks c m := by
  refine Prod.ext (funext fun k => ?_) rfl
  by_cases h : k ∈ usedKeys c <;> simp [splice, usedMarks, h]

instance seedLaw_prob : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
instance seeds_prob : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
instance marks_sfinite : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance

/-- Two independent copies, used seeds from the first and the others from the second, give the law of the seeds. -/
theorem splice_law (U : Finset SeedKey) : (seedsLaw.prod seedsLaw).map (fun q => splice U q.1 q.2) = seedsLaw := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (splice_measurable U) (.pi s.countable_toSet fun i _ => ht i)]
  have e : (fun q : Seeds × Seeds => splice U q.1 q.2) ⁻¹' (s : Set SeedKey).pi t =
      ((s.filter (· ∈ U) : Finset SeedKey) : Set SeedKey).pi t ×ˢ ((s.filter (· ∉ U) : Finset SeedKey) : Set SeedKey).pi t := by
    ext q
    simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, Finset.mem_filter, splice]
    constructor
    · exact fun h => ⟨fun i hi => by simpa [hi.2] using h i hi.1, fun i hi => by simpa [hi.2] using h i hi.1⟩
    · intro h i hi
      by_cases hu : i ∈ U
      · simpa [hu] using h.1 i ⟨hi, hu⟩
      · simpa [hu] using h.2 i ⟨hi, hu⟩
  rw [e, Measure.prod_prod]
  unfold seedsLaw
  rw [Measure.infinitePi_pi _ (fun i _ => ht i), Measure.infinitePi_pi _ (fun i _ => ht i)]
  exact Finset.prod_filter_mul_prod_filter_not s (· ∈ U) _

/-- Given the used marks the others are a fresh copy. -/
theorem fresh_marks (c : FiniteChartCode) {φ : MosaicMarks × MosaicMarks → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ m, φ (usedMarks c m,m) ∂mosaicMarkLaw =
      ∫⁻ m, ∫⁻ s, φ (usedMarks c m,(splice (usedKeys c) (usedMarks c m).1 s,(usedMarks c m).2)) ∂seedsLaw ∂mosaicMarkLaw := by
  have h1 : Measurable fun m : MosaicMarks => φ (usedMarks c m,m) := hφ.comp ((usedMarks_measurable c).prodMk measurable_id)
  have h2 : Measurable fun q : MosaicMarks × Seeds => φ (usedMarks c q.1,(splice (usedKeys c) q.1.1 q.2,q.1.2)) :=
    hφ.comp (((usedMarks_measurable c).comp measurable_fst).prodMk
      (((splice_measurable _).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd))
  simp only [splice_used]
  change _ = ∫⁻ m, ∫⁻ s, φ (usedMarks c m,(splice (usedKeys c) m.1 s,m.2)) ∂seedsLaw ∂mosaicMarkLaw
  unfold mosaicMarkLaw
  rw [lintegral_prod_symm' _ h1, lintegral_prod_symm' _ (Measurable.lintegral_prod_right' h2)]
  refine lintegral_congr fun l => ?_
  have h3 : Measurable fun s : Seeds => φ (usedMarks c (s,l),(s,l)) := h1.comp (measurable_id.prodMk measurable_const)
  conv_lhs => rw [← splice_law (usedKeys c), lintegral_map h3 (splice_measurable _)]
  refine (lintegral_prod _ (h3.comp (splice_measurable (usedKeys c))).aemeasurable).trans ?_
  refine lintegral_congr fun s => lintegral_congr fun s' => ?_
  exact congrArg (fun u => φ (u,(splice (usedKeys c) s s',l))) (used_splice c (s,l) s')

end CriticalFK.P593
