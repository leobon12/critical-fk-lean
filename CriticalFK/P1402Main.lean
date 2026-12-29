import CriticalFK.P1402Local
import CriticalFK.P1402Defs
import CriticalFK.P1300Marks

/-! P1402: the likelihood on tubes for the corrected reference, from the masses of single keys. Each of
the seven statements below speaks about one sequence of scales; no extraction occurs in them. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1402
open I01 P1299

/-- Keys outside of a set of vanishing reference mass. The set may depend on the scale. -/
def Usual (c : FiniteChartCode) (P : ℕ → ℝ) (ok : ℕ → RawChartKey c → Prop) : Prop :=
  Tendsto (fun j => (completedReferenceLaw c (P j)).real {k | ¬ ok j k}) atTop (𝓝 0)

/-- Near every good point and on tubes, for the usual keys of one chart. -/
abbrev KeyNear (c : FiniteChartCode) (P : ℕ → ℝ) (ok : ℕ → RawChartKey c → Prop)
    (m w : ℕ → RawChartKey c → ℝ) (f : ChartScales → (Nuis c → ℝ) → ℝ) (U : Set ChartScales) : Prop :=
  Near (chunkScale c) (fun j k => KeyFine c (P j) k ∧ ok j k) (fun j => keyPair c (P j)) m w f U

/-- Mass of one key at fixed marks, with the Gaussian form in the nuisance discrepancies. -/
def FixedMarks : Prop := OnScales fun c bound P =>
  ∃ (ok : ℕ → RawChartKey c → Prop) (β : ChartScales → ℝ) (U : Set ChartScales), Usual c P ok ∧
    Full c P U ∧ ContinuousOn β U ∧ (∀ s ∈ U, 0 ≤ β s) ∧
    ∀ s ∈ U, ∀ K > 0, ∀ δ > 0, ∃ V, IsOpen V ∧ s ∈ V ∧ ∀ᶠ j in atTop, ∀ k, KeyFine c (P j) k ∧ ok j k →
      (keyPair c (P j) k).1 ∈ V → keyPair c (P j) k ∈ tube (chunkScale c) K →
      ∀ m ∈ P1300.markCell P1300.At.now c bound (P j) k,
        |(pairLaw (P j)).real (P1300.mapsAt P1300.At.now c (P j) k m) -
          β (keyPair c (P j) k).1 * gaussRatio (chunkScale c (keyPair c (P j) k).1) (keyPair c (P j) k).2 *
            (P1300.markUnit c (P j) * weight c (P j) k)| ≤ δ * (P1300.markUnit c (P j) * weight c (P j) k)

/-- Mass of the marks of one key. -/
def MarkCells : Prop := OnScales fun c bound P =>
  ∃ (ok : ℕ → RawChartKey c → Prop) (γ : ChartScales → ℝ) (U : Set ChartScales), Usual c P ok ∧
    Full c P U ∧ ContinuousOn γ U ∧ (∀ s ∈ U, 0 ≤ γ s) ∧
    KeyNear c P ok (fun j k => mosaicMarkLaw.real (P1300.markCell P1300.At.now c bound (P j) k) *
      P1300.markUnit c (P j)) (fun _ _ => 1) (fun s _ => γ s) U

/-- Mass of one block atom under the corrected reference. -/
def BlockAtomsNear : Prop := OnScales fun c _ P => ∀ b : Fin c.blocks,
  ∃ (ok : ℕ → RawChartKey c → Prop) (ρ : ChartScales → ℝ) (U : Set ChartScales), Usual c P ok ∧
    Full c P U ∧ ContinuousOn ρ U ∧ (∀ s ∈ U, 0 < ρ s) ∧
    KeyNear c P ok (fun j k => (referenceBlockLaw c b (P j)).real {k.1 b})
      (fun j k => (headBias (compiledLayout c b) (k.1 b).1.1).toReal * P1300.blockWeight P1300.At.now c b (P j) (k.1 b))
      (fun s _ => ρ s) U

/-- Mass of the nuisance stage given the blocks. -/
def NuisanceAtomsNear : Prop := OnScales fun c _ P =>
  ∃ (ok : ℕ → RawChartKey c → Prop) (ρ : ChartScales → ℝ) (U : Set ChartScales), Usual c P ok ∧
    Full c P U ∧ ContinuousOn ρ U ∧ (∀ s ∈ U, 0 < ρ s) ∧
    KeyNear c P ok (fun j k => (nuisanceLaw c (P j) k.1).real {k.2})
      (fun j k => std (keyPair c (P j) k).2 * P1300.nuisanceWeight P1300.At.now c (P j) k.2)
      (fun s _ => ρ s) U

def MostlyBalanced : Prop := OnScales fun c bound P =>
  Tendsto (fun j => (badLaw c bound (P j)).real univ) atTop (𝓝 0)

def ReferenceKeysTypical : Prop := OnScales fun c _ P =>
  Usual c P fun j k => KeyTypical c (P j) k

def ScaleLimits : Prop := OnScales fun c _ P => ∃ R₀ : Measure ChartScales,
  S03.WeakLimit (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j))) R₀

section Exact
variable (c : FiniteChartCode) (bound : ℕ) {P : ℝ}

theorem event_measurable : MeasurableSet (chartEvent c bound P) :=
  ((measurableSet_setOfPred.2 (P1115.bounded_measurable c bound)).preimage measurable_snd).inter
    (measurableSet_setOfPred.2 (P1115.realized_measurable c P))

theorem key_measurable : Measurable fun z : PalmSample × MosaicMarks => rawChartKey c z.1 P z.2 :=
  P564.rawChartKey_measurable c P

theorem marks_sfinite : SFinite mosaicMarkLaw := by
  have := P1300.seeds_probability
  unfold mosaicMarkLaw; infer_instance

theorem event_finite (hP : 0 < P) :
    ((pairLaw P).prod mosaicMarkLaw) (chartEvent c bound P) < ∞ := by
  have := P659.pairLaw_probability P505.ring_law hP
  have := marks_sfinite
  refine (measure_mono (t := univ ×ˢ {m | boundedChartMarks c bound m}) fun z hz =>
    ⟨mem_univ _, hz.1⟩).trans_lt ?_
  rw [Measure.prod_prod, measure_univ, one_mul]
  exact P1300.bounded_finite c bound

theorem good_finite (hP : 0 < P) : IsFiniteMeasure (goodLaw c bound P) := by
  have : IsFiniteMeasure (((pairLaw P).prod mosaicMarkLaw).restrict
      (chartEvent c bound P ∩ balancedEvent c P)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono inter_subset_left).trans_lt (event_finite c bound hP)⟩
  exact Measure.isFiniteMeasure_map _ _

theorem bad_finite (hP : 0 < P) : IsFiniteMeasure (badLaw c bound P) := by
  have : IsFiniteMeasure (((pairLaw P).prod mosaicMarkLaw).restrict
      (chartEvent c bound P \ balancedEvent c P)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono sdiff_subset).trans_lt (event_finite c bound hP)⟩
  exact Measure.isFiniteMeasure_map _ _

/-- The two parts together are the law of the raw key in an extraction. -/
theorem actual_split {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (hp : IsPrimaryExtraction p)
    (j : ℕ) (k : RawChartKey c) : finiteChartMeasure p c bound j {z | finiteKey p c j z = k} =
      (goodLaw c bound (p.scale j) + badLaw c bound (p.scale j)) {k} := by
  obtain ⟨hP0, hfin, hmap⟩ := hp.2.1 j
  have := P659.pairLaw_probability P505.ring_law hP0
  have : IsProbabilityMeasure p.law := by
    refine ⟨?_⟩
    rw [← preimage_univ (f := p.finite j), ← Measure.map_apply hfin .univ, hmap, measure_univ]
  have := marks_sfinite
  have hφ : Measurable (Prod.map (p.finite j) id : Ω × MosaicMarks → PalmSample × MosaicMarks) :=
    hfin.prodMap measurable_id
  have hφmap : (p.law.prod mosaicMarkLaw).map (Prod.map (p.finite j) id) =
      (pairLaw (p.scale j)).prod mosaicMarkLaw := by
    rw [← hmap, ← Measure.map_prod_map _ _ hfin measurable_id, Measure.map_id]
  have hb : MeasurableSet (balancedEvent c (p.scale j)) := P1300.balanced_measurable c _
  have hs := measurableSet_singleton k
  have hkm := key_measurable c (P := p.scale j)
  have hk := hkm hs
  have hE := event_measurable c bound (P := p.scale j)
  rw [Measure.add_apply, goodLaw, badLaw, Measure.map_apply hkm hs,
    Measure.map_apply hkm hs, Measure.restrict_apply hk, Measure.restrict_apply hk,
    ← inter_assoc, ← inter_sdiff_assoc, measure_inter_add_sdiff _ hb, ← hφmap,
    Measure.map_apply hφ (hk.inter hE), finiteChartMeasure,
    Measure.restrict_apply' (P1115.event_measurable p c bound j hfin)]
  rfl

/-- Fubini over the marks, without an extraction. -/
theorem good_mass (hP : 0 < P) (k : RawChartKey c) :
    MeasurableSet (P1300.markCell P1300.At.now c bound P k) ∧
    Measurable (fun m => pairLaw P (P1300.mapsAt P1300.At.now c P k m)) ∧
    goodLaw c bound P {k} = ∫⁻ m in P1300.markCell P1300.At.now c bound P k,
      pairLaw P (P1300.mapsAt P1300.At.now c P k m) ∂mosaicMarkLaw := by
  have := P659.pairLaw_probability P505.ring_law hP
  have := marks_sfinite
  have hr : MeasurableSet {z : PalmSample × MosaicMarks | c.Realized z.1 P z.2} :=
    measurableSet_setOfPred.2 (P1115.realized_measurable c P)
  have hk := key_measurable c (P := P) (measurableSet_singleton k)
  have hb : MeasurableSet {m : MosaicMarks | boundedChartMarks c bound m} :=
    measurableSet_setOfPred.2 (P1115.bounded_measurable c bound)
  have hbal : MeasurableSet (balancedEvent c P) := P1300.balanced_measurable c P
  let E : Set (PalmSample × MosaicMarks) :=
    ({z | c.Realized z.1 P z.2} ∩ balancedEvent c P) ∩ (fun z => rawChartKey c z.1 P z.2) ⁻¹' {k}
  have hE : MeasurableSet E := (hr.inter hbal).inter hk
  have hsec : Measurable fun m => pairLaw P (P1300.mapsAt P1300.At.now c P k m) :=
    measurable_measure_prodMk_right hE
  have hcell : MeasurableSet (P1300.markCell P1300.At.now c bound P k) :=
    hb.inter (hsec (measurableSet_singleton 0)).compl
  refine ⟨hcell, hsec, ?_⟩
  let B : Set (PalmSample × MosaicMarks) := {z | boundedChartMarks c bound z.2} ∩ E
  have hB : MeasurableSet B := (hb.preimage measurable_snd).inter hE
  have h1 : goodLaw c bound P {k} = ((pairLaw P).prod mosaicMarkLaw) B := by
    rw [goodLaw, Measure.map_apply (key_measurable c) (measurableSet_singleton k),
      Measure.restrict_apply hk]
    congr 1
    ext z
    exact ⟨fun h => ⟨h.2.1.1, ⟨h.2.1.2, h.2.2⟩, h.1⟩, fun h => ⟨h.2.2, ⟨h.1, h.2.1.1⟩, h.2.1.2⟩⟩
  rw [h1, Measure.prod_apply_symm hB, ← lintegral_indicator hcell]
  refine lintegral_congr fun m => ?_
  by_cases hm : m ∈ P1300.markCell P1300.At.now c bound P k
  · rw [indicator_of_mem hm]
    congr 1
    ext x
    exact ⟨fun h => h.2, fun h => ⟨hm.1, h⟩⟩
  · rw [indicator_of_notMem hm]
    by_cases h : boundedChartMarks c bound m
    · have h0 : pairLaw P (P1300.mapsAt P1300.At.now c P k m) = 0 := by
        by_contra hn; exact hm ⟨h, hn⟩
      exact measure_mono_null (fun x hx => hx.2) h0
    · rw [show (fun x => (x, m)) ⁻¹' B = ∅ from eq_empty_of_forall_notMem fun x hx => h hx.1,
        measure_empty]

theorem weight_nonneg (hP : 1 < P) (k : RawChartKey c) : 0 ≤ weight c P k := by
  have := P1300.peelingTime_pos hP
  have : 0 < P := by linarith
  unfold weight keyBias P1300.keyWeight P1300.keyScale
  have := (std_pos (keyPair c P k).2).le
  positivity

/-- The weights of the two stages of the reference multiply to the weight of the key. -/
theorem weight_eq (hP : 1 < P) (k : RawChartKey c) :
    (∏ b, (headBias (compiledLayout c b) (k.1 b).1.1).toReal * P1300.blockWeight P1300.At.now c b P (k.1 b)) *
      (std (keyPair c P k).2 * P1300.nuisanceWeight P1300.At.now c P k.2) = weight c P k := by
  rw [weight, ← P1300.keyWeight_eq P1300.At.now c hP, Finset.prod_mul_distrib, keyBias]
  ring

end Exact
end CriticalFK.P1402
