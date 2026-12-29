import CriticalFK.K23Fixed
import CriticalFK.P1191Averages

/-! K23: under the conditional law given the raw key the NEW tapes and the tapes of the entries have exactly their product law, independent of header and fillings of the entries.
The analogue of `P2118.known_law` and `P2118.integrals_eq` for `P2243.shownTapes`; nothing here depends on the text of `I01.actualBlockSeeds`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.K23
open I01 P1404 P562 P564 P1191 P2118 P2243

attribute [-instance] CriticalFK.P165.instMeasurableSpaceOptionNat_criticalFK

variable {c : FiniteChartCode} {I : Finset ℕ} {P : ℝ}

theorem entryTapes_measurable : Measurable (entryTapes c I P) := measurable_snd.comp ((split_measurable c I).comp seedsOf_measurable)

theorem plainTapes_measurable : Measurable (plainTapes c P) := by
  have h : plainTapes c P = fun z => (split c ∅ (seedsOf c ∅ P z)).1 := funext fun z => (congrArg Prod.fst (split_seeds (I := ∅) z)).symm
  rw [h]
  exact measurable_fst.comp ((split_measurable c ∅).comp seedsOf_measurable)

theorem shift_measurable {X : Type*} [MeasurableSpace X] {a r : X → ℕ} {v : X → ℝ} (ha : Measurable a) (hr : Measurable r) (hv : Measurable v) :
    Measurable fun x => shift (a x) (r x) (v x) := by
  have h1 : Measurable fun x => ((min (a x) (r x) : ℕ) : ℝ) := (measurable_of_countable fun y : ℕ × ℕ => ((min y.1 y.2 : ℕ) : ℝ)).comp (ha.prodMk hr)
  have h2 : Measurable fun x => (r x : ℝ) + 1 := (measurable_of_countable fun y : ℕ => (y : ℝ) + 1).comp hr
  exact (h1.add hv).div h2

theorem read_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y] {f : X → Y} (hf : Measurable f) (g : Y → ℕ) :
    Measurable fun x => g (f x) := (measurable_of_countable g).comp hf

theorem shownTapes_measurable : Measurable (shownTapes c P) := by
  refine measurable_pi_iff.2 fun b => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun q => ?_
  have h0 : Measurable fun z : PalmSample × MosaicMarks => plainSeeds c b z.1 P z.2 i q :=
    (measurable_pi_apply q).comp ((measurable_pi_apply i).comp ((measurable_pi_apply b).comp plainTapes_measurable))
  cases hn : headSlot c b with
  | none =>
    have e : (fun z : PalmSample × MosaicMarks => shownTapes c P z b i q) = fun z => plainSeeds c b z.1 P z.2 i q := funext fun z => by
      unfold shownTapes; rw [shown_none hn]
    rw [e]; exact h0
  | some n =>
    have hA : Measurable fun z : PalmSample × MosaicMarks => actualBlockAtom c b z.1 P z.2 :=
      (measurable_pi_apply b).comp (measurable_fst.comp (rawChartKey_measurable c P))
    have hr : Measurable fun z : PalmSample × MosaicMarks => firstRun (actualBlockAtom c b z.1 P z.2) n := read_measurable hA fun A => firstRun A n
    have hl : Measurable fun z : PalmSample × MosaicMarks => (blockDisks (actualBlockAtom c b z.1 P z.2)).length := read_measurable hA fun A => (blockDisks A).length
    have hf := shift_measurable (head_measurable.comp measurable_fst) hr h0
    have hd : Measurable fun z : PalmSample × MosaicMarks => shownTapes c P z b i q := by
      by_cases hq : q = showKey
      · have hi : Measurable fun z : PalmSample × MosaicMarks => if i = (blockDisks (actualBlockAtom c b z.1 P z.2)).length then
            shift (panelHead z.1) (firstRun (actualBlockAtom c b z.1 P z.2) n) (plainSeeds c b z.1 P z.2 i q) else plainSeeds c b z.1 P z.2 i q :=
          Measurable.ite (measurableSet_eq_fun measurable_const hl) hf h0
        refine (congrArg Measurable (funext fun z => ?_)).mp hi
        refine Eq.trans ?_ (shown_some (x := z.1) (P := P) (m := z.2) hn i q).symm
        simp only [hq, and_true]
      · refine (congrArg Measurable (funext fun z => ?_)).mp h0
        exact ((shown_some (x := z.1) (P := P) (m := z.2) hn i q).trans (ite_eq_right fun h => hq h.2)).symm
    exact hd

/-- All new private tapes. -/
def newTapes (c : FiniteChartCode) (I : Finset ℕ) (P : ℝ) (z : PalmSample × MosaicMarks) : (Fin c.blocks → BlockSeeds) × (I → Seeds) := (shownTapes c P z, entryTapes c I P z)

theorem newTapes_measurable : Measurable (newTapes c I P) := shownTapes_measurable.prodMk entryTapes_measurable

/-- For the marked map and the marks together, on any set of marks. -/
theorem shown_rect (hcb : ChartCutBorel) (hc : c.Separable) (hP : 0 < P) {B : Set MosaicMarks} (hB : MeasurableSet B)
    {K : Set (Heard c I)} (hK : MeasurableSet K) {S : Set ((Fin c.blocks → BlockSeeds) × (I → Seeds))} (hS : MeasurableSet S) :
    ((pairLaw P).prod mosaicMarkLaw) {z | (z.2 ∈ B ∧ Good c P z.1 z.2 ∧ heard c I P z ∈ K) ∧ newTapes c I P z ∈ S} =
      ((pairLaw P).prod mosaicMarkLaw) {z | z.2 ∈ B ∧ Good c P z.1 z.2 ∧ heard c I P z ∈ K} * allLaw c I S := by
  have : IsProbabilityMeasure (pairLaw P) := P659.pairLaw_probability P505.ring_law hP
  have : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hA : MeasurableSet {z : PalmSample × MosaicMarks | z.2 ∈ B ∧ Good c P z.1 z.2 ∧ heard c I P z ∈ K} :=
    (measurable_snd hB).inter ((measurableSet_setOfPred.2 (good_measurable c P)).inter ((heard_measurable hcb) hK))
  have hA' : MeasurableSet {z : PalmSample × MosaicMarks | (z.2 ∈ B ∧ Good c P z.1 z.2 ∧ heard c I P z ∈ K) ∧ newTapes c I P z ∈ S} :=
    hA.inter (newTapes_measurable hS)
  rw [Measure.prod_apply_symm hA', Measure.prod_apply_symm hA, ← lintegral_mul_const _ (measurable_measure_prodMk_right hA)]
  refine lintegral_congr fun m => ?_
  by_cases hm : m ∈ B
  · simpa [hm, newTapes] using shown_all hcb hc hP m hK hS
  · simp [hm]

section size
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {bound j : ℕ}

/-- The marked map number j with its marks. -/
def place (p : PrimaryData Ω) (j : ℕ) (z : Ω × MosaicMarks) : PalmSample × MosaicMarks := (p.finite j z.1, z.2)

theorem place_measurable (hf : Measurable (p.finite j)) : Measurable (place p j) := (hf.comp measurable_fst).prodMk measurable_snd

/-- **Under the conditional law the new private tapes are independent of key, header and fillings.** -/
theorem heard_law [IsProbabilityMeasure p.law] (hcb : ChartCutBorel) (hc : c.Separable) (hP : 0 < p.scale j) (hf : Measurable (p.finite j))
    (hl : p.law.map (p.finite j) = pairLaw (p.scale j)) {k : RawChartKey c} (hG : ∀ᵐ z ∂givenKey p c bound j k, z ∈ goodSet p c j) :
    (givenKey p c bound j k).map (fun z => (heard c I (p.scale j) (place p j z), newTapes c I (p.scale j) (place p j z))) =
      ((givenKey p c bound j k).map fun z => heard c I (p.scale j) (place p j z)).prod (allLaw c I) := by
  have : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have : IsFiniteMeasure (finiteChartMeasure p c bound j) := chart_finite
  have : MeasurableSingletonClass (BlockAtoms c) := Pi.instMeasurableSingletonClass
  have : MeasurableSingletonClass (RawChartKey c) := Prod.instMeasurableSingletonClass
  have : IsFiniteMeasure (givenKey p c bound j k) := by unfold givenKey; infer_instance
  have := blockTapesLaw_probability c
  have := entryLaw_prob I
  have mk : Measurable fun z => heard c I (p.scale j) (place p j z) := (heard_measurable hcb).comp (place_measurable hf)
  have ms : Measurable fun z => newTapes c I (p.scale j) (place p j z) := newTapes_measurable.comp (place_measurable hf)
  have hkey : MeasurableSet {z | finiteKey p c j z = k} := finiteKey_measurable hf (measurableSet_singleton k)
  have hB : MeasurableSet {m : MosaicMarks | boundedChartMarks c bound m} := measurableSet_setOfPred.2 (P1115.bounded_measurable c bound)
  have hgood := goodSet_measurable (c := c) hf
  have hlaw : (p.law.prod mosaicMarkLaw).map (place p j) = (pairLaw (p.scale j)).prod mosaicMarkLaw := by
    have h : place p j = Prod.map (p.finite j) id := rfl
    rw [h, ← hl, ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
  have good : ∀ T : Set (Ω × MosaicMarks), givenKey p c bound j k T = givenKey p c bound j k (T ∩ goodSet p c j) := fun T =>
    measure_congr (hG.mono fun z hz => propext ⟨fun h => ⟨h, hz⟩, fun h => h.1⟩)
  symm
  apply Measure.prod_eq
  intro K S hK hS
  rw [Measure.map_apply (mk.prodMk ms) (hK.prod hS), Measure.map_apply mk hK, good, good ((fun z => heard c I (p.scale j) (place p j z)) ⁻¹' K)]
  have hK' : MeasurableSet {y : Heard c I | y.1 = k ∧ y ∈ K} := (measurable_fst (measurableSet_singleton k)).inter hK
  have h := shown_rect (I := I) hcb hc hP hB hK' hS
  have m1 : MeasurableSet {z : PalmSample × MosaicMarks | z.2 ∈ {m | boundedChartMarks c bound m} ∧
      Good c (p.scale j) z.1 z.2 ∧ heard c I (p.scale j) z ∈ {y : Heard c I | y.1 = k ∧ y ∈ K}} :=
    (measurable_snd hB).inter ((measurableSet_setOfPred.2 (good_measurable c _)).inter ((heard_measurable hcb) hK'))
  have m2 : MeasurableSet {z : PalmSample × MosaicMarks | (z.2 ∈ {m | boundedChartMarks c bound m} ∧
      Good c (p.scale j) z.1 z.2 ∧ heard c I (p.scale j) z ∈ {y : Heard c I | y.1 = k ∧ y ∈ K}) ∧ newTapes c I (p.scale j) z ∈ S} :=
    m1.inter (newTapes_measurable hS)
  rw [← hlaw, Measure.map_apply (place_measurable hf) m1, Measure.map_apply (place_measurable hf) m2] at h
  unfold givenKey
  rw [cond_apply hkey, cond_apply hkey, mul_assoc]
  refine congrArg _ ?_
  rw [finiteChartMeasure, Measure.restrict_apply (hkey.inter (((mk.prodMk ms) (hK.prod hS)).inter hgood)),
    Measure.restrict_apply (hkey.inter ((mk hK).inter hgood))]
  convert h using 2
  · ext z
    constructor
    · rintro ⟨⟨h1, ⟨h2, h3⟩, h4⟩, h5⟩; exact ⟨⟨h5.1, h4, h1, h2⟩, h3⟩
    · rintro ⟨⟨h5, h4, h1, h2⟩, h3⟩; exact ⟨⟨h1, ⟨h2, h3⟩, h4⟩, h5, h4.1⟩
  · congr 1
    ext z
    constructor
    · rintro ⟨⟨h1, h2, h4⟩, h5⟩; exact ⟨h5.1, h4, h1, h2⟩
    · rintro ⟨h5, h4, h1, h2⟩; exact ⟨⟨h1, h2, h4⟩, h5, h4.1⟩

theorem heard_eq (z : Ω × MosaicMarks) :
    (heard c I (p.scale j) (place p j z)).2 = (headerAt p c j z, fun i : I => (tapeOfEntry p c j z i).1) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_)
  · change ((nuisanceEntry c (p.finite j z.1) (p.scale j) z.2 i).map (·.disk)).map (·.filling.1) = (nuisanceEntry c (p.finite j z.1) (p.scale j) z.2 i).map (·.disk.filling.1)
    rw [Option.map_map]; rfl
  · change codeFilling ⟨_, _, (nuisanceEntry c (p.finite j z.1) (p.scale j) z.2 i).map (·.disk)⟩ = (tapeOfEntry p c j z i).1
    simp only [tapeOfEntry, entryAt]
    cases nuisanceEntry c (p.finite j z.1) (p.scale j) z.2 i <;> rfl

theorem entry_eq (z : Ω × MosaicMarks) : entryTapes c I (p.scale j) (place p j z) = fun i : I => (tapeOfEntry p c j z i).2 := by
  funext i q
  change (p.finite j z.1).2.1.2 (entryKey c i ⟨_, _, (nuisanceEntry c (p.finite j z.1) (p.scale j) z.2 i).map (·.disk)⟩ q) = (tapeOfEntry p c j z i).2 q
  simp only [tapeOfEntry, entryAt]
  cases nuisanceEntry c (p.finite j z.1) (p.scale j) z.2 i with
  | none => rfl
  | some d =>
    simp only [entryKey, Option.map_some]
    cases joinedDisk d.disk.filling.2 with
    | none => rfl
    | some J => exact (P1118.seeds_index (p.finite j z.1).2.1 d.disk J q).symm

/-- **Exact resampling of the new tapes**: the two integrals agree. -/
theorem integrals_shown [IsProbabilityMeasure p.law] (hcb : ChartCutBorel) (hc : c.Separable) (hP : 0 < p.scale j) (hf : Measurable (p.finite j))
    (hl : p.law.map (p.finite j) = pairLaw (p.scale j)) {k : RawChartKey c} (hG : ∀ᵐ z ∂givenKey p c bound j k, z ∈ goodSet p c j)
    {Φ : (Fin c.blocks → BlockSeeds) × Header × (I → S08.Filling × Seeds) → ℝ} (hΦ : Measurable Φ) {B : ℝ} (hB : ∀ e, |Φ e| ≤ B) :
    ∫ z, Φ (shownTapes c (p.scale j) (p.finite j z.1, z.2), headerAt p c j z, fun i => tapeOfEntry p c j z i) ∂givenKey p c bound j k =
      ∫ z, tapeMean c I Φ (headerAt p c j z, fun i => (tapeOfEntry p c j z i).1) ∂givenKey p c bound j k := by
  have := blockTapesLaw_probability c
  have := entryLaw_prob I
  have : IsFiniteMeasure (finiteChartMeasure p c bound j) := by
    have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
    exact chart_finite
  have : IsFiniteMeasure (givenKey p c bound j k) := by unfold givenKey; infer_instance
  let F : Heard c I × ((Fin c.blocks → BlockSeeds) × (I → Seeds)) → ℝ := fun e => Φ (e.2.1, e.1.2.1, fun i => (e.1.2.2 i, e.2.2 i))
  have mF : Measurable F := hΦ.comp (by fun_prop)
  have mk : Measurable fun z => heard c I (p.scale j) (place p j z) := (heard_measurable hcb).comp (place_measurable hf)
  have ms : Measurable fun z => newTapes c I (p.scale j) (place p j z) := newTapes_measurable.comp (place_measurable hf)
  have inner : ∀ y : Heard c I, ∫ v, F (y,v) ∂allLaw c I = tapeMean c I Φ y.2 := by
    intro y
    have mH : Measurable fun t : (Fin c.blocks → BlockSeeds) × (I → Seeds) => F (y, t) := mF.comp (measurable_const.prodMk measurable_id)
    rw [allLaw, integral_prod _ (Integrable.of_bound mH.aestronglyMeasurable B (.of_forall fun t => hB _))]
    rfl
  have left : ∀ z, Φ (shownTapes c (p.scale j) (p.finite j z.1, z.2), headerAt p c j z, fun i => tapeOfEntry p c j z i) =
      F (heard c I (p.scale j) (place p j z), newTapes c I (p.scale j) (place p j z)) := by
    intro z
    simp only [F, newTapes]
    rw [heard_eq, entry_eq]
    rfl
  have right : ∀ z, tapeMean c I Φ (headerAt p c j z, fun i => (tapeOfEntry p c j z i).1) =
      ∫ v, F (heard c I (p.scale j) (place p j z), v) ∂allLaw c I := by
    intro z
    rw [inner, heard_eq]
  simp only [left, right]
  rw [← integral_map (φ := fun z => (heard c I (p.scale j) (place p j z), newTapes c I (p.scale j) (place p j z)))
      (mk.prodMk ms).aemeasurable mF.aestronglyMeasurable, heard_law hcb hc hP hf hl hG,
    integral_prod _ (Integrable.of_bound mF.aestronglyMeasurable B (.of_forall fun t => hB _)),
    integral_map mk.aemeasurable mF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable]

end size
end CriticalFK.K23
#print axioms CriticalFK.K23.integrals_shown
