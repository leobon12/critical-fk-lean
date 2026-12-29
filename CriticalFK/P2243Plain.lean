import CriticalFK.P2243Text
import CriticalFK.P1404Resample
import CriticalFK.P1404Slice

/-! P2243, Way B: `P1404.slice` for the OLD text of the tapes (`plainSeeds`), together with an event of the map alone. Nothing here depends on the text of `I01.actualBlockSeeds`. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2243
open I01 P562 P564 P1404

variable {c : FiniteChartCode}

/-- The old tapes of a chart. -/
def plainTapes (c : FiniteChartCode) (P : ℝ) (z : PalmSample × MosaicMarks) : Fin c.blocks → BlockSeeds := fun b => plainSeeds c b z.1 P z.2

theorem plain_eq (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    plainTapes c P (x,m) = reindexedTape c (P1118.listIndex c (P1118.listsOf c x P m)) (palmTape x) :=
  P1118.listsOf_seeds c x P m

/-- **`P1404.slice` for the old text, together with an event H which does not read the seeds.** -/
theorem plain_slice (hc : c.Separable) (hs : Stable c) {P : ℝ} (hP : 0 < P) (m : MosaicMarks) (K : Set (RawChartKey c)) {H : Set PalmSample} (mH : MeasurableSet H)
    (hH : ∀ x (u : Seeds), x ∈ H → P1302.setTape x u ∈ H)
    {S : Set (Fin c.blocks → BlockSeeds)} (hS : MeasurableSet S) :
    pairLaw P {x | ((Good c P x m ∧ rawChartKey c x P m ∈ K) ∧ x ∈ H) ∧ plainTapes c P (x,m) ∈ S} =
      pairLaw P {x | (Good c P x m ∧ rawChartKey c x P m ∈ K) ∧ x ∈ H} * (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw) S := by
  have : MeasurableSingletonClass (BlockAtoms c) := Pi.instMeasurableSingletonClass
  have : MeasurableSingletonClass (RawChartKey c) := Prod.instMeasurableSingletonClass
  let E : P1118.DiskLists c → Set PalmSample := fun l =>
    {x | ((Good c P x m ∧ rawChartKey c x P m ∈ K) ∧ x ∈ H) ∧ P1118.listsOf c x P m = l}
  have hj : Measurable fun x : PalmSample => (x,m) := measurable_id.prodMk measurable_const
  have hK : MeasurableSet {x | (Good c P x m ∧ rawChartKey c x P m ∈ K) ∧ x ∈ H} :=
    (((measurableSet_setOfPred.2 ((good_measurable c P).comp hj))).inter
      (((rawChartKey_measurable c P).comp hj) (Set.to_countable K).measurableSet)).inter mH
  have hE : ∀ l, MeasurableSet (E l) := fun l =>
    hK.inter (measurableSet_setOfPred.2 ((lists_measurable c P l).comp hj))
  have hd : Pairwise (Function.onFun Disjoint E) := fun l l' h =>
    Set.disjoint_left.2 fun x hx hx' => h (hx.2.symm.trans hx'.2)
  have h1 : ∀ l, pairLaw P (E l ∩ {x | plainTapes c P (x,m) ∈ S}) =
      pairLaw P (E l) * (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw) S := by
    intro l
    rcases (E l).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
    · rw [he]; simp
    have hf : Function.Injective (P1118.listIndex c l) :=
      hx₀.2 ▸ P1118.listsOf_injective hc hc.2.2.1.2 hx₀.1.1.1.1
    rw [← exact_one c hf hP (E l) ?_ hS]
    · congr 1
      ext x
      refine and_congr_right fun hx => ?_
      have h := plain_eq c x P m
      rw [hx.2] at h
      exact iff_of_eq (congrArg (· ∈ S) h)
    · rintro x hx u hu
      obtain ⟨g1, g2, g3⟩ := hs x P m hx.1.1.1 u (by rw [hx.2]; exact hu)
      exact ⟨⟨⟨g1, g2 ▸ hx.1.1.2⟩, hH x u hx.1.2⟩, g3.trans hx.2⟩
  have hU : {x | (Good c P x m ∧ rawChartKey c x P m ∈ K) ∧ x ∈ H} = ⋃ l, E l := by
    ext x; simp [E]
  have hm : ∀ l, NullMeasurableSet (E l ∩ {x | plainTapes c P (x,m) ∈ S}) (pairLaw P) := by
    intro l
    refine MeasurableSet.nullMeasurableSet ?_
    have : E l ∩ {x | plainTapes c P (x,m) ∈ S} =
        E l ∩ {x | reindexedTape c (P1118.listIndex c l) (palmTape x) ∈ S} := by
      ext x
      refine and_congr_right fun hx => ?_
      have h := plain_eq c x P m
      rw [hx.2] at h
      exact iff_of_eq (congrArg (· ∈ S) h)
    rw [this]
    exact (hE l).inter (((reindexedTape_measurable c _).comp palmTape_measurable) hS)
  have h2 : {x | ((Good c P x m ∧ rawChartKey c x P m ∈ K) ∧ x ∈ H) ∧ plainTapes c P (x,m) ∈ S} =
      ⋃ l, E l ∩ {x | plainTapes c P (x,m) ∈ S} := by
    rw [← iUnion_inter, ← hU]; rfl
  rw [h2, hU, measure_iUnion hd hE, measure_iUnion₀ (fun l l' h =>
    ((hd h).mono inter_subset_left inter_subset_left).aedisjoint) hm, ← ENNReal.tsum_mul_right]
  exact tsum_congr h1

end CriticalFK.P2243
