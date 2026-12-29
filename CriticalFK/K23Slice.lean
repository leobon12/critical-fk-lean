import CriticalFK.P2118Law
import CriticalFK.P2243Fresh

/-! K23: the private tapes which show the head of the central ring, for `P2118`. This file: the law of the OLD tapes given raw key, header, fillings of the entries and the head. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.K23
open I01 P1404 P562 P564 P1191 P2118 P2243

-- another file, imported indirectly, has a second instance on `Option ℕ`; the statement of `P1191` uses the first one
attribute [-instance] CriticalFK.P165.instMeasurableSpaceOptionNat_criticalFK

variable {c : FiniteChartCode} {I : Finset ℕ} {P : ℝ}

/-- Raw key, header and the fillings of the entries (not their disks, which name the map). -/
abbrev Heard (c : FiniteChartCode) (I : Finset ℕ) := RawChartKey c × (Header × (I → S08.Filling))

/-- `Heard`, from what `P2118` conditions on. -/
def forget (y : Known c I) : Heard c I := (y.1, (y.2.1, fun i => codeFilling (y.2.2 i)))

def heard (c : FiniteChartCode) (I : Finset ℕ) (P : ℝ) (z : PalmSample × MosaicMarks) : Heard c I := forget (known c I P z)

theorem forget_measurable : Measurable (forget (c := c) (I := I)) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk (measurable_pi_iff.2 fun i => (measurable_of_countable codeFilling).comp
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))

theorem heard_measurable (hcb : ChartCutBorel) : Measurable (heard c I P) := forget_measurable.comp (known_measurable hcb)

/-- The tapes of the entries. -/
def entryTapes (c : FiniteChartCode) (I : Finset ℕ) (P : ℝ) (z : PalmSample × MosaicMarks) : I → Seeds := (split c I (seedsOf c I P z)).2

theorem split_seeds (z : PalmSample × MosaicMarks) : split c I (seedsOf c I P z) = (plainTapes c P z, entryTapes c I P z) :=
  Prod.ext (plain_eq c z.1 P z.2).symm rfl

/-- `P2118.slice_all` together with an event H which does not read the seeds. -/
theorem slice_head (hcb : ChartCutBorel) (hc : c.Separable) (hP : 0 < P) (m : MosaicMarks) {K : Set (Known c I)} (hK : MeasurableSet K)
    {H : Set PalmSample} (mH : MeasurableSet H) (hH : ∀ x (u : Seeds), x ∈ H → P1302.setTape x u ∈ H) {S : Set (Index c I → ℝ)} (hS : MeasurableSet S) :
    pairLaw P {x | ((Good c P x m ∧ known c I P (x,m) ∈ K) ∧ x ∈ H) ∧ seedsOf c I P (x,m) ∈ S} =
      pairLaw P {x | (Good c P x m ∧ known c I P (x,m) ∈ K) ∧ x ∈ H} * (Measure.infinitePi fun _ : Index c I => seedLaw) S := by
  have hj : Measurable fun x : PalmSample => (x,m) := measurable_id.prodMk measurable_const
  let E : P1118.DiskLists c × (I → DiskCode) → Set PalmSample := fun y =>
    {x | ((Good c P x m ∧ known c I P (x,m) ∈ K) ∧ x ∈ H) ∧ P1118.listsOf c x P m = y.1 ∧ codes c I P (x,m) = y.2}
  have hK' : MeasurableSet {x | (Good c P x m ∧ known c I P (x,m) ∈ K) ∧ x ∈ H} :=
    ((measurableSet_setOfPred.2 ((good_measurable c P).comp hj)).inter (((known_measurable hcb).comp hj) hK)).inter mH
  have hE : ∀ y, MeasurableSet (E y) := fun y =>
    hK'.inter ((measurableSet_setOfPred.2 ((lists_measurable c P y.1).comp hj)).inter
      ((codes_measurable.comp hj) (measurableSet_singleton y.2)))
  have hd : Pairwise (Function.onFun Disjoint E) := fun y y' h =>
    Set.disjoint_left.2 fun x hx hx' => h (Prod.ext (hx.2.1.symm.trans hx'.2.1) (hx.2.2.symm.trans hx'.2.2))
  have hread : ∀ y, E y ∩ {x | seedsOf c I P (x,m) ∈ S} = E y ∩ {x | (fun a => palmTape x (joint c I y.1 y.2 a)) ∈ S} := by
    intro y
    ext x
    refine and_congr_right fun hx => ?_
    unfold seedsOf
    simp only [mem_ofPred_eq, hx.2.1, hx.2.2]
  have h1 : ∀ y, pairLaw P (E y ∩ {x | seedsOf c I P (x,m) ∈ S}) =
      pairLaw P (E y) * (Measure.infinitePi fun _ : Index c I => seedLaw) S := by
    intro y
    rw [hread]
    rcases (E y).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
    · rw [he]; simp
    have hf : Function.Injective (joint c I y.1 y.2) := by
      rw [← hx₀.2.1, ← hx₀.2.2]; exact joint_injective hc hx₀.1.1.1.1
    refine exact_gen hf hP (E y) ?_ hS
    rintro x hx u hu
    have h := stable_all c I x P m hx.1.1.1 u (by rw [← hx.2.1, ← hx.2.2] at hu; exact hu)
    have hco : codes c I P (P1302.setTape x u, m) = codes c I P (x,m) := funext fun i => h.codes i
    refine ⟨⟨⟨h.good, ?_⟩, hH x u hx.1.2⟩, h.lists.trans hx.2.1, hco.trans hx.2.2⟩
    have : known c I P (P1302.setTape x u, m) = known c I P (x,m) := Prod.ext h.key (Prod.ext h.head hco)
    change known c I P (P1302.setTape x u, m) ∈ K
    rw [this]; exact hx.1.1.2
  have hU : {x | (Good c P x m ∧ known c I P (x,m) ∈ K) ∧ x ∈ H} = ⋃ y, E y := by
    ext x; simp [E]
  have hT : MeasurableSet {x | seedsOf c I P (x,m) ∈ S} := (seedsOf_measurable.comp hj) hS
  have h2 : {x | ((Good c P x m ∧ known c I P (x,m) ∈ K) ∧ x ∈ H) ∧ seedsOf c I P (x,m) ∈ S} = ⋃ y, E y ∩ {x | seedsOf c I P (x,m) ∈ S} := by
    rw [← iUnion_inter, ← hU]; rfl
  rw [h2, hU, measure_iUnion hd hE, measure_iUnion (fun y y' h => (hd h).mono inter_subset_left inter_subset_left)
    (fun y => (hE y).inter hT), ← ENNReal.tsum_mul_right]
  exact tsum_congr h1

/-- Law of all private tapes. -/
abbrev allLaw (c : FiniteChartCode) (I : Finset ℕ) : Measure ((Fin c.blocks → BlockSeeds) × (I → Seeds)) := (blockTapesLaw c).prod (entryTapesLaw I)

/-- The same for block tapes and entry tapes, given only what is heard. -/
theorem plain_head (hcb : ChartCutBorel) (hc : c.Separable) (hP : 0 < P) (m : MosaicMarks) {K : Set (Heard c I)} (hK : MeasurableSet K)
    {H : Set PalmSample} (mH : MeasurableSet H) (hH : ∀ x (u : Seeds), x ∈ H → P1302.setTape x u ∈ H)
    {S : Set ((Fin c.blocks → BlockSeeds) × (I → Seeds))} (hS : MeasurableSet S) :
    pairLaw P {x | ((Good c P x m ∧ heard c I P (x,m) ∈ K) ∧ x ∈ H) ∧ (plainTapes c P (x,m), entryTapes c I P (x,m)) ∈ S} =
      pairLaw P {x | (Good c P x m ∧ heard c I P (x,m) ∈ K) ∧ x ∈ H} * allLaw c I S := by
  have h := slice_head hcb hc hP m (forget_measurable hK) mH hH (split_measurable c I hS)
  rw [← Measure.map_apply (split_measurable c I) hS, split_law] at h
  simp only [← split_seeds]
  exact h

end CriticalFK.K23
