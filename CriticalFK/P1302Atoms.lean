import CriticalFK.P1302Tape
import CriticalFK.P1302Borel
import CriticalFK.P505

/-! P1302: mass of one raw key together with the private tapes, by Fubini in the marks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P1302
open I01 P562

/-- The private tapes of all blocks, before the head of the central ring is shown (`P2243.plainSeeds`). For the tapes of `I01` see `P1302Final`. -/
def allSeeds (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    Fin c.blocks → BlockSeeds := fun b => P2243.plainSeeds c b x P m

abbrev allSeedsLaw (c : FiniteChartCode) : Measure (Fin c.blocks → BlockSeeds) :=
  Measure.pi fun _ : Fin c.blocks => blockSeedsLaw

/-- Good charts: right marks, right pieces, and in the tube number K. -/
def goodSet (c : FiniteChartCode) (bound : ℕ) (K P : ℝ) : Set (PalmSample × MosaicMarks) :=
  {z | boundedChartMarks c bound z.2 ∧ c.Realized z.1 P z.2 ∧ Proper c z.1 P z.2 ∧
    InBounds c K P z.1 z.2}

theorem goodSet_measurable (c : FiniteChartCode) (bound : ℕ) (K P : ℝ) :
    MeasurableSet (goodSet c bound K P) :=
  measurableSet_setOfPred.2 (((P1115.bounded_measurable c bound).comp measurable_snd).and
    ((P1115.realized_measurable c P).and ((proper_measurable c P).and
      (inBounds_measurable c K P))))

/-- Marks which carry some good chart with places s. -/
def markCell (c : FiniteChartCode) (bound : ℕ) (K P : ℝ) (s : List (ℕ × ℕ)) : Set MosaicMarks :=
  {m | boundedChartMarks c bound m ∧ MarksSeparate (mosaicRequests c.key.requests) m ∧
    ∃ x, c.Realized x P m ∧ InBounds c K P x m ∧ places c x P m = s}

instance markLaw_sfinite : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance

/-- One key and one list of retained disks: the tapes are fresh. -/
theorem hits_seeds {c : FiniteChartCode} (hc : c.Separable) (ht : P1118.TerminalsOnce c)
    (K P : ℝ) (m : MosaicMarks) (k : RawChartKey c) (l : P1118.DiskLists c) (s : List (ℕ × ℕ))
    (S : Set (Fin c.blocks → BlockSeeds)) (hS : MeasurableSet S) :
    pairLaw P {x | Hits c K P m k l s x ∧ allSeeds c x P m ∈ S} ≤
      pairLaw P (Shadow c K P m k l s) * allSeedsLaw c S := by
  by_cases hn : ∃ x, Hits c K P m k l s x
  swap
  · have : {x | Hits c K P m k l s x ∧ allSeeds c x P m ∈ S} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hn ⟨x,hx.1⟩
    rw [this, measure_empty]
    exact zero_le
  obtain ⟨x₀, hx₀⟩ := hn
  have hf : Function.Injective (P1118.listIndex c l) :=
    hx₀.2.2.2.2.1 ▸ P1118.listsOf_injective hc ht hx₀.1
  let cu : (TapeIndex c → ℝ) → Fin c.blocks → BlockSeeds := fun w b i q => w (b,i,q)
  have hcu : Measurable cu := by unfold cu; fun_prop
  have hlaw : (Measure.infinitePi fun _ : TapeIndex c => seedLaw) (cu ⁻¹' S) = allSeedsLaw c S := by
    have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : SeedKey => seedLaw) hf
    have h2 := reindexedTape_law c _ hf
    rw [allSeedsLaw, ← h2, ← h1, seedsLaw, Measure.map_apply (by fun_prop) (hcu hS),
      Measure.map_apply (reindexedTape_measurable c _) hS]
    rfl
  have h := fresh (P1118.listIndex c l) hf P {x | Hits c K P m k l s x} (cu ⁻¹' S) (hcu hS)
  rw [hlaw] at h
  refine le_trans (measure_mono ?_) h
  rintro x ⟨hx, hs⟩
  refine ⟨hx, ?_⟩
  have e := P1118.listsOf_seeds c x P m
  rw [hx.2.2.2.2.1] at e
  change reindexedTape c (P1118.listIndex c l) (palmTape x) ∈ S
  rw [← e]
  exact hs

theorem allSeeds_measurable (c : FiniteChartCode) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => allSeeds c z.1 P z.2 :=
  measurable_pi_iff.2 fun b => P564.plain_measurable c b P

/-- Mass of one key, from the peeling bound at fixed marks and from the mark cells. The places of
the cuts are summed over, so no statement says that the key determines them. -/
theorem atom_le {c : FiniteChartCode} (hc : c.Separable) (ht : P1118.TerminalsOnce c)
    (bound : ℕ) {K P : ℝ} (hP : 0 < P) (k : RawChartKey c) {w a₂ a₃ v : ℝ≥0∞}
    (h2 : ∑' s, ⨆ m : {m // MarksSeparate (mosaicRequests c.key.requests) m},
      ∑' l, pairLaw P (Shadow c K P m.1 k l s) ≤ a₂ * (w * envelope c P k))
    (h3 : ∀ s, mosaicMarkLaw (markCell c bound K P s) ≤ v) (hv : v * w ≤ a₃)
    (S : Set (Fin c.blocks → BlockSeeds)) (hS : MeasurableSet S) :
    ((pairLaw P).prod mosaicMarkLaw) (goodSet c bound K P ∩
      {z | rawChartKey c z.1 P z.2 = k ∧ allSeeds c z.1 P z.2 ∈ S}) ≤
        a₂ * a₃ * envelope c P k * allSeedsLaw c S := by
  have : IsProbabilityMeasure (pairLaw P) := P659.pairLaw_probability P505.ring_law hP
  have hseeds : Measurable fun z : PalmSample × MosaicMarks => allSeeds c z.1 P z.2 := allSeeds_measurable c P
  have hm : MeasurableSet (goodSet c bound K P ∩
      {z | rawChartKey c z.1 P z.2 = k ∧ allSeeds c z.1 P z.2 ∈ S}) :=
    (goodSet_measurable c bound K P).inter
      ((P564.rawChartKey_measurable c P (measurableSet_singleton k)).inter (hseeds hS))
  rw [Measure.prod_apply_symm hm]
  set H := fun s => toMeasurable mosaicMarkLaw (markCell c bound K P s)
  have hH : ∀ s, MeasurableSet (H s) := fun s => measurableSet_toMeasurable _ _
  set A : List (ℕ × ℕ) → ℝ≥0∞ := fun s =>
    ⨆ m : {m // MarksSeparate (mosaicRequests c.key.requests) m},
      ∑' l, pairLaw P (Shadow c K P m.1 k l s) with hA
  have hle : ∀ m, pairLaw P ((fun x => (x,m)) ⁻¹' (goodSet c bound K P ∩
      {z | rawChartKey c z.1 P z.2 = k ∧ allSeeds c z.1 P z.2 ∈ S})) ≤
      ∑' s, (H s).indicator (fun _ => A s * allSeedsLaw c S) m := by
    intro m
    refine (measure_mono (t := ⋃ s, {x | (x,m) ∈ goodSet c bound K P ∧ rawChartKey c x P m = k ∧
      allSeeds c x P m ∈ S ∧ places c x P m = s}) ?_).trans ((measure_iUnion_le _).trans
        (ENNReal.tsum_le_tsum fun s => ?_))
    · rintro x ⟨h1, h2, h3⟩
      exact mem_iUnion.mpr ⟨_, h1, h2, h3, rfl⟩
    by_cases hmH : m ∈ H s
    · rw [indicator_of_mem hmH]
      by_cases hsep : MarksSeparate (mosaicRequests c.key.requests) m
      · calc _ ≤ pairLaw P (⋃ l, {x | Hits c K P m k l s x ∧ allSeeds c x P m ∈ S}) := by
              refine measure_mono ?_
              rintro x ⟨⟨-, h1, h2, h3⟩, h4, h5, h6⟩
              exact mem_iUnion.mpr ⟨_, ⟨h1, h2, h3, h4, rfl, h6⟩, h5⟩
          _ ≤ ∑' l, pairLaw P {x | Hits c K P m k l s x ∧ allSeeds c x P m ∈ S} :=
              measure_iUnion_le _
          _ ≤ ∑' l, pairLaw P (Shadow c K P m k l s) * allSeedsLaw c S :=
              ENNReal.tsum_le_tsum fun l => hits_seeds hc ht K P m k l s S hS
          _ ≤ _ := by
              rw [ENNReal.tsum_mul_right]
              gcongr
              exact le_iSup (fun m : {m // MarksSeparate (mosaicRequests c.key.requests) m} =>
                ∑' l, pairLaw P (Shadow c K P m.1 k l s)) ⟨m, hsep⟩
      · refine le_of_eq_of_le ?_ zero_le
        convert measure_empty (μ := pairLaw P)
        refine eq_empty_of_forall_notMem ?_
        rintro x ⟨⟨-, -, h2, -⟩, -⟩
        exact hsep h2.1
    · rw [indicator_of_notMem hmH]
      refine le_of_eq ?_
      convert measure_empty (μ := pairLaw P)
      refine eq_empty_of_forall_notMem ?_
      rintro x ⟨⟨h1, h2, h3, h4⟩, -, -, h5⟩
      exact hmH (subset_toMeasurable _ _ ⟨h1, h3.1, x, h2, h4, h5⟩)
  calc _ ≤ _ := lintegral_mono hle
    _ = ∑' s, A s * allSeedsLaw c S * mosaicMarkLaw (markCell c bound K P s) := by
        rw [lintegral_tsum fun s => (measurable_const.indicator (hH s)).aemeasurable]
        refine tsum_congr fun s => ?_
        rw [lintegral_indicator_const (hH s), measure_toMeasurable]
    _ ≤ ∑' s, A s * (allSeedsLaw c S * v) := ENNReal.tsum_le_tsum fun s => by
        rw [mul_assoc]; gcongr; exact h3 s
    _ = (∑' s, A s) * (allSeedsLaw c S * v) := ENNReal.tsum_mul_right
    _ ≤ a₂ * (w * envelope c P k) * (allSeedsLaw c S * v) := by gcongr
    _ = a₂ * (v * w) * envelope c P k * allSeedsLaw c S := by ring
    _ ≤ _ := by gcongr

end CriticalFK.P1302
