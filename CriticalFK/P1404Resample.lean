import CriticalFK.P1118
import CriticalFK.P1302Tape
import CriticalFK.P1302Borel
import CriticalFK.P564DiskCode

/-! P1404: if the seeds of the retained disks do not change the chart, its raw key and its retained disks, then for fixed marks the
private tapes are independent of the raw key, exactly. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1404
open I01 P562 P564

/-- A realized chart in which every sweep cuts off a disk of positive perimeter; the root flag is blue. -/
def Good (c : FiniteChartCode) (P : ℝ) (x : PalmSample) (m : MosaicMarks) : Prop :=
  c.Realized x P m ∧ P1302.LiveSweeps (finiteMosaicPieces x P c.key.requests m) ∧ x.2.2.2 = false

/-- The seeds of the retained disks are not read by the chart. -/
def Stable (c : FiniteChartCode) : Prop := ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), Good c P x m →
  ∀ u : Seeds, (∀ s ∉ range (P1118.listIndex c (P1118.listsOf c x P m)), u s = palmTape x s) →
    Good c P (P1302.setTape x u) m ∧ rawChartKey c (P1302.setTape x u) P m = rawChartKey c x P m ∧
      P1118.listsOf c (P1302.setTape x u) P m = P1118.listsOf c x P m

/-- The tapes before the head is shown (`P2243.plainSeeds`). -/
theorem seeds_eq (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    (fun b => P2243.plainSeeds c b x P m) =
      reindexedTape c (P1118.listIndex c (P1118.listsOf c x P m)) (palmTape x) :=
  P1118.listsOf_seeds c x P m

theorem good_measurable (c : FiniteChartCode) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => Good c P z.1 z.2 :=
  (P1115.realized_measurable c P).and ((P1302.live_measurable c P).and
    (((measurable_of_countable (fun b : Bool => b = false)).comp
      (P1302.caller_reader [] fun _ _ t _ => t.2)).comp measurable_fst))

theorem disk_congr {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {u v : Tape M} {c : FiniteChartCode}
    (h : tapeData M t c u = tapeData M t c v) (P : ℝ) (m : MosaicMarks) (b : Fin c.blocks) (i : ℕ) :
    actualBlockDiskRepaired c b (tapeAt M t v) P m i = actualBlockDiskRepaired c b (tapeAt M t u) P m i := by
  have hk := congrFun (congrArg Prod.fst (rawChartKey_congr h P m)) b
  change actualBlockAtom c b (tapeAt M t v) P m = actualBlockAtom c b (tapeAt M t u) P m at hk
  unfold actualBlockDiskRepaired
  rw [hk]
  split_ifs with h1
  · rfl
  unfold actualBlockDiskLegacy
  rw [hk]
  dsimp only
  split_ifs with h2
  · cases (compiledLayout c b).sweeps[(blockDiskAt (actualBlockAtom c b (tapeAt M t u) P m) i).2.2.1]? with
    | none => rfl
    | some s =>
      dsimp only [bind, Option.bind]
      rw [pieces_of_tapeData h, withSweep_conv]
      cases pieceWithSweep (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) s <;> rfl
  · cases (compiledLayout c b).terminals[(blockDiskAt (actualBlockAtom c b (tapeAt M t u) P m) i).2.2.1]? with
    | none => rfl
    | some s =>
      dsimp only [bind, Option.bind]
      rw [pieces_of_tapeData h, List.getElem?_map]
      cases hp : (finiteMosaicPieces (tapeAt M t u) P c.key.requests m)[s]? with
      | none => rfl
      | some p =>
        have hc := congrArg Prod.fst (data_of_tapeData h _ (request_mem hp))
        obtain ⟨q, a, b', z, w, l, i', j⟩ := p
        simp only [Option.map_some, MosaicPiece.terminalCell, conv, callerData] at hc ⊢
        rw [hc]

theorem lists_measurable (c : FiniteChartCode) (P : ℝ) (l : P1118.DiskLists c) :
    Measurable fun z : PalmSample × MosaicMarks => P1118.listsOf c z.1 P z.2 = l := by
  refine measurable_glue (f := fun x m => P1118.listsOf c x P m = l) (sampleCode_measurable c) (fun x => ?_) ?_
  · have : MeasurableSingletonClass (BlockAtoms c) := Pi.instMeasurableSingletonClass
    have : MeasurableSingletonClass (RawChartKey c) := Prod.instMeasurableSingletonClass
    apply marks_fibres _ ((P532.finiteMosaicPieces_measurable x P c.key.requests).prodMk (rawChartKey_marks c x P))
    intro m m' he
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have h3 : ∀ b, actualBlockAtom c b x P m = actualBlockAtom c b x P m' := fun b => congrFun (congrArg Prod.fst h2) b
    have h4 : ∀ b i, actualBlockDiskRepaired c b x P m i = actualBlockDiskRepaired c b x P m' i := fun b i => by
      simp only [actualBlockDiskRepaired, actualBlockDiskLegacy, h1, h3]
    simp only [P1118.listsOf, h3]
    simp only [funext (h4 _)]
  · rintro ⟨k,⟨⟨M,a⟩,u⟩,t⟩ ⟨k',⟨⟨M',a'⟩,u'⟩,t'⟩ h
    simp only [sampleCode, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    funext m
    have h1 := disk_congr (u := (a,u)) (v := (a',u')) h P m
    have h2 := rawChartKey_congr (u := (a,u)) (v := (a',u')) h P m
    refine congrArg (· = l) (Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (funext fun b => ?_)))))
    have h3 := congrFun (congrArg Prod.fst h2) b
    change actualBlockAtom c b (tapeAt M t (a',u')) P m = actualBlockAtom c b (tapeAt M t (a,u)) P m at h3
    change (List.range (blockDisks (actualBlockAtom c b (tapeAt M t (a,u)) P m)).length).map
      (actualBlockDiskRepaired c b (tapeAt M t (a,u)) P m) = (List.range (blockDisks (actualBlockAtom c b (tapeAt M t (a',u')) P m)).length).map
      (actualBlockDiskRepaired c b (tapeAt M t (a',u')) P m)
    rw [h3]
    exact List.map_congr_left fun i _ => (h1 b i).symm

end CriticalFK.P1404
