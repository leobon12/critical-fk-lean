import CriticalFK.P1115Congr
import CriticalFK.P564Tapes
import CriticalFK.P562Plan

/-! P1115: the finite key, the chart event and the kept tapes are Borel (gap 1 of P562). -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1115
open I01 P564

variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)}

theorem sourceOk_tape (a : S12.Address) :
    Measurable fun u : Seeds => sourceOk (tapeAt M t (ST1.cornerMarks _,u)) a := by
  have := P564.measurable_varying (B := Prop)
    (f := fun (u : Seeds) (o : Option (Cl (corner M))) => match o with
      | none => False
      | some c => 0 < sourceSeed u c.disk.key ∧ sourceSeed u c.disk.key < 1)
    (fun o => by
      cases o with
      | none => exact measurable_const
      | some c =>
        have hu : Measurable fun u : Seeds => sourceSeed u c.disk.key := measurable_pi_apply _
        exact (measurableSet_setOfPred.1 (measurableSet_lt measurable_const hu)).and
          (measurableSet_setOfPred.1 (measurableSet_lt hu measurable_const)))
    (mosaicCaller_measurable (corner M) t a)
  convert this using 1
  funext u
  unfold sourceOk
  cases mosaicCaller (tapeAt M t (ST1.cornerMarks _,u)) a <;> rfl

/-- The area marks are not read. -/
theorem sourceOk_marks (w : Tape M) (a : S12.Address) :
    sourceOk (tapeAt M t w) a = sourceOk (tapeAt M t (ST1.cornerMarks _,w.2)) a := by
  unfold sourceOk
  rw [mosaicCaller_marks (t := t) w (ST1.cornerMarks _,w.2) rfl a]
  cases mosaicCaller (tapeAt M t (ST1.cornerMarks _,w.2)) a <;> rfl

theorem sourceOk_measurable (a : S12.Address) : Measurable fun x : PalmSample => sourceOk x a := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  have hf : Measurable fun q : ST1.F (ST4.size k) × Seeds =>
      sourceOk (tapeAt q.1 t (ST1.cornerMarks _,q.2)) a :=
    measurable_from_prod_countable_right fun M => sourceOk_tape (M := M) (t := t) a
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 :=
    P191.measurable_sigma_out _ fun _ => measurable_const
  convert hf.comp ((hc.comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  exact sourceOk_marks (M := x.1.1) (t := t) (x.1.2,x.2) a

/-- One request for every prefix of a request address. -/
def prefixes (h : ℕ) : MosaicRequests :=
  (mosaicRequests h).flatMap fun q =>
    (List.range (q.address.length+1)).map fun i => .terminal (q.address.take i) .start

theorem mem_prefixes {h : ℕ} {q : MosaicRequest} (hq : q ∈ mosaicRequests h) {i : ℕ}
    (hi : i ≤ q.address.length) : .terminal (q.address.take i) .start ∈ prefixes h :=
  List.mem_flatMap.2 ⟨q,hq,List.mem_map.2 ⟨i,List.mem_range.2 (by omega),rfl⟩⟩

/-- An auxiliary chart code which only makes `sampleCode` read all prefixes. -/
def prefixChart (h : ℕ) : FiniteChartCode := ⟨⟨Encodable.encode (prefixes h),[]⟩,[],[],[],[]⟩

theorem prefixChart_requests (h : ℕ) : mosaicRequests (prefixChart h).key.requests = prefixes h := by
  simp [prefixChart, mosaicRequests]

/-- The countable reading of the marked map which decides admissibility. -/
def admissibleCode (h : ℕ) (x : PalmSample) :
    SampleCode (prefixChart h) × (Fin (mosaicRequests h).length → Prop) :=
  (sampleCode (prefixChart h) x, fun i => sourceOk x (mosaicRequests h)[i].address)

theorem admissibleCode_measurable (h : ℕ) : Measurable (admissibleCode h) :=
  (sampleCode_measurable _).prodMk (measurable_pi_iff.2 fun _ => sourceOk_measurable _)

theorem admissible_measurable (P : ℝ) (h : ℕ) :
    Measurable fun z : PalmSample × MosaicMarks => finiteMosaicAdmissible z.1 P h z.2 := by
  refine measurable_glue (f := fun x m => finiteMosaicAdmissible x P h m)
    (admissibleCode_measurable h) (fun x => P532.finiteMosaicAdmissible_measurable x P h) ?_
  rintro ⟨k,⟨⟨M,a⟩,u⟩,t⟩ ⟨k',⟨⟨M',a'⟩,u'⟩,t'⟩ he
  obtain ⟨he, hs⟩ := Prod.mk.inj he
  simp only [sampleCode, Sigma.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq, Sigma.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq, Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  have hd := data_of_tapeData (u := (a,u)) (v := (a',u')) he
  rw [prefixChart_requests] at hd
  refine funext fun m => admissible_congr (u := (a,u)) (v := (a',u')) ⟨?_,?_,?_⟩ P m
  · intro q hq
    have := hd _ (mem_prefixes hq le_rfl)
    simpa only [MosaicRequest.address, List.take_length] using this
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hq
    exact iff_of_eq (congrFun hs ⟨i,hi⟩)
  · intro q hq i hi
    exact congrArg Prod.fst (hd _ (mem_prefixes hq hi))

/-- The chart type is Borel in the marked map and the marks. -/
theorem realized_measurable (c : FiniteChartCode) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => c.Realized z.1 P z.2 := by
  refine (admissible_measurable P c.key.requests).and ?_
  refine P564.measurable_fibres _ ((P536.codeOf_measurable P c.key.requests).prodMk
    ((P536.chartKeys_measurable c.key.requests).comp measurable_fst)) fun z z' he => ?_
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  exact congrArg (· = c) (P536.chartCode_congr h1 h2)

theorem bounded_measurable (c : FiniteChartCode) (bound : ℕ) :
    Measurable fun m : MosaicMarks => boundedChartMarks c bound m :=
  (measurable_of_countable (fun ranks : List ℕ =>
    boundedChartMarks c bound (0,ranks))).comp measurable_snd

theorem event_measurable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (c : FiniteChartCode) (bound j : ℕ) (hp : Measurable (p.finite j)) :
    MeasurableSet (finiteChartEvent p c bound j) :=
  measurableSet_setOfPred.2 (((bounded_measurable c bound).comp measurable_snd).and
    ((realized_measurable c (p.scale j)).comp
      ((hp.comp measurable_fst).prodMk measurable_snd)))

/-- Gap 1 of the plan of P562. -/
theorem Gap1_of : CriticalFK.P562.Gap1 := by
  intro Ω _ p h c bound j
  have hp : Measurable (p.finite j) := (h.1.2.1 j).2.1
  exact ⟨(rawChartKey_measurable c (p.scale j)).comp
      ((hp.comp measurable_fst).prodMk measurable_snd),
    (event_measurable p c bound j hp).nullMeasurableSet,
    measurable_pi_iff.2 fun b => (plain_measurable c b (p.scale j)).comp ((hp.comp measurable_fst).prodMk measurable_snd)⟩

#print axioms admissible_measurable
#print axioms realized_measurable
#print axioms Gap1_of
end CriticalFK.P1115
