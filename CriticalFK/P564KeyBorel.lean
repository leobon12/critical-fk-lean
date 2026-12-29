import CriticalFK.P564KeyCongr
import CriticalFK.P191MarkedBundle

/-! The raw key of a marked map is a Borel function of the map, the tape and the marks. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P564
open I01

variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {u v : Tape M}

/-- With a fixed tape the raw key reads the marks through the list of pieces. -/
theorem rawChartKey_marks (c : FiniteChartCode) (x : PalmSample) (P : ℝ) :
    Measurable (rawChartKey c x P) := by
  apply marks_fibres _ (finiteMosaicPieces_measurable x P c.key.requests)
  intro m m' he
  have hY : (chartCoordinates c.key x P m).Y = (chartCoordinates c.key x P m').Y := by
    funext i
    simp only [chartCoordinates, mosaicFirstValue, he]
  have hE : (chartCoordinates c.key x P m).e = (chartCoordinates c.key x P m').e := by
    funext i
    change mosaicInner _ P _ m i - mosaicOuter _ P _ m i =
      mosaicInner _ P _ m' i - mosaicOuter _ P _ m' i
    simp only [mosaicInner, mosaicOuter, he]
  unfold rawChartKey
  simp only [atom_eq]
  have hs : actualSweep x P c.key.requests m = actualSweep x P c.key.requests m' :=
    funext fun i => by simp only [actualSweep, he]
  rw [hs]
  simp only [hY, hE, actualChunkRuns, he]

theorem birthValue_measurable (c : FiniteChartCode) :
    Measurable fun u : Seeds => birthValue c (tapeAt M t (ST1.cornerMarks _,u)) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold birthValue
  cases c.key.schema.first[i] with
  | freshMark birth j =>
    simp only [birthMarkValue_eq]
    refine measurable_varying (B := ℤ)
      (f := fun (u : Seeds) (o : Option (Cl (corner M))) => markOf (M := M) (ST1.cornerMarks _,u) j o)
      (fun o => ?_) (mosaicCaller_measurable (corner M) t ((Encodable.decode birth).getD []))
    cases o with
    | none => exact (measurable_const : Measurable fun _ : Seeds => (0 : ℤ))
    | some d =>
      cases j with
      | zero => exact (measurable_const : Measurable fun _ : Seeds => (d.sourceIndex : ℤ))
      | succ j =>
        have h1 := (measurable_of_countable (fun o : Option ℕ =>
          (((o.map (fun s => d.originalRim.idxOf s)).getD 0 : ℕ) : ℤ))).comp
            (targetAt_measurable (corner M) d j)
        exact h1
  | _ => exact measurable_const

theorem tapeData_measurable (c : FiniteChartCode) :
    Measurable fun u : Seeds => tapeData M t c (ST1.cornerMarks _,u) :=
  (measurable_pi_iff.2 fun _ => callerData_measurable M t _).prodMk (birthValue_measurable c)

instance (M : ST1.F (ST4.size k)) (c : FiniteChartCode) : Countable (TapeData (M := M) c) := by
  infer_instance

/-- Map and tape data together: a countable code of a sample. -/
abbrev SampleCode (c : FiniteChartCode) :=
  Σ k : ℕ, Σ M : ST1.F (ST4.size k), ST1.Flag (ST4.size k) × TapeData (M := M) c

instance (c : FiniteChartCode) : MeasurableSpace (SampleCode c) := ⊤
instance (c : FiniteChartCode) : DiscreteMeasurableSpace (SampleCode c) := ⟨fun _ => trivial⟩

def sampleCode (c : FiniteChartCode) (x : PalmSample) : SampleCode c :=
  ⟨x.1,x.2.1.1.1,x.2.2,tapeData x.2.1.1.1 x.2.2 c (x.2.1.1.2,x.2.1.2)⟩

theorem peelTrace_marks (w w' : Tape M) (hw : w.2 = w'.2) (n : ℕ)
    (z : PeelState (ST1.representative M)) :
    peelTrace (sampleAt M w) n z = peelTrace (sampleAt M w') n z := by
  obtain ⟨a,u⟩ := w
  obtain ⟨a',u'⟩ := w'
  obtain rfl : u = u' := hw
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have hn : (nextPeel (sampleAt M (a,u)) z : Option (PeelEvent (ST1.representative M))) =
        nextPeel (sampleAt M (a',u)) z := rfl
    simp only [peelTrace]
    cases h : (nextPeel (sampleAt M (a,u)) z : Option (PeelEvent (ST1.representative M))) with
    | none => rw [h] at hn; rw [← hn]
    | some e => rw [h] at hn; rw [← hn]; exact congrArg (List.cons e) (ih e.after)

theorem callerTrace_marks (w w' : Tape M) (hw : w.2 = w'.2) (c : FanCaller (ST1.representative M)) :
    callerTrace (sampleAt M w) c = callerTrace (sampleAt M w') c := by
  obtain ⟨a,u⟩ := w
  obtain ⟨a',u'⟩ := w'
  obtain rfl : u = u' := hw
  have ht : c.target (sampleAt M (a,u)) = c.target (sampleAt M (a',u)) := rfl
  unfold callerTrace
  rw [ht]
  cases c.target (sampleAt M (a',u)) with
  | none => rfl
  | some s => exact peelTrace_marks (a,u) (a',u) rfl _ _

theorem descend_marks (w w' : Tape M) (hw : w.2 = w'.2) (a : List ℕ)
    (c : FanCaller (ST1.representative M)) :
    descendMosaicCaller (tapeAt M t w) c a = descendMosaicCaller (tapeAt M t w') c a := by
  have ht := callerTrace_marks w w' hw
  obtain ⟨b,u⟩ := w
  obtain ⟨b',u'⟩ := w'
  obtain rfl : u = u' := hw
  induction a generalizing c with
  | nil => rfl
  | cons i a ih =>
    rw [descendMosaic_cons, descendMosaic_cons]
    have h1 : pick (corner M) (palmBlue (tapeAt M t (b,u))) i (callerTrace (sampleAt M (b,u)) c) =
        pick (corner M) (palmBlue (tapeAt M t (b',u))) i (callerTrace (sampleAt M (b',u)) c) := by
      rw [ht c]
      rfl
    refine (congrArg (Option.bind · _) h1).trans ?_
    exact congrArg (Option.bind _) (funext fun e => ih _)

theorem mosaicCaller_marks (w w' : Tape M) (hw : w.2 = w'.2) (a : S12.Address) :
    mosaicCaller (tapeAt M t w) a = mosaicCaller (tapeAt M t w') a := by
  have hd := descend_marks (t := t) w w' hw
  obtain ⟨b,u⟩ := w
  obtain ⟨b',u'⟩ := w'
  obtain rfl : u = u' := hw
  change (embeddedCut (markedLoop (tapeAt M t (b,u)))).bind _ =
    (embeddedCut (markedLoop (tapeAt M t (b,u)))).bind _
  refine congrArg (Option.bind _) (funext fun pair => ?_)
  rcases a with _ | ⟨_ | i, a⟩
  · rfl
  · exact hd a _
  · exact hd (i :: a) _

/-- The area marks of the sample are not read. -/
theorem tapeData_marks (c : FiniteChartCode) (w : Tape M) :
    tapeData M t c w = tapeData M t c (ST1.cornerMarks _,w.2) := by
  have hf := mosaicCaller_marks (t := t) w (ST1.cornerMarks _,w.2) rfl
  have ht := callerTrace_marks w (ST1.cornerMarks _,w.2) rfl
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · refine Prod.ext (hf _) (Prod.ext ?_ ?_)
    · exact congrArg (fun o : Option (FanCaller (ST1.representative M)) =>
        o.bind fun c => c.target (sampleAt M w)) (hf _)
    · change ((mosaicCaller (tapeAt M t w) _).map (callerTrace (sampleAt M w))).getD [] = _
      rw [hf, funext ht]
      rfl
  · change birthValue _ _ _ = birthValue _ _ _
    unfold birthValue
    cases c.key.schema.first[i] with
    | freshMark birth j =>
      simp only [birthMarkValue_eq]
      rw [hf]
      rfl
    | _ => rfl

theorem sampleCode_measurable (c : FiniteChartCode) : Measurable (sampleCode c) := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  let f : ST1.F (ST4.size k) × Seeds → SampleCode c := fun q =>
    ⟨k,q.1,t,tapeData q.1 t c (ST1.cornerMarks _,q.2)⟩
  have hf : Measurable f := measurable_from_prod_countable_right fun M =>
    (measurable_of_countable (fun d : TapeData (M := M) c => (⟨k,M,t,d⟩ : SampleCode c))).comp
      (tapeData_measurable c)
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 :=
    P191.measurable_sigma_out _ fun _ => measurable_const
  convert hf.comp ((hc.comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  exact congrArg (fun d => (⟨k,x.1.1,t,d⟩ : SampleCode c)) (tapeData_marks c (x.1.2,x.2))

/-- The raw key is a Borel function of the marked map. -/
theorem rawChartKey_measurable (c : FiniteChartCode) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => rawChartKey c z.1 P z.2 := by
  refine measurable_glue (f := fun x m => rawChartKey c x P m) (sampleCode_measurable c)
    (fun x => rawChartKey_marks c x P) ?_
  rintro ⟨k,⟨⟨M,a⟩,u⟩,t⟩ ⟨k',⟨⟨M',a'⟩,u'⟩,t'⟩ h
  simp only [sampleCode, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  exact funext fun m => (rawChartKey_congr (u := (a,u)) (v := (a',u')) h P m).symm

#print axioms rawChartKey_measurable
end CriticalFK.P564
