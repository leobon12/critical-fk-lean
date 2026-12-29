import CriticalFK.P1302Defs
import CriticalFK.P1115

/-! P1302: the tube and the two missing clauses are Borel in the marked map and the marks. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1302
open I01 P564

/-- What is read from the pieces, whatever the tape is, is Borel. -/
theorem pieces_reader (c : FiniteChartCode) (P : ℝ) {B : Type} [MeasurableSpace B]
    (g : (x : PalmSample) → List (MosaicPiece x) → B)
    (hg : ∀ {k : ℕ} (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)) (u v : Tape M)
      (l : List (MosaicPiece (tapeAt M t u))),
      g (tapeAt M t v) (l.map (conv u v)) = g (tapeAt M t u) l) :
    Measurable fun z : PalmSample × MosaicMarks =>
      g z.1 (finiteMosaicPieces z.1 P c.key.requests z.2) := by
  refine measurable_glue (f := fun x m => g x (finiteMosaicPieces x P c.key.requests m))
    (sampleCode_measurable c) (fun x => (measurable_of_countable (g x)).comp
      (P532.finiteMosaicPieces_measurable x P c.key.requests)) ?_
  rintro ⟨k,⟨⟨M,a⟩,u⟩,t⟩ ⟨k',⟨⟨M',a'⟩,u'⟩,t'⟩ h
  simp only [sampleCode, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  funext m
  have := pieces_of_tapeData (u := (a,u)) (v := (a',u')) h P m
  exact ((congrArg (g (tapeAt M t (a',u'))) this).trans (hg M t _ _ _)).symm

section
variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {u v : Tape M}

theorem sizes_conv (p : MosaicPiece (tapeAt M t u)) : pieceSizes (conv u v p) = pieceSizes p := by
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  rfl

theorem owned_conv (p : MosaicPiece (tapeAt M t u)) :
    P1300.ownedDarts (conv u v p) = P1300.ownedDarts p := by
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  cases q <;> rfl
end

theorem disjoint_measurable (c : FiniteChartCode) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => (finiteMosaicPieces z.1 P c.key.requests z.2).Pairwise
      (fun p q => Disjoint (P1300.ownedDarts p) (P1300.ownedDarts q)) := by
  refine pieces_reader c P (fun x l => l.Pairwise
    (fun p q => Disjoint (P1300.ownedDarts p) (P1300.ownedDarts q))) fun M t u v l => ?_
  simp only [List.pairwise_map, owned_conv]

theorem proper_measurable (c : FiniteChartCode) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => Proper c z.1 P z.2 :=
  (((measurable_of_countable fun r : List ℕ =>
    MarksSeparate (mosaicRequests c.key.requests) (0,r)).comp
      (measurable_snd.comp measurable_snd))).and (disjoint_measurable c P)

theorem sizes_measurable (c : FiniteChartCode) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks =>
      (finiteMosaicPieces z.1 P c.key.requests z.2).flatMap pieceSizes := by
  refine pieces_reader c P (fun x l => l.flatMap pieceSizes) fun M t u v l => ?_
  simp only [List.flatMap_map, sizes_conv]

theorem outer_measurable (c : FiniteChartCode) (P : ℝ)
    (j : Fin (mosaicSchema (mosaicRequests c.key.requests)).chunks) :
    Measurable fun z : PalmSample × MosaicMarks => mosaicOuter z.1 P c.key.requests z.2 j := by
  refine pieces_reader c P (fun x l => (((pieceWithChunk l j).map (·.outerCount)).getD 0 : ℤ))
    fun M t u v l => ?_
  simp only [withChunk_conv]
  cases pieceWithChunk l j <;> rfl

theorem elapsed_measurable (c : FiniteChartCode) (P : ℝ) (i) :
    Measurable fun z : PalmSample × MosaicMarks => (chartCoordinates c.key z.1 P z.2).elapsed i := by
  refine pieces_reader c P (fun x l => ((pieceWithSweep l i.val).map
    (fun p => p.last-p.first)).getD 0) fun M t u v l => ?_
  simp only [withSweep_conv]
  cases pieceWithSweep l i.val <;> rfl

theorem coordinates_measurable (c : FiniteChartCode) (P : ℝ) :
    (∀ i, Measurable fun z : PalmSample × MosaicMarks => (chartCoordinates c.key z.1 P z.2).Y i) ∧
    ∀ j, Measurable fun z : PalmSample × MosaicMarks => (chartCoordinates c.key z.1 P z.2).e j := by
  refine ⟨fun i => (measurable_pi_apply i).comp
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (rawChartKey_measurable c P)))),
    fun j => ?_⟩
  have hi : Measurable fun z : PalmSample × MosaicMarks => mosaicInner z.1 P c.key.requests z.2 j := by
    refine pieces_reader c P (fun x l => (((pieceWithChunk l j.val).map (·.innerCount)).getD 0 : ℤ))
      fun M t u v l => ?_
    simp only [withChunk_conv]
    cases pieceWithChunk l j.val with
    | none => rfl
    | some p => exact congrArg (Nat.cast : ℕ → ℤ) (innerCount_conv p)
  exact hi.sub (outer_measurable c P j)

/-- A reader of the map, the flag and one caller is Borel. -/
theorem caller_reader {B : Type} [MeasurableSpace B] (a : S12.Address)
    (g : (k : ℕ) → (M : ST1.F (ST4.size k)) → ST1.Flag (ST4.size k) →
      Option (FanCaller (ST1.representative M)) → B) :
    Measurable fun x : PalmSample => g x.1 x.2.1.1.1 x.2.2 (mosaicCaller x a) := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  have hf : Measurable fun q : ST1.F (ST4.size k) × Seeds =>
      g k q.1 t (mosaicCaller (tapeAt q.1 t (ST1.cornerMarks _,q.2)) a) :=
    measurable_from_prod_countable_right fun M =>
      (measurable_of_countable (g k M t)).comp (mosaicCaller_measurable (corner M) t a)
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 :=
    P191.measurable_sigma_out _ fun _ => measurable_const
  convert hf.comp ((hc.comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  exact congrArg (g k x.1.1 t)
    (mosaicCaller_marks (t := t) (x.1.2,x.2) (ST1.cornerMarks _,x.2) rfl a)

/-- Perimeters and rims which are read from the marked map only. -/
theorem rims_measurable (c : FiniteChartCode) :
    Measurable fun x : PalmSample => rimSizes c x ++ [palmBlue x, palmRed x] := by
  have h1 : Measurable (rimSizes c) := by
    unfold rimSizes
    induction c.key.marks with
    | nil => exact measurable_const
    | cons a l ih =>
      exact (measurable_of_countable (fun p : ℕ × List ℕ => p.1 :: p.2)).comp
        ((caller_reader a.1 fun k M t o => (o.map (·.originalRim.length)).getD 0).prodMk ih)
  have h2 : Measurable fun x : PalmSample => [palmBlue x, palmRed x] :=
    caller_reader [] fun k M t _ =>
      [palmBlue (tapeAt M t (ST1.cornerMarks _,0)), palmRed (tapeAt M t (ST1.cornerMarks _,0))]
  exact (measurable_of_countable (fun p : List ℕ × List ℕ => p.1 ++ p.2)).comp (h1.prodMk h2)

theorem centralHead_measurable : Measurable centralHead :=
  caller_reader [] fun _ M t _ => centralHead (tapeAt M t (ST1.cornerMarks _,0))

theorem live_measurable (c : FiniteChartCode) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks =>
      LiveSweeps (finiteMosaicPieces z.1 P c.key.requests z.2) := by
  refine pieces_reader c P (fun x l => LiveSweeps l) fun M t u v l => ?_
  simp only [LiveSweeps, List.forall_mem_map]
  rfl

theorem inBounds_measurable (c : FiniteChartCode) (K P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => InBounds c K P z.1 z.2 := by
  have h1 : Measurable fun z : PalmSample × MosaicMarks =>
      (finiteMosaicPieces z.1 P c.key.requests z.2).flatMap pieceSizes ++ rimSizes c z.1 ++
        [palmBlue z.1, palmRed z.1] := by
    have := (measurable_of_countable (fun p : List ℕ × List ℕ => p.1 ++ p.2)).comp
      ((sizes_measurable c P).prodMk ((rims_measurable c).comp measurable_fst))
    simpa only [Function.comp_def, List.append_assoc] using this
  obtain ⟨hY,he⟩ := coordinates_measurable c P
  refine Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_
    (Measurable.and ?_ (Measurable.and ?_ ?_)))))
  · exact (measurable_of_countable (fun l : List ℕ => ∀ n ∈ l, P / K ≤ (n : ℝ) ∧ (n : ℝ) ≤ K * P)).comp h1
  · exact Measurable.forall fun i => (measurable_of_countable (fun n : ℤ => |(n : ℝ)| ≤ K * P)).comp (hY i)
  · exact Measurable.forall fun i => (measurable_of_countable (fun n : ℕ =>
      F05.peelingTime P / K ≤ (n : ℝ) ∧ (n : ℝ) ≤ K * F05.peelingTime P)).comp (elapsed_measurable c P i)
  · exact Measurable.forall fun j => (measurable_of_countable (fun n : ℤ => P / K ≤ (n : ℝ))).comp
      (outer_measurable c P j)
  · exact Measurable.forall fun j => (measurable_of_countable (fun n : ℤ =>
      |(n : ℝ)| ≤ K * Real.sqrt P)).comp (he j)
  · exact (measurable_of_countable (fun n : ℕ => (n : ℝ) ≤ K)).comp
      (centralHead_measurable.comp measurable_fst)
  · exact live_measurable c P

end CriticalFK.P1302
