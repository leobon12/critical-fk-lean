import CriticalFK.P2243Scene
import CriticalFK.P2243Way
import CriticalFK.P2127Bit
import CriticalFK.P1860
import CriticalFK.P1302Sizes
import CriticalFK.P1490

/-! P2243, Way B: with the new text of the private tapes the head is seen, for both kinds of surfaces, so `Heads` holds. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2243
open I01 P1856

/-- A mark at which a central slice of the code begins is rounded to zero. -/
def small (C : Case) (j : ℕ) (t : MosaicTime) : Set (C.Ω × MosaicMarks) :=
  {s | 0 < mosaicTime s.2 t ∧ (palmBlue (C.x.primary.finite j s.1) : ℝ) * mosaicTime s.2 t < 1}

theorem time_measurable (t : MosaicTime) : Measurable fun m : MosaicMarks => mosaicTime m t := by
  cases t with
  | mark lo hi k => exact measurable_const.add (measurable_const.mul ((measurable_pi_apply _).comp measurable_fst))
  | start | stop | beforeJump i | afterJump i => exact measurable_const

theorem small_measurable (C : Case) (j : ℕ) (t : MosaicTime) : MeasurableSet (small C j t) := by
  obtain ⟨mf, -⟩ := P865.Products.surface_measurable C.blocks.1
  have h1 : Measurable fun s : C.Ω × MosaicMarks => mosaicTime s.2 t := (time_measurable t).comp measurable_snd
  have h2 : Measurable fun s : C.Ω × MosaicMarks => (palmBlue (C.x.primary.finite j s.1) : ℝ) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (((measurable_to_countable' fun k => P1490.blue_measurable {k}) : Measurable palmBlue).comp ((mf j).comp measurable_fst))
  exact (measurableSet_lt measurable_const h1).inter (measurableSet_lt (h2.mul h1) measurable_const)

/-- The outer length of the central ring goes to infinity. -/
theorem blue_ae (hB : Base) (C : Case) : ∀ᵐ s ∂C.law, Tendsto (fun j => palmBlue (C.x.primary.finite j s.1)) atTop atTop := by
  have := P599.Cut.markLaw_sfinite
  have h : ∀ᵐ ω ∂C.x.primary.law, Tendsto (fun j => palmBlue (C.x.primary.finite j ω)) atTop atTop :=
    (P1860.fit_ae hB.1 hB.2.1 C.blocks.1).mono fun ω h => P1514.blue_tendsto h.1.sam.fine.base
  exact Measure.quasiMeasurePreserving_fst.ae h

/-- No mark is rounded to zero, for large sizes. -/
theorem small_null (hB : Base) (C : Case) (bound : ℕ) (t : MosaicTime) : Tendsto (fun j => C.stage bound j (small C j t)) atTop (𝓝 0) := by
  have := P599.Cut.markLaw_sfinite
  have := (P589.surface_core C.kind C.x C.blocks.1).1
  set W : Set (C.Ω × MosaicMarks) := univ ×ˢ {m | boundedChartMarks C.c bound m} with hW
  have mW : MeasurableSet W := MeasurableSet.univ.prod (measurableSet_setOfPred.2 (P1115.bounded_measurable C.c bound))
  have fW : IsFiniteMeasure (C.law.restrict W) := ⟨by
    rw [Measure.restrict_apply_univ, hW, Measure.prod_prod, measure_univ, one_mul]
    exact P1302.boundedMarks_finite C.c bound⟩
  have h : Tendsto (fun j => C.law.restrict W (small C j t)) atTop (𝓝 (C.law.restrict W ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop .empty (small_measurable C · t) ?_
    filter_upwards [ae_restrict_of_ae (blue_ae hB C)] with s hs
    by_cases h0 : 0 < mosaicTime s.2 t
    · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).comp hs |>.eventually_ge_atTop (1 / mosaicTime s.2 t)] with j hj
      refine iff_of_false (fun h => ?_) (notMem_empty _)
      have h1 := h.2
      have h2 := (div_le_iff₀ h0).1 hj
      simp only [Function.comp_apply] at h2
      linarith
    · exact .of_forall fun j => iff_of_false (fun h => h0 h.1) (notMem_empty _)
  rw [measure_empty] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun j => ?_
  have hsub : finiteChartEvent C.x.primary C.c bound j ⊆ W := fun s hs => ⟨mem_univ _, hs.1⟩
  exact Measure.restrict_mono hsub le_rfl _

/-- The marks at which the central slices of the code begin. -/
def starts (c : FiniteChartCode) : List MosaicTime := (mosaicRequests c.key.requests).filterMap fun r => match r with | .central t _ => some t | _ => none

/-- **With the new text the head is seen.** -/
theorem head_seen (hB : Base) (hI : Installed) : HeadSeen := by
  refine ⟨decode, decode_measurable, fun C bound ε hε => ?_⟩
  have := P599.Cut.markLaw_sfinite
  obtain ⟨mf, -⟩ := P865.Products.surface_measurable C.blocks.1
  have hs := (P1468.kind_ae hB.1 hB.2.1 (P599.marked_of_surface C.kind C.x C.blocks.1)).2.2
  have hs' : ∀ᵐ s ∂C.law, ∀ j (q : SeedKey), (C.x.primary.finite j s.1).2.1.2 q ∈ Ico (0:ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae hs
  have hsum : Tendsto (fun j => ((starts C.c).map fun t => C.stage bound j (small C j t)).sum) atTop (𝓝 0) := by
    have h := tendsto_list_sum (f := fun (t : MosaicTime) j => C.stage bound j (small C j t)) (a := fun _ => 0) (x := atTop) (starts C.c) fun t _ => small_null hB C bound t
    simpa using h
  filter_upwards [hsum.eventually (ge_mem_nhds (pos_iff_ne_zero.2 hε))] with j hj
  refine le_trans ?_ hj
  have hE : MeasurableSet (finiteChartEvent C.x.primary C.c bound j) :=
    (measurableSet_setOfPred.2 (((P1115.bounded_measurable C.c bound).comp measurable_snd).and (P1115.realized_measurable C.c (C.x.primary.scale j)))).preimage
      ((mf j).prodMap measurable_id)
  have key : ∀ᵐ s ∂C.stage bound j, decode (C.raw j s) ≠ P2052.head (C.scene j s) → s ∈ ⋃ t ∈ {t | t ∈ starts C.c}, small C j t := by
    filter_upwards [ae_restrict_mem hE, ae_restrict_of_ae hs', P2127.stage_bit C _] with s h1 h2 h3 hne
    by_contra hn
    simp only [mem_iUnion, not_exists] at hn
    refine hne ?_
    have e : C.raw j s = ((C.scene j s).data, shownSeeds (C.scene j s).code (C.scene j s).block (C.scene j s).real.sample (C.scene j s).real.scale (C.scene j s).real.marks) := by
      unfold Case.raw; rw [hI]; rfl
    have hF : (C.scene j s).Fit := ⟨⟨C.sep, h3 j⟩, h1.2⟩
    rw [e]
    refine decode_eq hF (fun lo hi k u hm => ?_) (h2 j)
    have ht : MosaicTime.mark lo hi k ∈ starts C.c := List.mem_filterMap.2 ⟨_, hm, rfl⟩
    obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.1 hm
    have hv := (hF.2.1.2.1 _ (List.mem_of_getElem? (P1159.piece_at hi'))).2.2.2
    rw [P562.readMosaicPiece_request] at hv
    have h0 : 0 < mosaicTime s.2 (.mark lo hi k) := lt_of_le_of_lt hv.1.1 hv.1.2.2.1
    exact not_lt.1 fun h => hn _ ht ⟨h0, h⟩
  calc _ ≤ C.stage bound j (⋃ t ∈ {t | t ∈ starts C.c}, small C j t) := measure_mono_ae key
    _ ≤ _ := by
      generalize starts C.c = l
      induction l with
      | nil => simp
      | cons a l ih =>
        have e : (⋃ t ∈ {t | t ∈ a :: l}, small C j t) = small C j a ∪ ⋃ t ∈ {t | t ∈ l}, small C j t := by
          ext s; simp
        rw [e, List.map_cons, List.sum_cons]
        exact (measure_union_le _ _).trans (add_le_add_right ih _)

/-- **`Heads` from the new text.** -/
theorem heads_of_installed (hI : Installed) : CriticalFK.P2243.Heads := fun hB => heads_of_seen (head_seen hB hI) hB

end CriticalFK.P2243
#print axioms CriticalFK.P2243.heads_of_installed
