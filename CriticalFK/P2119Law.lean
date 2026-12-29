import CriticalFK.P2119Event

/-! P2119: `CellLaw`, the exact mass of the realized charts with given data: `P1920.class_good` for realized charts of a `Shut` code, with
lists of the length `seen` and with the direction of the marked loop, which is an independent fair coin. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P2119
open I01 S03 S08 S48 P656 P659
open P1302 (callers CallerCode)
open P1596 (sideOf sideCallers theCode codeSet wordRuns)
open P1920 (tapes tapes_measurable good_ae freshAt srcOf nodeMass keys keys_good zed)

variable {N : ℕ} {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample}

theorem coin_measurable : Measurable fun x : PalmSample => physicalDirection x.2.1 x.2.2 := by
  have h := readSeed_measurable (fun k M t => ((0 : Fin 6), ([] : List ℕ), physicalLoopKey (ST1.representative M) t))
  refine measurable_to_bool ?_
  convert measurableSet_lt h (measurable_const (a := (1 / 2 : ℝ))) using 1
  ext x; simp [physicalDirection, loopSign]

theorem codes_measurable : Measurable fun x : PalmSample => (readCode x, (physicalDirection x.2.1 x.2.2, tapes P505.ring_law x)) :=
  readCode_measurable.prodMk (coin_measurable.prodMk (tapes_measurable P505.ring_law))

/-- Ring word, tapes and coin. -/
theorem coin_law {P : ℝ} (hP : 0 < P) :
    (pairLaw P).map (fun x => (readCode x, (physicalDirection x.2.1 x.2.2, tapes P505.ring_law x))) =
      (mixedCode P).prod (fairBit.prod (Measure.pi fun _ : Bool => seedsLaw)) := by
  have : IsProbabilityMeasure seedsLaw := seeds_probability
  have : IsProbabilityMeasure fairBit := fairBit_probability
  refine pairLaw_independent P505.ring_law hP _ (coin_measurable.prodMk (tapes_measurable P505.ring_law)) _ fun k y t => ?_
  have hk := P1920.keys_good P505.ring_law k y.1 t
  rw [← sign_groups_law hk.1]
  congr 1
  funext u
  refine Prod.ext ?_ rfl
  change loopSign u _ = coin (u _)
  rw [hk.2.1]; rfl

theorem data_good (hx : Good c P m x) : massD c P (full c P m N x) = P1302.ringMass P (P1302.centralRuns x) *
      (∏ s : Bool, ∏ a ∈ sideCallers c s, nodeMass (srcOf c a) (freshAt x a) (theCode c x P m a) (poolOf c N x a)) * 2⁻¹ := by
  have h2 : ∏ s : Bool, ∏ a ∈ sideCallers c s, nodeMass (srcOf c a) (freshAt x a) (theCode c x P m a) (poolOf c N x a) =
      ∏ a ∈ (callers c).toFinset, nodeMass (srcOf c a) (freshAt x a) (theCode c x P m a) (poolOf c N x a) :=
    Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := sideOf) (fun _ _ => Finset.mem_univ _) _
  rw [h2]
  unfold massD
  congr 2
  refine Finset.prod_congr rfl fun a ha => ?_
  have ha := List.mem_toFinset.1 ha
  obtain ⟨d, hd⟩ := caller_some hx ha
  have hl : (callers c)[(callers c).idxOf a]? = some a := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 ha), List.getElem_idxOf]
  have e1 : nodeOf c (full c P m N x) a = P1596.codeAt c x P m a := by
    change (((callers c).map (P1596.codeAt c x P m))[(callers c).idxOf a]?).join = _
    rw [List.getElem?_map, hl]; rfl
  have e2 : listOf c (full c P m N x) a = pool c N x a := by
    change (((callers c).map (pool c N x))[(callers c).idxOf a]?).join = _
    rw [List.getElem?_map, hl]; rfl
  rw [e1, e2]
  change nodeMass _ _ (theCode c x P m a) _ = _
  by_cases hb : poolBirth x a = a
  · rw [pool_some hd hb, (birth_iff hx ha).2 hb]; rfl
  · have h3 : freshAt x a = false := by
      cases h : freshAt x a with
      | false => rfl
      | true => exact absurd ((birth_iff hx ha).1 h) hb
    rw [h3, pool, ite_eq_right hb]
    simp [nodeMass]

/-- **The exact mass of a cell.** -/
theorem CellLaw_of : CellLaw := by
  intro c hc hs P hP m N x hr hx
  have hP0 : 0 < P := by linarith
  obtain ⟨hbx, hax, -, hk, hw⟩ := hx
  have hG' := good_iff.2 ⟨hr, hs⟩
  have h0 := hs.2.2
  have : IsProbabilityMeasure seedsLaw := seeds_probability
  have : IsProbabilityMeasure fairBit := fairBit_probability
  have : IsProbabilityMeasure (mixedCode P) := mixedCode_probability P505.ring_law hP0
  have e := class_event (N := N) hc h0 hP hG' hbx hax
  have hG := codes_measurable
  let σ := physicalDirection x.2.1 x.2.2
  let T : Set (P191.CutCode × (Bool × (Bool → Seeds))) := {q | (q.1, q.2.2) ∈ eventOf c N P m x ∧ q.2.1 = σ}
  have hE := event_measurable (N := N) h0 hG' hbx
  have hT : MeasurableSet T := by
    refine MeasurableSet.inter ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hE) ?_
    exact (measurable_fst.comp measurable_snd) (measurableSet_singleton σ)
  have e' : cell c P m N x =ᵐ[pairLaw P] (fun y => (readCode y, (physicalDirection y.2.1 y.2.2, tapes P505.ring_law y))) ⁻¹' T := by
    filter_upwards [e] with y hy
    refine propext ?_
    have hy : y ∈ cls c N P m x ↔ (readCode y, tapes P505.ring_law y) ∈ eventOf c N P m x := iff_of_eq hy
    constructor
    · rintro ⟨g1, g2⟩
      exact ⟨hy.1 ⟨good_iff.2 ⟨g1, hs⟩, congrArg Prod.fst g2⟩, congrArg Prod.snd g2⟩
    · rintro ⟨g1, g2⟩
      obtain ⟨g3, g4⟩ := hy.2 g1
      exact ⟨g3.1, Prod.ext g4 g2⟩
  refine ⟨(hG hT).nullMeasurableSet.congr e'.symm, ?_⟩
  have hL := fun s => side_law (N := N) hG' h0 s (in_events hG' h0 hG' hbx rfl s)
  rw [measure_congr e', ← Measure.map_apply hG hT, coin_law hP0]
  have m0 : ((mixedCode P).prod (fairBit.prod (Measure.pi fun _ : Bool => seedsLaw))) T =
      ((mixedCode P).prod (Measure.pi fun _ : Bool => seedsLaw)) (eventOf c N P m x) * 2⁻¹ := by
    rw [Measure.prod_apply hT, Measure.prod_apply hE, ← lintegral_mul_const _ (measurable_measure_prodMk_left hE)]
    refine lintegral_congr fun q => ?_
    have : Prod.mk q ⁻¹' T = {σ} ×ˢ (Prod.mk q ⁻¹' eventOf c N P m x) := by
      ext z; simp only [T, mem_preimage, mem_ofPred_eq, mem_prod, mem_singleton_iff]; tauto
    rw [this, Measure.prod_prod, mul_comm]
    congr 1
    cases σ <;> simp [fairBit]
  have hk' : 0 < (readCode x).1.1 := disk_pos hG' h0 hbx false
  have m2 := P1920.code_mass_eq hP0 hk' (readCode x).2.1 fun s => (hL s).1
  have hw' : centralWindow (readCode x).1.1 (readCode x).1.2 := by
    rw [(P1596.central_runs P505.ring_law x hbx).2]; exact hw
  have l1 : fanLaw (readCode x).1.1 (sideEvent c N P m x false) = _ := (hL false).2.2
  have l2 : fanLaw (readCode x).1.2 (sideEvent c N P m x true) = _ := (hL true).2.2
  rw [m0, eventOf, m2, ite_eq_left hw', l1, l2, data_good hG', P1920.zed_eq hP0, (P1596.central_runs P505.ring_law x hbx).1, Fintype.prod_bool]
  ring

end CriticalFK.P2119
#print axioms CriticalFK.P2119.CellLaw_of
