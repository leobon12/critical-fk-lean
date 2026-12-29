import CriticalFK.P1302Repair
import CriticalFK.P1115

/-! P1302: why `P563.Gap6` fails. Two sweeps cut by one neutral mark have equal
durations on every chart; if equal durations have vanishing reference mass and the
chart keeps mass, then no cutoff has a uniformly small tail. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1302
open I01

/-- The sweep number s runs from the start of its caller to the mark (lo,hi,k). -/
def CutBy (h s : ℕ) (lo hi : ℚ) (k : ℕ) : Prop :=
  ∃ a, ((mosaicRequests h).filter MosaicRequest.isSweep)[s]? =
    some (.sweep a .start (.mark lo hi k))

/-- Its duration is the rounded mark, whatever the caller is. -/
theorem elapsed_cut {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
    {s : Fin c.key.schema.sweeps} {lo hi : ℚ} {k : ℕ}
    (h : CutBy c.key.requests s lo hi k) :
    (chartCoordinates c.key x P m).elapsed s =
      ⌊F05.peelingTime P * mosaicTime m (.mark lo hi k)⌋₊ := by
  obtain ⟨a, ha⟩ := h
  have e := congrArg (fun l => (l.filter MosaicRequest.isSweep)[s.val]?)
    (P562.finiteMosaicPieces_requests x P c.key.requests m)
  simp only [List.filter_map, List.getElem?_map] at e
  rw [ha] at e
  obtain ⟨p, hp, hr⟩ := Option.map_eq_some_iff.mp e
  have hp' : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s = some p := hp
  change ((pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s).map
    (fun p => p.last - p.first)).getD 0 = _
  rw [hp']
  have hm : p ∈ finiteMosaicPieces x P c.key.requests m :=
    (List.mem_filter.mp (List.mem_of_getElem? hp)).1
  obtain ⟨⟨r, i⟩, -, rfl⟩ := List.mem_map.mp hm
  rw [P562.readMosaicPiece_request] at hr
  subst hr
  simp [readMosaicPiece, requestStep]

/-- The records whose sweeps s and t have equal durations. -/
def Tied (c : FiniteChartCode) (s t : ℕ) : Set (ChartRecord c) :=
  {e | e.1.1.2.1 s = e.1.1.2.1 t}

theorem tied_measurable (c : FiniteChartCode) (s t : ℕ) : MeasurableSet (Tied c s t) := by
  have h (i : ℕ) : Measurable fun e : ChartRecord c => e.1.1.2.1 i :=
    (measurable_pi_apply i).comp measurable_fst.fst.snd.fst
  exact measurableSet_eq_fun (h s) (h t)

/-- Every realized chart is tied, for every sample and every reader. -/
theorem realized_tied {c : FiniteChartCode} (hc : c.Separable) {x : PalmSample} {P : ℝ}
    {m : MosaicMarks} (hx : c.Realized x P m) {s t : Fin c.key.schema.sweeps} {lo hi : ℚ}
    {k : ℕ} (hs : CutBy c.key.requests s lo hi k) (ht : CutBy c.key.requests t lo hi k)
    (r : (b : Fin c.blocks) → LocalReading c b) (u : Fin c.blocks → BlockSeeds) :
    recordOf c P r (rawChartKey c x P m, u) ∈ Tied c s t := by
  change (keyScales c P (rawChartKey c x P m)).2.1 s = (keyScales c P (rawChartKey c x P m)).2.1 t
  rw [P562.KeyScalesExact_of c x P m hc hx]
  simp only [finiteScales, Fin.is_lt, dite_true, Fin.eta]
  rw [elapsed_cut hs, elapsed_cut ht]

/-- General: a law which lives on a set of small reference mass has a large tail. The
premise `h` is the finite identity of `S13.U7_4_density`. -/
theorem tail_of_null {E : Type*} [MeasurableSpace E] (A R : Measure E) {m : ℕ} {d : E → ℝ≥0∞}
    (hf : Measurable fun e => min 1 (((m : ℝ≥0∞) + 1) / d e))
    (h : A.withDensity (fun e => min 1 (((m : ℝ≥0∞) + 1) / d e)) =
      R.withDensity fun e => ENNReal.ofReal (min (d e) ((m : ℝ≥0∞) + 1)).toReal)
    {D : Set E} (hD : MeasurableSet D) (hA : A Dᶜ = 0) :
    A univ ≤ (∫⁻ e, 1 - min 1 (((m : ℝ≥0∞) + 1) / d e) ∂A) + ((m : ℝ≥0∞) + 1) * R D := by
  set f : E → ℝ≥0∞ := fun e => min 1 (((m : ℝ≥0∞) + 1) / d e)
  have h1 : A univ = (∫⁻ e, 1 - f e ∂A) + ∫⁻ e, f e ∂A := by
    rw [← lintegral_add_right _ hf, ← lintegral_one]
    exact lintegral_congr fun e => (tsub_add_cancel_of_le (min_le_left _ _)).symm
  have h2 : ∫⁻ e, f e ∂A ≤ ((m : ℝ≥0∞) + 1) * R D := by
    have h3 : ∫⁻ e, f e ∂A = ∫⁻ e in D, f e ∂A := by
      rw [← lintegral_add_compl _ hD, Measure.restrict_eq_zero.mpr hA, lintegral_zero_measure,
        add_zero]
    rw [h3, ← withDensity_apply _ hD, h, withDensity_apply _ hD, ← setLIntegral_const]
    refine lintegral_mono fun e => ?_
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by finiteness) (min_le_right _ _))]
    exact min_le_right _ _
  rw [h1]
  gcongr

/-- The record of a marked map is measurable (P1115, P562). -/
theorem record_measurable (hB : I01.BlockReadoutBorel) {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (hp : IsMarkedPrimaryExtraction p) (F : LocalReaders) (hF : F.Borel)
    (c : FiniteChartCode) (j : ℕ) :
    Measurable fun z : Ω × MosaicMarks => recordOf c (p.scale j) (F j c)
      (finiteKey p c j z, fun b => actualBlockSeeds c b (p.finite j z.1) (p.scale j) z.2) := by
  obtain ⟨h1, -, -⟩ := P1115.Gap1_of _ p hp c 0 j
  exact (P562.recordOf_measurable hB c (p.scale j) (F j c) (hF j c)).comp (h1.prodMk (P564.blockTapes_measurable (hp.1.2.1 j).2.1 c))

/-- The chart law lives on the tied records. -/
theorem actual_tied (hB : I01.BlockReadoutBorel) {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (hp : IsMarkedPrimaryExtraction p) (F : LocalReaders) (hF : F.Borel)
    (c : FiniteChartCode) (hc : c.Separable) (bound j : ℕ) {s t : Fin c.key.schema.sweeps}
    {lo hi : ℚ} {k : ℕ} (hs : CutBy c.key.requests s lo hi k)
    (ht : CutBy c.key.requests t lo hi k) :
    actualRecordLaw p F c bound j (Tied c s t)ᶜ = 0 := by
  rw [actualRecordLaw, Measure.map_apply (record_measurable hB p hp F hF c j) (tied_measurable c s t).compl]
  refine measure_mono_null ?_ (ae_iff.mp (ae_restrict_mem₀ (P1115.Gap1_of _ p hp c bound j).2.1))
  intro z hz hz'
  exact hz (realized_tied hc hz'.2 hs ht _ _)

/-- `P563.Gap6` fails as soon as one extraction has one separable chart in which two sweeps
use one mark, if this chart keeps mass in the limit (`hmass`) and equal durations have
vanishing reference mass (`hdiag`; the reference draws the two durations independently at
scale `peelingTime P`). -/
theorem not_Gap6 (hB : I01.BlockReadoutBorel) (hd : I01.U7_4_density_actual) {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω) (hex : IsBlockExtraction p F L) (c : FiniteChartCode) (hc : c.Separable)
    (bound : ℕ) (N : CompletionLimits c) (hN : IsCompletionLimit p F c bound L N)
    (hP : ∀ j, 1 < p.scale j) {s t : Fin c.key.schema.sweeps} {lo hi : ℚ} {k : ℕ}
    (hs : CutBy c.key.requests s lo hi k) (ht : CutBy c.key.requests t lo hi k)
    (hmass : N.actual univ ≠ 0)
    (hdiag : Tendsto (fun j => completedRecordLaw c (p.scale j) (F j c) (Tied c s t))
      atTop (𝓝 0)) : ¬ P563.Gap6 := by
  intro hG
  have := hN.2.2.1.2.1
  have hfin := hN.2.2.1.1
  have hfin' := hN.2.1.1
  have hlimit : Tendsto (fun j => actualRecordLaw p F c bound j univ) atTop
      (𝓝 (N.actual univ)) := by
    have h := hN.2.2.1.2.2 (BoundedContinuousFunction.const _ 1)
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h
    exact (ENNReal.tendsto_toReal_iff (fun j => measure_ne_top _ _) (measure_ne_top _ _)).mp h
  set M := N.actual univ
  have hM : M ≠ ⊤ := measure_ne_top _ _
  have hδ : 0 < M.toReal := ENNReal.toReal_pos hmass hM
  obtain ⟨m, hm'⟩ := hG Ω p F L hex c hc bound N hN hP (M.toReal / 4) (by positivity)
  have hlim : Tendsto (fun j => ((m : ℝ≥0∞) + 1) *
      completedRecordLaw c (p.scale j) (F j c) (Tied c s t)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hdiag (.inr (by finiteness : (m : ℝ≥0∞) + 1 ≠ ⊤))
  have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (M.toReal / 4) := ENNReal.ofReal_pos.mpr (by positivity)
  have hhalf : ENNReal.ofReal (3 * M.toReal / 4) < M := by
    rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hM]
    linarith
  obtain ⟨j, h1, h2, h3⟩ := (hm'.and ((hlimit.eventually (lt_mem_nhds hhalf)).and
    (hlim.eventually (gt_mem_nhds hε)))).exists
  have h4 := tail_of_null _ _ ((hd Ω p F L hex c hc bound N hN hP).2.2 m j).1
    ((hd Ω p F L hex c hc bound N hN hP).2.2 m j).2.2 (tied_measurable c s t)
    (actual_tied hB p hex.1 F hex.2.1.1 c hc bound j hs ht)
  have h5 : ENNReal.ofReal (3 * M.toReal / 4) ≤
      ENNReal.ofReal (M.toReal / 4) + ENNReal.ofReal (M.toReal / 4) :=
    h2.le.trans (h4.trans (add_le_add h1 h3.le))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  linarith

end CriticalFK.P1302
