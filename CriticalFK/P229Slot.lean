import CriticalFK.P231Inputs
import CriticalFK.P230Field
import CriticalFK.P463Transport
import CriticalFK.P227PoolOrdinary

/-! P229: what holds almost surely for the disk of perimeter ONE with sampled marks and an
independent branch holds for every caller, after its disk is normalized. The perimeter and
the rim constant of the caller are random. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P229
open S11 S04

/-- The disk with perimeter divided by `l`. -/
def norm (l : ℝ) (D : DiskState) : DiskState := diskState 2 (shift D.1 (-Real.log l))

theorem measurable_norm : Measurable fun p : ℝ × DiskState => norm p.1 p.2 :=
  (P130.measurable_state 2).comp (IGBlueprint.Lib.N25_2.measurable_shiftMap.comp
    (measurable_snd.fst.prodMk (Real.measurable_log.comp measurable_fst).neg))

theorem measurable_family : Measurable S07.signedExplorationFamily :=
  P463.measurable_family

theorem measurable_geometry : Measurable S07.SignedRecord.geometry :=
  (comap_measurable (fun e : S07.SignedRecord => (e.geometry, e.revealed))).fst

/-- The normalized cut sample of a disk with marks and a field. -/
def nsample (x : CallerMetadata × (S05.MarkedD × Fld dWin)) : S07.CutSample :=
  (((norm x.1.1 x.2.1.1.1, x.2.1.1.2), x.2.1.2),
    (S07.signedExploration x.1.2 x.2.1.1.2 x.2.1.2 x.2.2).geometry)

theorem measurable_nsample : Measurable nsample :=
  (((measurable_norm.comp (measurable_fst.fst.prodMk measurable_snd.fst.fst.fst)).prodMk
    measurable_snd.fst.fst.snd).prodMk measurable_snd.fst.snd).prodMk
    (measurable_geometry.comp (measurable_family.comp
      (measurable_fst.snd.prodMk (measurable_snd.fst.fst.snd.prodMk
        (measurable_snd.fst.snd.prodMk measurable_snd.snd)))))

variable {G : Set S07.CutSample}

/-- Probability of bad ends, given the metadata, the disk and the field. -/
def badEnds (j : ℕ) (G : Set S07.CutSample) (x : (CallerMetadata × DiskState) × Fld dWin) : ℝ≥0∞ :=
  P227.endpointLaw 0 (x.1.2.2.2 : Measure ℂ)
    {e | nsample (x.1.1, (((x.1.2, e.1), e.2 j), x.2)) ∈ Gᶜ}

theorem measurable_badEnds (j : ℕ) (hG : MeasurableSet G) : Measurable (badEnds j G) := by
  have hν : Measurable fun x : (CallerMetadata × DiskState) × Fld dWin => (x.1.2.2.2 : Measure ℂ) :=
    measurable_subtype_coe.comp measurable_fst.snd.snd.snd
  have hS : MeasurableSet {p : ((CallerMetadata × DiskState) × Fld dWin) × CallerEndpoints |
      nsample (p.1.1.1, (((p.1.1.2, p.2.1), p.2.2 j), p.1.2)) ∈ Gᶜ} :=
    (measurable_nsample.comp (measurable_fst.fst.fst.prodMk
      (((measurable_fst.fst.snd.prodMk measurable_snd.fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd.snd)).prodMk measurable_fst.snd))) hG.compl
  exact Kernel.measurable_kernel_prodMk_left (κ := P227.endpointKernel 0 hν) hS

def badField (j : ℕ) (G : Set S07.CutSample) (y : CallerMetadata × DiskState) : ℝ≥0∞ :=
  gffLaw dWin (fun _ => y.1.2) {u | badEnds j G (y, u) ≠ 0}

theorem measurable_badField (j : ℕ) (hG : MeasurableSet G) : Measurable (badField j G) := by
  let κ : Kernel (CallerMetadata × DiskState) (Fld dWin) :=
    ⟨fun y => gffLaw dWin (fun _ => y.1.2), P231.measurable_gff.comp measurable_fst.snd⟩
  have : IsMarkovKernel κ := ⟨fun y => P231.gff_prob _⟩
  exact Kernel.measurable_kernel_prodMk_left (κ := κ)
    (measurable_badEnds j hG (measurableSet_singleton 0)).compl

/-- The input: perimeter one, sampled marks, independent branch. -/
def UnitGood (G : Set S07.CutSample) : Prop := ∀ j : ℕ,
  ∀ᵐ D ∂S04.criticalDisk 1, ∀ᵐ e ∂P227.endpointLaw 0 (D.2.2 : Measure ℂ),
    ∀ᵐ g ∂S44.critLaw, ((((D, e.1), e.2 j) : S05.MarkedD), g) ∈ G

/-- The geometry of the signed exploration has the branch law, for every constant. -/
def GeometryLaw : Prop := ∀ (c : ℝ) (x y : ℂ), x ∈ boundaryCircle → y ∈ boundaryCircle → x ≠ y →
  (gffLaw dWin (fun _ => c)).map (fun J => (S07.signedExploration c x y J).geometry) = S44.critLaw

theorem seedLaw_smul (ν : Measure ℂ) {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ⊤) :
    seedLaw 0 (c • ν) = seedLaw 0 ν := by
  have e : (0 < (c • ν) univ ∧ (c • ν) univ < ⊤) ↔ (0 < ν univ ∧ ν univ < ⊤) := by
    rw [Measure.smul_apply, smul_eq_mul, pos_iff_ne_zero, pos_iff_ne_zero, lt_top_iff_ne_top,
      lt_top_iff_ne_top]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨right_ne_zero_of_mul a, fun h => b (by rw [h, ENNReal.mul_top h0])⟩
    · rintro ⟨a, b⟩
      exact ⟨mul_ne_zero h0 a, ENNReal.mul_ne_top h1 b⟩
  unfold seedLaw
  rw [P230.lengthSampling_smul ν h0 h1]
  simp only [e]

theorem endpointLaw_smul (ν : Measure ℂ) {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ⊤) :
    P227.endpointLaw 0 (c • ν) = P227.endpointLaw 0 ν := by
  unfold P227.endpointLaw densePoolLaw
  rw [seedLaw_smul ν h0 h1]

theorem diskField_one {l : ℝ} (hl : 0 < l) (ω : StripNoise)
    (hω : shapePerimeter 2 ω ≠ 0 ∧ shapePerimeter 2 ω ≠ ⊤) (hb : 0 < boundaryScale 2) :
    diskField 2 l ω = shift (diskField 2 1 ω) (Real.log l) := by
  have hV : 0 < (shapePerimeter 2 ω).toReal := ENNReal.toReal_pos hω.1 hω.2
  unfold diskField
  rw [P130.shift_shift]
  congr 1
  unfold perimeterShift
  rw [div_right_comm l, div_right_comm (1 : ℝ), Real.log_div (by positivity) hb.ne',
    Real.log_div (by positivity) hb.ne', Real.log_div hl.ne' hV.ne', Real.log_div one_ne_zero hV.ne',
    Real.log_one]
  ring

/-- **Every perimeter and every constant.** -/
theorem all_perimeters (h : S04.L4_4_limit) (hE : GeometryLaw) (hG : MeasurableSet G)
    (hf : UnitGood G) (j : ℕ) {l : ℝ} (hl : 0 < l) (c : ℝ) :
    ∀ᵐ D ∂S04.criticalDisk l, badField j G ((l, c), D) = 0 := by
  obtain ⟨hb, hs⟩ := P129.critical_facts h
  have hm : ∀ r : ℝ, Measurable fun ω => diskState 2 (diskField 2 r ω) := fun r =>
    (P130.measurable_state 2).comp (P130.measurable_disk 2 (s := fun _ => r) measurable_const)
  have e2 : shapeLaw 2 = stripNoiseLaw := by unfold shapeLaw; exact ite_eq_left rfl
  have hS : MeasurableSet {D : DiskState | badField j G ((l, c), D) = 0} :=
    ((measurable_badField j hG).comp measurable_prodMk_left) (measurableSet_singleton 0)
  have h1 := (hf j).and (P101.disk_good h (Or.inr rfl) one_pos)
  unfold S04.criticalDisk diskLaw at h1 ⊢
  rw [e2] at h1 ⊢
  refine (ae_map_iff (hm l).aemeasurable hS).2 ?_
  filter_upwards [ae_of_ae_map (hm 1).aemeasurable h1, hs] with ω h2 h3
  obtain ⟨h2, h4⟩ := h2
  set D := diskState 2 (diskField 2 1 ω) with hD
  have e3 : diskState 2 (diskField 2 l ω) = P230.resc (Real.log l) D := by
    rw [diskField_one hl ω h3 hb, P230.diskState_shift]
  have e4 : norm l (P230.resc (Real.log l) D) = D := by
    show diskState 2 (shift (shift D.1 (Real.log l)) (-Real.log l)) = D
    rw [P130.shift_shift, add_neg_cancel, P130.shift_zero]
    rfl
  have e5 : (((P230.resc (Real.log l) D).2.2 : FiniteMeasure ℂ) : Measure ℂ) =
      (P230.fac (Real.log l) : ℝ≥0∞) • (D.2.2 : Measure ℂ) := FiniteMeasure.toMeasure_smul _ _
  rw [e3]
  -- exchange ends and field
  have hν := P227.endpointLaw_prob (0 : ℂ) (D.2.2 : Measure ℂ)
  have hlaw : P227.endpointLaw 0 (((P230.resc (Real.log l) D).2.2 : FiniteMeasure ℂ) : Measure ℂ) =
      P227.endpointLaw 0 (D.2.2 : Measure ℂ) := by
    rw [e5]
    exact endpointLaw_smul _ (ENNReal.coe_pos.2 (P230.fac_pos _)).ne' ENNReal.coe_ne_top
  have hT : MeasurableSet {q : (ℂ × (ℕ → ℂ)) × Fld dWin |
      nsample ((l, c), (((P230.resc (Real.log l) D, q.1.1), q.1.2 j), q.2)) ∈ G} :=
    (measurable_nsample.comp (measurable_const.prodMk (((measurable_const.prodMk
      measurable_fst.fst).prodMk ((measurable_pi_apply j).comp measurable_fst.snd)).prodMk
        measurable_snd))) hG
  have h5 : ∀ᵐ e ∂P227.endpointLaw 0 (D.2.2 : Measure ℂ), ∀ᵐ u ∂gffLaw dWin (fun _ => c),
      nsample ((l, c), (((P230.resc (Real.log l) D, e.1), e.2 j), u)) ∈ G := by
    filter_upwards [h2, (P227.endpoint_good one_pos h4)] with e he hg
    have hx := hg.1.ends j
    have hgm : Measurable fun J : Fld dWin => (S07.signedExploration c e.1 (e.2 j) J).geometry :=
      measurable_geometry.comp (measurable_family.comp
        (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
    rw [← hE c e.1 (e.2 j) (by simpa [boundaryCircle] using hx.1)
      (by simpa [boundaryCircle] using hx.2.1) hx.2.2] at he
    refine (ae_of_ae_map hgm.aemeasurable he).mono fun u hu => ?_
    show ((((norm l (P230.resc (Real.log l) D), e.1), e.2 j) : S05.MarkedD), _) ∈ G
    rw [e4]; exact hu
  have h6 := (Measure.ae_ae_comm hT).1 h5
  show gffLaw dWin (fun _ => c) {u | badEnds j G (((l, c), P230.resc (Real.log l) D), u) ≠ 0} = 0
  refine measure_eq_zero_iff_ae_notMem.2 (h6.mono fun u hu hn => hn ?_)
  show P227.endpointLaw 0 (((P230.resc (Real.log l) D).2.2 : FiniteMeasure ℂ) : Measure ℂ) _ = 0
  rw [hlaw]
  exact hu

end CriticalFK.P229
