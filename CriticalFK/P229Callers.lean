import CriticalFK.P229UnitB
import CriticalFK.P230Path
import CriticalFK.P149CornerLaw
import CriticalFK.P149BoundaryLaw
import CriticalFK.P99Limit
import CriticalFK.S07RepairP156

/-! P229: every caller reads a cut of the disk of perimeter one, rescaled. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P229
open S11 S04

variable {G : Set S07.CutSample} {d : DepthReader} {P : Measure ComparisonBase} {s n : ℕ}

/-- **One slot**, with random perimeter and random datum. -/
theorem slot_bad (h : S04.L4_4_limit) (hE : GeometryLaw) (hG : MeasurableSet G) (hf : UnitGood G)
    (hP : CallerBirthMarginal d P s n) (j : ℕ) :
    ∀ᵐ b ∂P.restrict {b | Present d b s n},
      badEnds j G ((callerMetadata d b s n, (b.quantum s n).disk), unitScalar d b s n) = 0 := by
  obtain ⟨hm, hu, h1, h2⟩ := hP
  set M := P.restrict {b | Present d b s n}
  have hq : Measurable fun b : ComparisonBase => b.quantum s n := P227.measurable_quantum s n
  have mE := measurable_badEnds j hG
  have mF := measurable_badField j hG
  let W : Set (CallerMetadata × DiskState) :=
    {y | y.1.1 = ((y.2.2.2 : Measure ℂ) univ).toReal ∧ badField j G y ≠ 0}
  have hW : MeasurableSet W :=
    (measurableSet_eq_fun measurable_fst.fst
      (P91.measurable_mass.comp measurable_snd.snd.snd).ennreal_toReal).inter
      (mF (measurableSet_singleton 0)).compl
  have w1 : M.map (fun b => (callerMetadata d b s n, (b.quantum s n).disk)) W = 0 := by
    refine h1 (P231.bind_null (P231.measurable_pair ((P101.measurable_diskLaw (Or.inr rfl)).comp
      measurable_fst) fun m => P101.disk_prob (Or.inr rfl) _) hW (ae_of_all _ fun m => ?_))
    rw [Measure.map_apply measurable_prodMk_left hW]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    rcases lt_trichotomy m.1 0 with hl | hl | hl
    · exact ae_of_all _ fun D hD => absurd (hD.1 ▸ hl) (not_lt.2 ENNReal.toReal_nonneg)
    · show ∀ᵐ D ∂S04.criticalDisk m.1, _
      rw [hl]
      exact (P231.zero_disk h).mono fun D hD hDW => hD (hDW.1.symm.trans hl)
    · exact (all_perimeters h hE hG hf j hl m.2).mono fun D hD hDW => hDW.2 hD
  have hae : AEMeasurable (fun b => (callerMetadata d b s n, (b.quantum s n).disk)) M :=
    hm.prodMk (P231.measurable_disk.comp hq).aemeasurable
  have w2 : ∀ᵐ b ∂M, badField j G (callerMetadata d b s n, (b.quantum s n).disk) = 0 := by
    refine (ae_of_ae_map hae (measure_eq_zero_iff_ae_notMem.1 w1)).mono fun b hb => ?_
    by_contra hn
    exact hb ⟨rfl, hn⟩
  let Z : Set ((CallerMetadata × QuantumChart) × Fld dWin) :=
    {y | badEnds j G ((y.1.1, y.1.2.disk), y.2) ≠ 0}
  have hZ : MeasurableSet Z :=
    ((mE.comp ((measurable_fst.fst.prodMk (P231.measurable_disk.comp measurable_fst.snd)).prodMk
      measurable_snd)) (measurableSet_singleton 0)).compl
  have hmq : AEMeasurable (fun b => (callerMetadata d b s n, b.quantum s n)) M :=
    hm.prodMk hq.aemeasurable
  have hY : MeasurableSet {x : CallerMetadata × QuantumChart | badField j G (x.1, x.2.disk) = 0} :=
    (mF.comp (measurable_fst.prodMk (P231.measurable_disk.comp measurable_snd)))
      (measurableSet_singleton 0)
  have w3 : M.map (fun b => ((callerMetadata d b s n, b.quantum s n), unitScalar d b s n)) Z = 0 := by
    refine h2 (P231.bind_null (P231.measurable_pair (P231.measurable_gff.comp measurable_fst.snd)
      fun x => P231.gff_prob _) hZ (((ae_map_iff hmq hY).2 w2).mono fun x hx => ?_))
    rw [Measure.map_apply measurable_prodMk_left hZ]
    exact hx
  refine (ae_of_ae_map (hmq.prodMk hu) (measure_eq_zero_iff_ae_notMem.1 w3)).mono fun b hb => ?_
  by_contra hn
  exact hb hn

/-- The disk of the slot with source and `j`-th target. -/
def slotMarked (w : ComparisonSample) (s n j : ℕ) : S05.MarkedD :=
  (((w.1.quantum s n).disk, (w.2 s n).1), (w.2 s n).2 j)

theorem callers_event (h : S04.L4_4_limit) (hE : GeometryLaw) (hG : MeasurableSet G)
    (hf : UnitGood G) (hP : ∀ s n, CallerBirthMarginal d P s n) {Q : Measure ComparisonSample}
    (hPQ : FreshEndpointCoupling P Q) :
    ∀ᵐ w ∂Q, ∀ s n j, Present d w.1 s n →
      nsample (callerMetadata d w.1 s n, (slotMarked w s n j, unitScalar d w.1 s n)) ∈ G := by
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun n => ae_all_iff.2 fun j => ?_
  obtain ⟨hm, hu, -, -⟩ := hP s n
  have hq : Measurable fun b : ComparisonBase => b.quantum s n := P227.measurable_quantum s n
  let m' := hm.mk
  let u' := hu.mk
  let bad : ComparisonBase → ℝ≥0∞ := fun b => badEnds j G ((m' b, (b.quantum s n).disk), u' b)
  have hbad : Measurable bad :=
    (measurable_badEnds j hG).comp ((hm.measurable_mk.prodMk
      (P231.measurable_disk.comp hq)).prodMk hu.measurable_mk)
  have hmap : Measurable fun p : ComparisonBase × CallerEndpoints =>
      nsample (m' p.1, ((((p.1.quantum s n).disk, p.2.1), p.2.2 j), u' p.1)) :=
    measurable_nsample.comp ((hm.measurable_mk.comp measurable_fst).prodMk
      ((((P231.measurable_disk.comp (hq.comp measurable_fst)).prodMk measurable_snd.fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd.snd)).prodMk
          (hu.measurable_mk.comp measurable_fst)))
  let N : Set (ComparisonBase × CallerEndpoints) :=
    {p | bad p.1 = 0 ∧
      nsample (m' p.1, ((((p.1.quantum s n).disk, p.2.1), p.2.2 j), u' p.1)) ∈ Gᶜ}
  have hN : MeasurableSet N :=
    ((hbad.comp measurable_fst) (measurableSet_singleton 0)).inter (hmap hG.compl)
  have h1 := P231.ae_slot hPQ s n hN fun b => by
    by_cases hb : bad b = 0
    · exact measure_mono_null (fun e he => he.2) hb
    · exact measure_mono_null (fun e he => absurd he.1 hb) measure_empty
  have h2 : ∀ᵐ b ∂P, b ∈ {b | Present d b s n} → (callerMetadata d b s n = m' b ∧
      unitScalar d b s n = u' b) ∧
        badEnds j G ((callerMetadata d b s n, (b.quantum s n).disk), unitScalar d b s n) = 0 :=
    ae_imp_of_ae_restrict ((hm.ae_eq_mk.and hu.ae_eq_mk).and (slot_bad h hE hG hf (hP s n) j))
  rw [← hPQ.1] at h2
  filter_upwards [h1, ae_of_ae_map measurable_fst.aemeasurable h2] with w a1 a2 hs
  obtain ⟨⟨b0, b1⟩, b2⟩ := a2 hs
  by_contra hn
  refine a1 ⟨?_, ?_⟩
  · show badEnds j G ((m' w.1, _), u' w.1) = 0
    rw [← b1, ← b0]; exact b2
  · show nsample (m' w.1, (_, u' w.1)) ∈ Gᶜ
    rw [← b1, ← b0]; exact hn

/-- The branch `B` of a disk of perimeter `l` is a fine cut of perimeter one, rescaled. -/
def CallerRun (Φ : S07.CornerPath → Prop) (R : S07.CutSample → Prop) (l : ℝ) (m : S05.MarkedD)
    (B : S07.CriticalBranch) : Prop :=
  ∃ d g, (Fine Φ (d, g) ∧ R (d, g)) ∧ P230.Shifted (Real.log l) d m ∧ B = S07.cutReadout 2 (m, g)

/-- **Every caller, every target, one event.** -/
theorem callers_run (h53 : S07.P5_3) (h57 : S07.P5_7) (h44 : S04.L4_4_limit) (h56 : S44.CritMap_exists)
    (h51 : S07.L5_1) {Φ : S07.CornerPath → Prop} (hΦ : ∀ᵐ v ∂S07.uniformSplitLaw 1, Φ v)
    {R : S07.CutSample → Prop} (hR : ∀ᵐ w ∂S07.recursiveCoupling 1 0, R (rootSample w))
    (hP : ∀ s n, CallerBirthMarginal d P s n) {Q : Measure ComparisonSample}
    (hPQ : FreshEndpointCoupling P Q) :
    ∀ᵐ w ∂Q, ∀ s n j, Present d w.1 s n →
      CallerRun Φ R (callerMetadata d w.1 s n).1 (slotMarked w s n j)
        (fullBranch d w s n ((w.2 s n).2 j)) := by
  have hE : GeometryLaw := fun c x y hx hy hxy => (h57.2.2.1 c x y hx hy hxy).2.1
  obtain ⟨G, hG, hf, hr⟩ := exists_unit h53 h57 h44 h56 h51 hΦ hR
  filter_upwards [callers_event h44 hE hG hf hP hPQ] with w hw s n j hs
  obtain ⟨g', h1, h2⟩ := hr _ (hw s n j hs)
  refine ⟨_, g', h1, ⟨?_, rfl, rfl⟩, h2 (slotMarked w s n j)⟩
  show _ = IGBlueprint.shift (IGBlueprint.shift _ _) _
  rw [P130.shift_shift, neg_add_cancel, P130.shift_zero]

theorem rescaled_clock {b : ℝ≥0} (hb : 0 < b) {v w : S07.CornerPath} (h : P230.Rescaled b v w)
    (hv : ClockReadout v) : ClockReadout w := by
  have h1 : ∀ T : ℝ≥0, (T : ℝ≥0∞) < w.1 → UniformClock w T := fun T hT => by
    have e : b * (b⁻¹ * T) = T := mul_inv_cancel_left₀ hb.ne' T
    have h2 := h.clock hb (hv.1 (b⁻¹ * T) ((h.lt_life hb _).1 (by rwa [e])))
    rwa [e] at h2
  exact ⟨h1, fun F a c hac hc => elapsedClock_of hac (h1 c hc) F⟩

theorem CallerRun.rescaled {Φ : S07.CornerPath → Prop} {R : S07.CutSample → Prop} {l : ℝ} {m : S05.MarkedD}
    {B : S07.CriticalBranch} (h : CallerRun Φ R l m B) :
    ∃ v, Φ v ∧ P230.Rescaled (P230.fac (Real.log l)) v (S07.branchPath B) := by
  obtain ⟨d, g, h1, h2, rfl⟩ := h
  exact ⟨_, h1.1.path, (h1.1.good.run h2).path⟩

/-- **U6.clockReadout-callers.** -/
theorem U6_clockReadout_callers_of (h53 : CriticalFK.S07.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (h56 : CriticalFK.S44.CritMap_exists) :
    CriticalFK.S11.U6_clockReadout_callers := by
  intro d _ K U p q P hP Q _ hPQ
  have h51 := P149.L5_1_of
  have h44 : S04.L4_4_limit := P99.L4_4_limit_of P149.local_chaos P149.untilted_limit P149.vanishing_tilt
  have hz : Measurable fun u : ℝ => ((1 * u, 1 * (1 - u)) : ℝ × ℝ) := by fun_prop
  have hq : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ((1 * u, 1 * (1 - u)) : ℝ × ℝ) ∈ F04.positiveQuadrant :=
    (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht =>
      ⟨by simpa using ht.1, by simpa using ht.2⟩)
  have h := callers_run h53 h57 h44 h56 h51 (Φ := ClockReadout) (mix_readout h51 hz hq)
    (R := fun _ => True) (ae_of_all _ fun _ => trivial) hP.2.2.2.2 hPQ
  filter_upwards [h] with w hw s n j hs
  obtain ⟨v, h1, h2⟩ := (hw s n j hs).rescaled
  exact rescaled_clock (P230.fac_pos _) h2 h1

end CriticalFK.P229
