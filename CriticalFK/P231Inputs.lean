import CriticalFK.P231Disk
import CriticalFK.P231Cut
import CriticalFK.P227Measurable

/-! P231, part (3): the input of every slot of the comparison experiment has the null sets
of the critical inputs. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S11

theorem measurable_disk : Measurable QuantumChart.disk :=
  (comap_measurable (fun q : QuantumChart => (q.disk, q.chart))).fst

/-- Null events of the ends of one caller. -/
theorem ae_slot {P : Measure ComparisonBase} {Q : Measure ComparisonSample}
    (hQ : FreshEndpointCoupling P Q) (s n : ℕ) {N : Set (ComparisonBase × CallerEndpoints)}
    (hN : MeasurableSet N) (h : ∀ b, callerEndpointLaw b s n {e | (b, e) ∈ N} = 0) :
    ∀ᵐ w ∂Q, (w.1, w.2 s n) ∉ N := by
  have hN' : MeasurableSet {p : ComparisonBase × (ℕ → CallerEndpoints) | (p.1, p.2 n) ∈ N} :=
    (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)) hN
  have hm : Measurable fun w : ComparisonSample => (w.1, w.2 s) :=
    measurable_fst.prodMk ((measurable_pi_apply s).comp measurable_snd)
  have h0 : Q.map (fun w => (w.1, w.2 s)) {p | (p.1, p.2 n) ∈ N} = 0 := by
    rw [hQ.2 s]
    have hp : ∀ b : ComparisonBase, ∀ k, IsProbabilityMeasure (callerEndpointLaw b s k) :=
      fun b k => P227.endpointLaw_prob 0 _
    have hk : Measurable fun b : ComparisonBase => Measure.infinitePi (callerEndpointLaw b s) :=
      P227.measurable_infinitePi (ν := fun k b => callerEndpointLaw b s k)
        (fun k => P227.measurable_endpointLaw 0 (measurable_subtype_coe.comp
          (measurable_disk.comp (P227.measurable_quantum s k)).snd.snd)) fun k b => hp b k
    refine bind_null (measurable_pair hk fun b => inferInstance) hN' (ae_of_all _ fun b => ?_)
    rw [Measure.map_apply measurable_prodMk_left hN']
    have hev : (Measure.infinitePi (callerEndpointLaw b s)).map (fun e => e n) =
      callerEndpointLaw b s n := Measure.infinitePi_map_eval _ n
    have h1 := h b
    have hNb : MeasurableSet {e | (b, e) ∈ N} := measurable_prodMk_left hN
    rw [← hev, Measure.map_apply (measurable_pi_apply n) hNb] at h1
    exact h1
  rw [Measure.map_apply hm hN'] at h0
  exact measure_eq_zero_iff_ae_notMem.1 h0

variable {c : ℝ} {G : Set (S05.MarkedD × Fld dWin)}

/-- Probability of bad ends, given the disk and the field. -/
def badEnds (j : ℕ) (G : Set (S05.MarkedD × Fld dWin)) (x : S04.DiskState × Fld dWin) : ℝ≥0∞ :=
  P227.endpointLaw 0 (x.1.2.2 : Measure ℂ) {e | (((x.1, e.1), e.2 j), x.2) ∈ Gᶜ}

theorem measurable_badEnds (j : ℕ) (hG : MeasurableSet G) : Measurable (badEnds j G) := by
  have hν : Measurable fun x : S04.DiskState × Fld dWin => (x.1.2.2 : Measure ℂ) :=
    measurable_subtype_coe.comp measurable_fst.snd.snd
  have hS : MeasurableSet {p : (S04.DiskState × Fld dWin) × CallerEndpoints |
      (((p.1.1, p.2.1), p.2.2 j), p.1.2) ∈ Gᶜ} :=
    (((measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd.snd)).prodMk measurable_fst.snd) hG.compl
  exact Kernel.measurable_kernel_prodMk_left (κ := P227.endpointKernel 0 hν) hS

/-- Probability of a field with bad ends, given the disk. -/
def badField (c : ℝ) (j : ℕ) (G : Set (S05.MarkedD × Fld dWin)) (D : S04.DiskState) : ℝ≥0∞ :=
  gffLaw dWin (fun _ => c) {u | badEnds j G (D, u) ≠ 0}

theorem measurable_badField (j : ℕ) (hG : MeasurableSet G) : Measurable (badField c j G) :=
  measurable_measure_prodMk_left
    (measurable_badEnds j hG (measurableSet_singleton 0)).compl

/-- **One slot.** -/
theorem slot_null (h : S04.L4_4_limit) (hG : MeasurableSet G)
    (hf : ∀ z ∈ F04.positiveQuadrant, ∀ᵐ x ∂S07.signedInputLaw z c, x ∈ G)
    {d : DepthReader} {P : Measure ComparisonBase} {s n : ℕ}
    (hP : CallerBirthMarginal d P s n) (j : ℕ) :
    ∀ᵐ b ∂P.restrict {b | Present d b s n}, (callerMetadata d b s n).2 = c →
      badEnds j G ((b.quantum s n).disk, unitScalar d b s n) = 0 := by
  obtain ⟨hm, hu, h1, h2⟩ := hP
  set M := P.restrict {b | Present d b s n}
  have hq : Measurable fun b : ComparisonBase => b.quantum s n := P227.measurable_quantum s n
  have mE := measurable_badEnds j hG
  have mF := measurable_badField (c := c) j hG
  let W : Set (CallerMetadata × S04.DiskState) :=
    {y | y.1.1 = ((y.2.2.2 : Measure ℂ) univ).toReal ∧ y.1.2 = c ∧ badField c j G y.2 ≠ 0}
  have hW : MeasurableSet W :=
    (measurableSet_eq_fun measurable_fst.fst
      (P91.measurable_mass.comp measurable_snd.snd.snd).ennreal_toReal).inter
      ((measurable_fst.snd (measurableSet_singleton c)).inter
        ((mF.comp measurable_snd) (measurableSet_singleton 0)).compl)
  have w1 : M.map (fun b => (callerMetadata d b s n, (b.quantum s n).disk)) W = 0 := by
    refine h1 (bind_null (measurable_pair ((P101.measurable_diskLaw (Or.inr rfl)).comp
      measurable_fst) fun m => P101.disk_prob (Or.inr rfl) _) hW (ae_of_all _ fun m => ?_))
    rw [Measure.map_apply measurable_prodMk_left hW]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    rcases lt_trichotomy m.1 0 with hl | hl | hl
    · exact ae_of_all _ fun D hD => absurd (hD.1 ▸ hl) (not_lt.2 ENNReal.toReal_nonneg)
    · show ∀ᵐ D ∂S04.criticalDisk m.1, _
      rw [hl]
      exact (zero_disk h).mono fun D hD hDW => hD (hDW.1.symm.trans hl)
    · refine (sampled_field h hG hf hl j).mono fun D hD hDW => hDW.2.2 ?_
      exact hD
  have w2 : ∀ᵐ b ∂M, (callerMetadata d b s n).2 = c →
      badField c j G (b.quantum s n).disk = 0 := by
    have hae : AEMeasurable (fun b => (callerMetadata d b s n, (b.quantum s n).disk)) M :=
      hm.prodMk (measurable_disk.comp hq).aemeasurable
    refine (ae_of_ae_map hae (measure_eq_zero_iff_ae_notMem.1 w1)).mono fun b hb hc => ?_
    by_contra hn
    exact hb ⟨rfl, hc, hn⟩
  let Z : Set ((CallerMetadata × QuantumChart) × Fld dWin) :=
    {y | y.1.1.2 = c ∧ badEnds j G (y.1.2.disk, y.2) ≠ 0}
  have hZ : MeasurableSet Z :=
    (measurable_fst.fst.snd (measurableSet_singleton c)).inter
      ((mE.comp ((measurable_disk.comp measurable_fst.snd).prodMk measurable_snd))
        (measurableSet_singleton 0)).compl
  have hmq : AEMeasurable (fun b => (callerMetadata d b s n, b.quantum s n)) M :=
    hm.prodMk hq.aemeasurable
  have hY : MeasurableSet {x : CallerMetadata × QuantumChart |
      x.1.2 = c → badField c j G x.2.disk = 0} := by
    have e : {x : CallerMetadata × QuantumChart | x.1.2 = c → badField c j G x.2.disk = 0} =
        {x | x.1.2 = c}ᶜ ∪ {x | badField c j G x.2.disk = 0} := by
      ext x; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
    rw [e]
    exact (measurable_fst.snd (measurableSet_singleton c)).compl.union
      ((mF.comp (measurable_disk.comp measurable_snd)) (measurableSet_singleton 0))
  have w3 : M.map (fun b => ((callerMetadata d b s n, b.quantum s n), unitScalar d b s n)) Z = 0 := by
    refine h2 (bind_null (measurable_pair (measurable_gff.comp measurable_fst.snd)
      fun x => gff_prob _) hZ (((ae_map_iff hmq hY).2 w2).mono fun x hx => ?_))
    rw [Measure.map_apply measurable_prodMk_left hZ]
    by_cases hc : x.1.2 = c
    · have h3 := hx hc
      show gffLaw dWin (fun _ => x.1.2) _ = 0
      rw [hc]
      exact measure_mono_null (fun u hu => hu.2) h3
    · exact measure_mono_null (fun u hu => absurd hu.1 hc) measure_empty
  refine (ae_of_ae_map (hmq.prodMk hu) (measure_eq_zero_iff_ae_notMem.1 w3)).mono fun b hb hc => ?_
  by_contra hn
  exact hb ⟨hc, hn⟩

theorem CallerInputs_marked (h : S04.L4_4_limit) {d : DepthReader}
    {P : Measure ComparisonBase} (hP : ∀ s n, CallerBirthMarginal d P s n)
    {Q : Measure ComparisonSample} (hPQ : FreshEndpointCoupling P Q)
    (hG : MeasurableSet G)
    (hf : ∀ z ∈ F04.positiveQuadrant, ∀ᵐ x ∂S07.signedInputLaw z c, x ∈ G) :
    ∀ᵐ w ∂Q, ∀ s n j, Present d w.1 s n →
      (slotCaller d w.1 s n).node.mean * S10.heightGap = c →
      (((((w.1.quantum s n).disk, (w.2 s n).1), (w.2 s n).2 j), unitScalar d w.1 s n) :
        S05.MarkedD × Fld dWin) ∈ G := by
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun n => ae_all_iff.2 fun j => ?_
  obtain ⟨hm, hu, -, -⟩ := hP s n
  have hq : Measurable fun b : ComparisonBase => b.quantum s n := P227.measurable_quantum s n
  let m' := hm.mk
  let u' := hu.mk
  let bad : ComparisonBase → ℝ≥0∞ := fun b => badEnds j G ((b.quantum s n).disk, u' b)
  have hbad : Measurable bad :=
    (measurable_badEnds j hG).comp ((measurable_disk.comp hq).prodMk hu.measurable_mk)
  let N : Set (ComparisonBase × CallerEndpoints) :=
    {p | bad p.1 = 0 ∧ ((((p.1.quantum s n).disk, p.2.1), p.2.2 j), u' p.1) ∈ Gᶜ}
  have hmap : Measurable fun p : ComparisonBase × CallerEndpoints =>
      (((((p.1.quantum s n).disk, p.2.1), p.2.2 j), u' p.1) : S05.MarkedD × Fld dWin) :=
    (((measurable_disk.comp (hq.comp measurable_fst)).prodMk measurable_snd.fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd.snd)).prodMk
        (hu.measurable_mk.comp measurable_fst)
  have hN : MeasurableSet N :=
    ((hbad.comp measurable_fst) (measurableSet_singleton 0)).inter (hmap hG.compl)
  have h1 := ae_slot hPQ s n hN fun b => by
    by_cases hb : bad b = 0
    · exact measure_mono_null (fun e he => he.2) hb
    · exact measure_mono_null (fun e he => absurd he.1 hb) measure_empty
  have h2 : ∀ᵐ b ∂P, b ∈ {b | Present d b s n} → unitScalar d b s n = u' b ∧
      ((callerMetadata d b s n).2 = c →
        badEnds j G ((b.quantum s n).disk, unitScalar d b s n) = 0) :=
    ae_imp_of_ae_restrict (hu.ae_eq_mk.and (slot_null h hG hf (hP s n) j))
  rw [← hPQ.1] at h2
  filter_upwards [h1, ae_of_ae_map measurable_fst.aemeasurable h2] with w a1 a2 hs hc
  obtain ⟨b1, b2⟩ := a2 hs
  by_contra hn
  refine a1 ⟨?_, ?_⟩
  · show badEnds j G _ = 0
    rw [← b1]; exact b2 hc
  · show _ ∈ Gᶜ
    rw [← b1]; exact hn

/-- **Part (3).** -/
theorem CallerInputs_of (h : S04.L4_4_limit) : CallerInputs := by
  intro d K U p q P hP Q _ hPQ c
  refine ⟨fun G hG hf => ?_, fun G hG hf => CallerInputs_marked h hP.2.2.2.2 hPQ hG hf⟩
  have hm : Measurable fun x : S05.MarkedD × Fld dWin => (x.1.1, x.2) :=
    measurable_fst.fst.prodMk measurable_snd
  have h1 := CallerInputs_marked (c := c) h hP.2.2.2.2 hPQ (hm hG) fun z hz => by
    have h2 := hf (S05.total z) (add_pos hz.1 hz.2)
    have h3 : (S07.signedInputLaw z c).map (fun x => (x.1.1, x.2)) =
        (S05.K 2 (S05.total z)).prod (gffLaw dWin (fun _ => c)) := by
      have : IsProbabilityMeasure (S05.J 2 z) := 
        P101.J_prob h (Or.inr rfl) (add_pos hz.1 hz.2) (z.1 / S05.total z)
      have h4 := Measure.map_prod_map (S05.J 2 z) (gffLaw dWin (fun _ => c)) measurable_fst
        measurable_id
      rw [Measure.map_id, P91.prescribed_fst] at h4
      exact h4.symm
    rw [← h3] at h2
    exact ae_of_ae_map hm.aemeasurable h2
  exact h1.mono fun w hw s n hs hc => hw s n 0 hs hc

end CriticalFK.P231
