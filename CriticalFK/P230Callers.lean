import CriticalFK.P229UnitB
import CriticalFK.P230Unshift

/-! P230: every slot of the comparison has a good run. The event at perimeter one is
`P229.exists_unit`; perimeter and constant of a caller are random. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P230
open S11 S04
open P229 (nsample badEnds badField UnitGood GeometryLaw)

variable {G : Set S07.CutSample} {d : DepthReader} {P : Measure ComparisonBase} {s n : ℕ}

/-- **One slot.** -/
theorem slot_null (h : S04.L4_4_limit) (hE : GeometryLaw) (hG : MeasurableSet G) (hf : UnitGood G)
    (hP : CallerBirthMarginal d P s n) (j : ℕ) :
    ∀ᵐ b ∂P.restrict {b | Present d b s n},
      badEnds j G ((callerMetadata d b s n, (b.quantum s n).disk), unitScalar d b s n) = 0 := by
  obtain ⟨hm, hu, h1, h2⟩ := hP
  set M := P.restrict {b | Present d b s n}
  have hq : Measurable fun b : ComparisonBase => b.quantum s n := P227.measurable_quantum s n
  have mE := P229.measurable_badEnds j hG
  have mF := P229.measurable_badField j hG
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
    · exact (P229.all_perimeters h hE hG hf j hl m.2).mono fun D hD hDW => hDW.2 hD
  have w2 : ∀ᵐ b ∂M, badField j G (callerMetadata d b s n, (b.quantum s n).disk) = 0 := by
    have hae : AEMeasurable (fun b => (callerMetadata d b s n, (b.quantum s n).disk)) M :=
      hm.prodMk (P231.measurable_disk.comp hq).aemeasurable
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

theorem callers_mem (h : S04.L4_4_limit) (hE : GeometryLaw) (hG : MeasurableSet G)
    (hf : UnitGood G) (hP : ∀ s n, CallerBirthMarginal d P s n)
    {Q : Measure ComparisonSample} (hPQ : FreshEndpointCoupling P Q) :
    ∀ᵐ w ∂Q, ∀ s n j, Present d w.1 s n →
      nsample (callerMetadata d w.1 s n, (slotMarks w s n j, unitScalar d w.1 s n)) ∈ G := by
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun n => ae_all_iff.2 fun j => ?_
  obtain ⟨hm, hu, -, -⟩ := hP s n
  have hq : Measurable fun b : ComparisonBase => b.quantum s n := P227.measurable_quantum s n
  let m' := hm.mk
  let u' := hu.mk
  have hm' : Measurable m' := hm.measurable_mk
  have hu' : Measurable u' := hu.measurable_mk
  let bad : ComparisonBase → ℝ≥0∞ := fun b => badEnds j G ((m' b, (b.quantum s n).disk), u' b)
  have hbad : Measurable bad := (P229.measurable_badEnds j hG).comp
    ((hm'.prodMk (P231.measurable_disk.comp hq)).prodMk hu')
  let N : Set (ComparisonBase × CallerEndpoints) :=
    {p | bad p.1 = 0 ∧
      nsample (m' p.1, ((((p.1.quantum s n).disk, p.2.1), p.2.2 j), u' p.1)) ∈ Gᶜ}
  have hmap : Measurable fun p : ComparisonBase × CallerEndpoints =>
      nsample (m' p.1, ((((p.1.quantum s n).disk, p.2.1), p.2.2 j), u' p.1)) :=
    P229.measurable_nsample.comp ((hm'.comp measurable_fst).prodMk
      ((((P231.measurable_disk.comp (hq.comp measurable_fst)).prodMk measurable_snd.fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd.snd)).prodMk (hu'.comp measurable_fst)))
  have hN : MeasurableSet N :=
    ((hbad.comp measurable_fst) (measurableSet_singleton 0)).inter (hmap hG.compl)
  have h1 := P231.ae_slot hPQ s n hN fun b => by
    by_cases hb : bad b = 0
    · exact measure_mono_null (fun e he => he.2) hb
    · exact measure_mono_null (fun e he => absurd he.1 hb) measure_empty
  have h2 : ∀ᵐ b ∂P, b ∈ {b | Present d b s n} → (callerMetadata d b s n = m' b ∧
      unitScalar d b s n = u' b) ∧ badEnds j G
        ((callerMetadata d b s n, (b.quantum s n).disk), unitScalar d b s n) = 0 :=
    ae_imp_of_ae_restrict ((hm.ae_eq_mk.and hu.ae_eq_mk).and (slot_null h hE hG hf (hP s n) j))
  rw [← hPQ.1] at h2
  filter_upwards [h1, ae_of_ae_map measurable_fst.aemeasurable h2] with w a1 a2 hs
  obtain ⟨⟨b0, b1⟩, b2⟩ := a2 hs
  by_contra hn
  refine a1 ⟨?_, ?_⟩
  · show badEnds j G _ = 0
    rw [← b0, ← b1]; exact b2
  · show _ ∈ Gᶜ
    rw [← b0, ← b1]; exact hn

/-- **All slots are good.** From P5.3, P5.7, L4.4, L5.6a, L5.1. -/
theorem slots_good (h53 : S07.P5_3) (h57 : S07.P5_7) (h44 : S04.L4_4_limit) (h56 : S44.CritMap_exists)
    (h51 : S07.L5_1) (hP : ∀ s n, CallerBirthMarginal d P s n) {Q : Measure ComparisonSample}
    (hPQ : FreshEndpointCoupling P Q) :
    ∀ᵐ w ∂Q, ∀ s n j, Present d w.1 s n → SlotGood d w s n j := by
  have hE : GeometryLaw := fun c x y hx hy hxy => (h57.2.2.1 c x y hx hy hxy).2.1
  have hz : Measurable fun u : ℝ => ((1 * u, 1 * (1 - u)) : ℝ × ℝ) := by fun_prop
  have hq : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ((1 * u, 1 * (1 - u)) : ℝ × ℝ) ∈ F04.positiveQuadrant :=
    (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht =>
      ⟨by simpa using ht.1, by simpa using ht.2⟩)
  obtain ⟨G, hG, hU, hF⟩ := P229.exists_unit h53 h57 h44 h56 h51
    (P229.mix_readout (m := volume.restrict (Ioo (0 : ℝ) 1)) h51 hz hq)
    (R := fun _ => True) (ae_of_all _ fun _ => trivial)
  filter_upwards [callers_mem h44 hE hG hU hP hPQ] with w hw s n j hs
  obtain ⟨g, ⟨hg, -⟩, e⟩ := hF _ (hw s n j hs)
  -- undo the normalization
  let l : ℝ := (callerMetadata d w.1 s n).1
  let m₁ : S05.MarkedD :=
    ((P229.norm l (w.1.quantum s n).disk, (w.2 s n).1), (w.2 s n).2 j)
  have hg' : Good m₁ g := hg.good
  have hsh : Shifted (Real.log l) m₁ (slotMarks w s n j) := by
    refine ⟨?_, rfl, rfl⟩
    show (w.1.quantum s n).disk.1 = shift (shift (w.1.quantum s n).disk.1 (-Real.log l)) (Real.log l)
    rw [P130.shift_shift, neg_add_cancel, P130.shift_zero]
  have hr := hg'.run hsh
  have eB : fullBranch d w s n ((w.2 s n).2 j) = S07.cutReadout 2 (slotMarks w s n j, g) := e _
  refine ⟨⟨g, hg'.shift hsh, e⟩, ?_⟩
  rw [eB]
  intro T hT
  obtain ⟨T, rfl⟩ : ∃ T', T = fac (Real.log l) * T' :=
    ⟨_, (mul_inv_cancel_left₀ (fac_pos _).ne' T).symm⟩
  exact hr.path.clock (fac_pos _) (hg.path.1 T ((hr.path.lt_life (fac_pos _) T).1 hT))

end CriticalFK.P230
