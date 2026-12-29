import CriticalFK.P230Law
import CriticalFK.P230Valid

/-! P230: a shifted comparison law without its constants is a comparison law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P230
open S11 S04

variable {d : DepthReader} {P : Measure ComparisonBase} {s n : ℕ}

/-- The metadata without the constant. -/
def unshM (c : ℝ) (m : CallerMetadata) : CallerMetadata := (Real.exp (-c) * m.1, m.2)

theorem measurable_unshM (c : ℝ) : Measurable (unshM c) :=
  (measurable_const.mul measurable_fst).prodMk measurable_snd

theorem metadata_unsh (a : ℕ → ℝ) (b : ComparisonBase) :
    callerMetadata d (unsh a b) s n = unshM (a s) (callerMetadata d b s n) :=
  Prod.ext (resc_mass (-a s) (b.quantum s n).disk) rfl

/-- The perimeter of a present caller is almost surely positive. -/
theorem perimeter_pos (h : S04.L4_4_limit) (hP : CallerBirthMarginal d P s n) :
    ∀ᵐ m ∂(P.restrict {b | Present d b s n}).map (fun b => callerMetadata d b s n), 0 < m.1 := by
  obtain ⟨hm, -, h1, -⟩ := hP
  set M := P.restrict {b | Present d b s n}
  have hq : Measurable fun b : ComparisonBase => b.quantum s n := P227.measurable_quantum s n
  let W : Set (CallerMetadata × DiskState) :=
    {y | y.1.1 = ((y.2.2.2 : Measure ℂ) univ).toReal ∧ y.1.1 = 0}
  have hW : MeasurableSet W :=
    (measurableSet_eq_fun measurable_fst.fst
      (P91.measurable_mass.comp measurable_snd.snd.snd).ennreal_toReal).inter
      (measurable_fst.fst (measurableSet_singleton 0))
  have w1 : M.map (fun b => (callerMetadata d b s n, (b.quantum s n).disk)) W = 0 := by
    refine h1 (P231.bind_null (P231.measurable_pair ((P101.measurable_diskLaw (Or.inr rfl)).comp
      measurable_fst) fun m => P101.disk_prob (Or.inr rfl) _) hW (ae_of_all _ fun m => ?_))
    rw [Measure.map_apply measurable_prodMk_left hW]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    by_cases hl : m.1 = 0
    · show ∀ᵐ D ∂S04.criticalDisk m.1, _
      rw [hl]
      exact (P231.zero_disk h).mono fun D hD hDW => hD (hDW.1.symm.trans hl)
    · exact ae_of_all _ fun D hD => hl hD.2
  have hae : AEMeasurable (fun b => (callerMetadata d b s n, (b.quantum s n).disk)) M :=
    hm.prodMk (P231.measurable_disk.comp hq).aemeasurable
  refine (ae_map_iff hm (measurableSet_lt measurable_const measurable_fst)).2 ?_
  refine (ae_of_ae_map hae (measure_eq_zero_iff_ae_notMem.1 w1)).mono fun b hb => ?_
  refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 => hb ⟨rfl, h0.symm⟩

theorem marginal_unsh (h : S04.L4_4_limit) (a : ℕ → ℝ) (hP : CallerBirthMarginal d P s n) :
    CallerBirthMarginal d (P.map (unsh a)) s n := by
  have hpos := perimeter_pos h hP
  obtain ⟨hm, hu, h1, h2⟩ := hP
  have eM : (P.map (unsh a)).restrict {b | Present d b s n} =
      (P.restrict {b | Present d b s n}).map (unsh a) := (embedding_unsh a).restrict_map _ _
  show AEMeasurable _ ((P.map (unsh a)).restrict {b | Present d b s n}) ∧
    AEMeasurable _ ((P.map (unsh a)).restrict {b | Present d b s n}) ∧
    ((P.map (unsh a)).restrict {b | Present d b s n}).map _ ≪
      (((P.map (unsh a)).restrict {b | Present d b s n}).map _).bind _ ∧
    ((P.map (unsh a)).restrict {b | Present d b s n}).map _ ≪
      (((P.map (unsh a)).restrict {b | Present d b s n}).map _).bind _
  rw [eM]
  set M := P.restrict {b | Present d b s n} with hM
  have hq : Measurable fun b : ComparisonBase => b.quantum s n := P227.measurable_quantum s n
  have em : (fun b => callerMetadata d b s n) ∘ unsh a =
      unshM (a s) ∘ fun b => callerMetadata d b s n := funext fun b => metadata_unsh a b
  have hΦ := (measurable_unsh a).aemeasurable (μ := M)
  have hm' : AEMeasurable (fun b => callerMetadata d b s n) (M.map (unsh a)) := by
    rw [(embedding_unsh a).aemeasurable_map_iff, em]
    exact (measurable_unshM _).comp_aemeasurable hm
  have hu' : AEMeasurable (fun b => unitScalar d b s n) (M.map (unsh a)) := by
    rw [(embedding_unsh a).aemeasurable_map_iff]; exact hu
  have e1 : (M.map (unsh a)).map (fun b => callerMetadata d b s n) =
      (M.map fun b => callerMetadata d b s n).map (unshM (a s)) := by
    rw [AEMeasurable.map_map_of_aemeasurable hm' hΦ, em,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_unshM _).aemeasurable hm]
  refine ⟨hm', hu', ?_, ?_⟩
  · have k1 : AEMeasurable (fun b => (callerMetadata d b s n, (b.quantum s n).disk)) M :=
      hm.prodMk (P231.measurable_disk.comp hq).aemeasurable
    have k2 : AEMeasurable (fun b => (callerMetadata d b s n, (b.quantum s n).disk))
        (M.map (unsh a)) := hm'.prodMk (P231.measurable_disk.comp hq).aemeasurable
    have hT : Measurable (Prod.map (unshM (a s)) (resc (-a s))) :=
      (measurable_unshM _).prodMap (measurable_resc _)
    have e2 : (fun b => (callerMetadata d b s n, (b.quantum s n).disk)) ∘ unsh a =
        Prod.map (unshM (a s)) (resc (-a s)) ∘
          fun b => (callerMetadata d b s n, (b.quantum s n).disk) :=
      funext fun b => Prod.ext (metadata_unsh a b) rfl
    have hκ := P231.measurable_pair ((P101.measurable_diskLaw (Or.inr rfl)).comp
      (measurable_fst : Measurable (Prod.fst : CallerMetadata → ℝ)))
      fun m => P101.disk_prob (Or.inr rfl) _
    have h3 := map_mixture (μ := M.map fun b => callerMetadata d b s n)
      (κ := fun m => S04.criticalDisk m.1) (κ' := fun m => S04.criticalDisk m.1)
      (measurable_unshM (a s)) (measurable_resc (-a s)) hκ hκ
      (hpos.mono fun m hm0 => criticalDisk_resc h hm0 (-a s))
    rw [AEMeasurable.map_map_of_aemeasurable k2 hΦ, e2,
      ← AEMeasurable.map_map_of_aemeasurable hT.aemeasurable k1, e1]
    exact h3 ▸ h1.map hT
  · have k0 : AEMeasurable (fun b => (callerMetadata d b s n, b.quantum s n)) M :=
      hm.prodMk hq.aemeasurable
    have k0' : AEMeasurable (fun b => (callerMetadata d b s n, b.quantum s n)) (M.map (unsh a)) :=
      hm'.prodMk hq.aemeasurable
    have hT0 : Measurable (Prod.map (unshM (a s)) (unshQ (a s))) :=
      (measurable_unshM _).prodMap (measurable_unshQ _)
    have hT : Measurable (Prod.map (Prod.map (unshM (a s)) (unshQ (a s)))
      (id : Fld dWin → Fld dWin)) := hT0.prodMap measurable_id
    have e2 : (fun b => (callerMetadata d b s n, b.quantum s n)) ∘ unsh a =
        Prod.map (unshM (a s)) (unshQ (a s)) ∘ fun b => (callerMetadata d b s n, b.quantum s n) :=
      funext fun b => Prod.ext (metadata_unsh a b) rfl
    have e3 : (fun b => ((callerMetadata d b s n, b.quantum s n), unitScalar d b s n)) ∘ unsh a =
        Prod.map (Prod.map (unshM (a s)) (unshQ (a s))) (id : Fld dWin → Fld dWin) ∘
          fun b => ((callerMetadata d b s n, b.quantum s n), unitScalar d b s n) :=
      funext fun b => Prod.ext (congrFun e2 b) (unsh_scalar d a b s n)
    have hκ : Measurable fun x : CallerMetadata × QuantumChart =>
        (gffLaw dWin (fun _ => x.1.2)).map (Prod.mk x) :=
      P231.measurable_pair (P231.measurable_gff.comp measurable_fst.snd) fun x => P231.gff_prob _
    have h3 := map_mixture (μ := M.map fun b => (callerMetadata d b s n, b.quantum s n))
      (κ := fun x : CallerMetadata × QuantumChart => gffLaw dWin (fun _ => x.1.2))
      (κ' := fun x : CallerMetadata × QuantumChart => gffLaw dWin (fun _ => x.1.2))
      hT0 (measurable_id : Measurable (id : Fld dWin → Fld dWin)) hκ hκ
      (ae_of_all _ fun x => (Measure.map_id).symm)
    have e4 : (M.map (unsh a)).map (fun b => (callerMetadata d b s n, b.quantum s n)) =
        (M.map fun b => (callerMetadata d b s n, b.quantum s n)).map
          (Prod.map (unshM (a s)) (unshQ (a s))) := by
      rw [AEMeasurable.map_map_of_aemeasurable k0' hΦ, e2,
        ← AEMeasurable.map_map_of_aemeasurable hT0.aemeasurable k0]
    rw [AEMeasurable.map_map_of_aemeasurable (k0'.prodMk hu') hΦ, e3,
      ← AEMeasurable.map_map_of_aemeasurable hT.aemeasurable (k0.prodMk hu), e4]
    exact h3 ▸ h2.map hT

/-- **The comparison without constants.** -/
theorem comparison_unsh (h : S04.L4_4_limit) {K : Set ℂ} {U : Window} {p q : Sph} {a : ℕ → ℝ}
    (hP : ShiftedComparisonLaw d K U p q a P) : ComparisonLaw d K U p q (P.map (unsh a)) := by
  obtain ⟨h0, hK, ⟨κ, h1, h2⟩, h3, h4⟩ := hP
  have hs : Measurable ComparisonBase.scalar :=
    (comap_measurable fun b : ComparisonBase => (b.scalar, b.liouville, b.roots, b.quantum)).fst
  refine ⟨(Measure.isProbabilityMeasure_map_iff (measurable_unsh a).aemeasurable).2 h0, hK,
    ⟨κ, h1, ?_⟩, ?_, fun s n => marginal_unsh h a (h4 s n)⟩
  · rw [Measure.map_map hs (measurable_unsh a), ← h2]; rfl
  · rw [(embedding_unsh a).ae_map_iff]
    exact h3.mono fun b hb => ⟨hb.1, hb.2.1, fun s n hn => valid_unsh a (hb.2.2 s n hn)⟩

end CriticalFK.P230
