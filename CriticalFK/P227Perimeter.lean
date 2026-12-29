import CriticalFK.P227Transfer
import CriticalFK.P231Disk

/-! A present caller has a boundary of positive length: the critical disk of length 0 is
no disk with boundary length 0. (The same argument as `P230.perimeter_pos`, kept here so
that the interval files do not depend on the scaling files.) -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11 S04

theorem perimeter_ne (h : S04.L4_4_limit) {d : DepthReader} {P : Measure ComparisonBase}
    {s n : ℕ} (hP : CallerBirthMarginal d P s n) :
    ∀ᵐ b ∂P.restrict {b | Present d b s n}, rim (b.quantum s n) univ ≠ 0 := by
  obtain ⟨hm, -, h1, -⟩ := hP
  set M := P.restrict {b | Present d b s n}
  have hq : Measurable fun b : ComparisonBase => b.quantum s n := measurable_quantum s n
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
    hm.prodMk (measurable_disk.comp hq).aemeasurable
  refine (ae_of_ae_map hae (measure_eq_zero_iff_ae_notMem.1 w1)).mono fun b hb h0 => ?_
  have h2 : (callerMetadata d b s n).1 = 0 := by
    show (rim (b.quantum s n) univ).toReal = 0
    rw [h0]; rfl
  exact hb ⟨rfl, h2⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.perimeter_ne
