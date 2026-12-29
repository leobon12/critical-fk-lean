import CriticalFK.P231Critical
import CriticalFK.P88Main
import CriticalFK.P110Label
import CriticalFK.P104Test

/-! P231: "the boundary measure is the intrinsic one" is a measurable root-invariant and
mark-invariant test, and it holds almost surely for the critical disk of any length. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S05
open IGBlueprint (dWin points)
open S04 (DiskAut autMap autInv intrinsicGood intrinsicDiskBoundary)

theorem measurable_unit : Measurable (unitField 2) :=
  (measurable_chg 2 P104.conf_strip).comp measurable_fst

theorem measurableSet_intr : MeasurableSet {D : S04.DiskState | Intr D} := by
  obtain ⟨h1, -, -⟩ := P88.intrinsic_clauses (γ := 2) le_rfl
  obtain ⟨T, hT, mT, eT⟩ := P88.exists_test (X := ℂ)
  have e : {D : S04.DiskState | Intr D} = (unitField 2 ⁻¹' intrinsicGood 2) ∩
      ⋂ B ∈ T, {D | P88.intrinsic 2 (unitField 2 D) B = (D.2.2 : Measure ℂ) B} := by
    ext D
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨h2, fun B _ => ?_⟩
      rw [← (P88.intrinsic_to le_rfl h2).2, h3]
    · rintro ⟨h2, h3⟩
      have h4 := (P88.intrinsic_to (γ := 2) le_rfl h2).2
      have h5 : IsFiniteMeasure (P88.intrinsic 2 (unitField 2 D)) := by rw [← h4]; exact h2.2.1
      exact ⟨h2, by rw [h4]; exact eT _ _ h5 h3⟩
  rw [e]
  refine (measurable_unit h1).inter (MeasurableSet.biInter hT fun B hB => ?_)
  exact measurableSet_eq_fun
    ((Measure.measurable_coe (mT B hB)).comp ((P88.measurable_essential 2).2.comp measurable_unit))
    ((Measure.measurable_coe (mT B hB)).comp (measurable_subtype_coe.comp measurable_snd.snd))

/-- The property is carried by automorphisms which carry field and boundary measure. -/
theorem Intr.move {D D' : S04.DiskState} (h : Intr D) {θ : DiskAut}
    (hs : (D'.2.2 : Measure ℂ) S04.boundaryCircleᶜ = 0)
    (e : unitField 2 D' = chg 2 dWin (autMap θ) (unitField 2 D))
    (hb : (D.2.2 : Measure ℂ) = (D'.2.2 : Measure ℂ).map (autMap θ)) : Intr D' := by
  have h1 := (P88.intrinsic_clauses le_rfl).2.2 _ h.mem θ
  have e' : unitField 2 D' = S04.autField 2 θ (unitField 2 D) := e
  rw [← e'] at h1
  refine ⟨h1.1, ?_⟩
  rw [h1.2, h.eq, hb, Measure.map_map (P88.measurable_autInv θ) (P88.measurable_autMap θ)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  have h2 : ∀ᵐ z ∂(D'.2.2 : Measure ℂ), z ∈ S04.boundaryCircle := by rw [ae_iff]; exact hs
  exact h2.mono fun z hz => P88.autInv_autMap θ (le_of_eq (show ‖z‖ = 1 from hz))

theorem intr_iff {D D' : S04.DiskState} {f : ℂ → ℂ} (hD : DiskDataSupported D)
    (hD' : DiskDataSupported D') (hf : ConfOnto f dWin dWin)
    (hc : ContinuousOn f (Metric.closedBall 0 1))
    (e : unitField 2 D' = chg 2 dWin f (unitField 2 D))
    (hb : (D.2.2 : Measure ℂ) = (D'.2.2 : Measure ℂ).map f) : Intr D ↔ Intr D' := by
  obtain ⟨θ, hθ⟩ := P104.exists_aut hf hc
  have hae : ∀ᵐ z ∂(D'.2.2 : Measure ℂ), z ∈ S04.boundaryCircle := by rw [ae_iff]; exact hD'.2
  have hb1 : (D.2.2 : Measure ℂ) = (D'.2.2 : Measure ℂ).map (autMap θ) := by
    rw [hb]
    exact Measure.map_congr (hae.mono fun z hz =>
      hθ (mem_closedBall_zero_iff.2 (le_of_eq (show ‖z‖ = 1 from hz))))
  have e1 : unitField 2 D' = chg 2 dWin (autMap θ) (unitField 2 D) := by
    rw [e]
    exact S03S2.chg_congr' 2 (fun z hz => hθ (mem_closedBall_zero_iff.2 (P88.mem_disk.1 hz).le)) _
  refine ⟨fun h => h.move hD'.2 e1 hb1, fun h => ?_⟩
  refine h.move (θ := P88.autI θ) hD.2 ?_ ?_
  · rw [e1, chg_comp 2 (P88.conf_aut θ) (P88.conf_aut (P88.autI θ))]
    refine ((S03S2.chg_congr' 2 (fun z hz => ?_) _).trans (chg_id 2 _)).symm
    exact P88.autMap_autI θ (P88.mem_disk.1 hz).le
  · rw [hb1, Measure.map_map (P88.measurable_autMap _) (P88.measurable_autMap θ)]
    symm
    refine (Measure.map_congr ?_).trans Measure.map_id
    exact hae.mono fun z hz => P88.autI_autMap θ (le_of_eq (show ‖z‖ = 1 from hz))

/-- The test of the cut disks. -/
def rootTest (d : S05.D) : ℝ≥0∞ := if Intr d.1 then 0 else 1
/-- The test of the remaining disks. -/
def markTest (d : MarkedD) : ℝ≥0∞ := if Intr d.1.1 then 0 else 1

theorem measurable_rootTest : Measurable rootTest :=
  Measurable.ite (measurable_fst measurableSet_intr) measurable_const measurable_const
theorem measurable_markTest : Measurable markTest :=
  Measurable.ite (measurable_fst.fst measurableSet_intr) measurable_const measurable_const
theorem rootTest_le (d : S05.D) : rootTest d ≤ 1 := by unfold rootTest; split_ifs <;> simp
theorem markTest_le (d : MarkedD) : markTest d ≤ 1 := by unfold markTest; split_ifs <;> simp
theorem rootTest_zero {d : S05.D} : rootTest d = 0 ↔ Intr d.1 := by
  unfold rootTest; split_ifs with h <;> simp [h]
theorem markTest_zero {d : MarkedD} : markTest d = 0 ↔ Intr d.1.1 := by
  unfold markTest; split_ifs with h <;> simp [h]

theorem rootTest_invariant : RootInvariant 2 rootTest := by
  intro d d' f hd hd' hf hc hr _ hb
  have e : unitField 2 d'.1 = chg 2 dWin f (unitField 2 d.1) := by
    have h := hr; unfold rootSurface Srf.pull at h
    simp only [Srf.mk.injEq, heq_eq_eq, true_and] at h
    exact h.1
  unfold rootTest
  rw [propext (intr_iff hd hd' hf hc e hb)]

theorem markTest_invariant : MarkInvariant 2 markTest := by
  intro d d' f hd hd' hf hc hr _ hb
  have e : unitField 2 d'.1.1 = chg 2 dWin f (unitField 2 d.1.1) := by
    have h := hr; unfold markedSurface Srf.pull at h
    simp only [Srf.mk.injEq, heq_eq_eq, true_and] at h
    exact h.1
  unfold markTest
  rw [propext (intr_iff hd hd' hf hc e hb)]

theorem ae_intr (hL : S04.L4_4_limit) (hI : S04.U4_3_intrinsic_version) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ D ∂S04.criticalDisk l, Intr D := by
  have h := P110.ae_good (γ := 2) hL hI (Or.inr rfl) hl
  have hm : Measurable (S04.diskState 2) := P101.measurable_diskState 2
  unfold P110.stripLaw at h
  have h1 := ae_of_ae_map (P110.measurable_field 2 l).aemeasurable h
  have h2 : ∀ᵐ ω ∂S04.shapeLaw 2, Intr (S04.diskState 2 (S04.diskField 2 l ω)) :=
    h1.mono fun ω hω => ⟨hω.mem, hω.eq⟩
  exact (ae_map_iff (hm.comp (P110.measurable_field 2 l)).aemeasurable measurableSet_intr).2 h2

end CriticalFK.P231
