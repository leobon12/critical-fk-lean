import CriticalFK.P607Disk
import CriticalFK.P189Borel
import CriticalFK.P430Exch

/-! P625: full boundary regularity under area marking, and the marked disk chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P625
open S04 S49 P88 P468

/-- The half-plane reading of a disk state. -/
def halfDisk (d : DiskState) : HField := chg 2 hWin Complex.log d.1

theorem standard_diskState : StandardBorelSpace DiskState := by
  have := P189.finite_standard (X := ℂ)
  have : StandardBorelSpace StripField := LQGMetric.standardBorelSpace_distOn _
  exact inferInstanceAs (StandardBorelSpace (StripField × FiniteMeasure ℂ × FiniteMeasure ℂ))

/-- A measurable full set of disk states with good boundary in both half-plane charts. -/
theorem disk_good_set {l : ℝ} (hl : 0 < l) :
    ∃ A : Set DiskState, MeasurableSet A ∧
      (∀ d ∈ A, CriticalBoundaryFull2 (halfDisk d)) ∧
      ∀ᵐ d ∂diskLaw 2 l, d ∈ A := by
  let N := toMeasurable (diskHalfLaw 2 l) {h | ¬ CriticalBoundaryFull2 h}
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN : diskHalfLaw 2 l N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 (critical_disk_full_boundary hl)
  have hgood : ∀ h ∈ Nᶜ, CriticalBoundaryFull2 h := by
    intro h hh
    by_contra hn
    exact hh (subset_toMeasurable _ _ hn)
  have mg : Measurable halfDisk := (MoT.measurable_chg 2 MoT.S06P9.conf_log).comp measurable_fst
  refine ⟨halfDisk ⁻¹' Nᶜ, mg mN.compl, fun d hd => hgood _ hd, ?_⟩
  have hn : ∀ᵐ h ∂diskHalfLaw 2 l, h ∈ Nᶜ := measure_eq_zero_iff_ae_notMem.1 hN
  have hs := ae_of_ae_map (measurable_halfSample 2 l).aemeasurable hn
  unfold diskLaw
  apply (ae_map_iff ((P101.measurable_state 2).comp measurable_prodMk_left).aemeasurable
    (mg mN.compl)).2
  exact hs

/-- Area marking preserves the common good-boundary event. -/
theorem marked_good {l : ℝ} (hl : 0 < l) :
    ∀ᵐ d ∂markedDisk 2 l, CriticalBoundaryFull2 (halfDisk d.1) := by
  obtain ⟨A, mA, hA, ha⟩ := disk_good_set hl
  have h : ∀ᵐ d ∂markedDisk 2 l, d.1 ∈ A :=
    P607.ae_finite_graph measurable_snd.fst (measurable_fst mA)
      (ha.mono fun d hd => ae_of_all _ fun _ => hd)
  exact h.mono fun d hd => hA _ hd

/-- The area-marked law is s-finite, although its total mass may be infinite. -/
theorem marked_sfinite (l : ℝ) : SFinite (markedDisk 2 l) := by
  let κ : Kernel DiskState (DiskState × ℂ) :=
    ⟨fun d => (d.2.1 : Measure ℂ).map (Prod.mk d),
      P607.measurable_finite_graph measurable_snd.fst⟩
  have : IsSFiniteKernel κ := P430.sFinite_kernel κ fun d => by
    change IsFiniteMeasure ((d.2.1 : Measure ℂ).map (Prod.mk d))
    infer_instance
  have := P101.disk_prob (γ := 2) (Or.inr rfl) l
  exact inferInstanceAs (SFinite (κ ∘ₘ diskLaw 2 l))

/-- The marked disk is an automorphic half-plane field read on the punctured disk. -/
theorem discOf_halfDisk (d : DiskState × ℂ) (hz : ‖d.2‖ < 1) :
    discOf 2 d = chg 2 pWin uncayley
      (moved 2 (P607.fromPoint d.2 hz) (halfDisk d.1)) := by
  have hu : Conf uncayley pWin hWin := S03S2.conf_mono conf_uncayley P603.p_le_d
  unfold moved halfDisk
  rw [chg_comp 2 MoT.S06P9.conf_log (conf_act _), chg_comp 2 (MoT.S06P9.conf_log.comp (conf_act _)) hu]
  unfold discOf
  apply S03S2.chg_congr'
  intro z hz'
  change Complex.log (uncayley (rootMap d.2 z)) =
    Complex.log (uncayley (autMap (P607.fromPoint d.2 hz) (S04.cayley (uncayley z))))
  rw [cayley_uncayley (ne_one_of (mem_disk.1 (P603.p_le_d hz'))), P607.fromPoint_map]

#print axioms marked_good
#print axioms marked_sfinite
#print axioms discOf_halfDisk
end CriticalFK.P625
