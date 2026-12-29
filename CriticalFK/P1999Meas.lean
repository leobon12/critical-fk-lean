import CriticalFK.P1768Disk
import CriticalFK.P551Readouts
import CriticalFK.P967Disks

/-! P1999: the view of a disk is a measurable function of the tape; a fair tape has its seeds in [0,1). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1999
open I01 P1768 P962

theorem sourceSlot_disc {p : ℕ} (D : S03.Disk p) : Disc (sourceSlot D) := by
  unfold sourceSlot
  cases joinedDisk D with
  | none => exact Disc.const _
  | some J => exact (cyclicSlot_disc p (1,J.interior.key,0)).comp fun o => (o.map Fin.val).getD 0

theorem turnFrom_meas (t : ℝ) : Measurable (turnFrom t) := by
  have h : Measurable fun (l : ℕ → Unit ⊕ ℝ) (i : ℕ) => (l i).map (id : Unit → Unit) fun y => Int.fract (y - t) :=
    measurable_pi_iff.2 fun i => (Measurable.sumMap measurable_id (measurable_fract.comp (measurable_id.sub_const t))).comp
      (measurable_pi_apply i)
  have h2 : Measurable fun p : S12.PrimaryNode => p.2.2.2.2.2.2.2.1 := by fun_prop
  have h3 := h.comp h2
  unfold turnFrom
  exact measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk (measurable_const.prodMk
    (measurable_snd.snd.snd.snd.fst.prodMk (measurable_snd.snd.snd.snd.snd.fst.prodMk
      (measurable_snd.snd.snd.snd.snd.snd.fst.prodMk (h3.prodMk measurable_const)))))))

theorem rootMap_meas (t : ℝ) : Measurable fun T : S12.PrimaryInput => Function.update T [] ((T []).map id (turnFrom t)) := by
  refine measurable_pi_iff.2 fun a => ?_
  by_cases ha : a = []
  · subst ha
    simp only [Function.update_self]
    exact (Measurable.sumMap measurable_id (turnFrom_meas t)).comp (measurable_pi_apply _)
  · simp only [Function.update_of_ne ha]
    exact measurable_pi_apply a

theorem tree_meas {p : ℕ} (D : S03.Disk p) (P unit : ℝ) : Measurable fun s : Seeds => diskFreshTree D s P unit :=
  P551.diskFreshTree_measurable P967.fan_borel D P unit

theorem diskView_meas {Ψ : DiskReading} (h : ∀ u, Measurable (Ψ u)) (u) (P unit : ℝ) {p : ℕ} (D : S03.Disk p) :
    Measurable (diskView Ψ u P unit D) := by
  have h1 : Measurable fun s : Seeds => Function.update (diskFreshTree D s P unit) []
      ((diskFreshTree D s P unit []).map id (turnFrom (sourceSlot D s / p))) :=
    (sourceSlot_disc D).read (g := fun n s => Function.update (diskFreshTree D s P unit) []
      ((diskFreshTree D s P unit []).map id (turnFrom ((n : ℝ) / p)))) fun n => (rootMap_meas _).comp (tree_meas D P unit)
  exact h1.prodMk ((h u).comp measurable_prodMk_left)

theorem moves_meas {p : ℕ} (D : S03.Disk p) (P unit : ℝ) : MeasurableSet {s | Moves P unit D s} := by
  have h1 : Measurable fun s : Seeds => diskFreshTree D s P unit [] := (measurable_pi_apply _).comp (tree_meas D P unit)
  have h2 : MeasurableSet {v : S12.PrimaryNode | v.2.2.2.2.1 ≠ 0} :=
    (measurable_snd.snd.snd.snd.fst) (measurableSet_singleton (0 : ℝ≥0∞)).compl
  convert h1 (measurableSet_inr_image.2 h2) using 1
  ext s
  constructor
  · rintro ⟨v, h, h0⟩; exact ⟨v, h0, h.symm⟩
  · rintro ⟨v, h0, h⟩; exact ⟨v, h.symm, h0⟩

theorem fair_ae : ∀ᵐ s ∂seedsLaw, ∀ k, s k ∈ Ico (0:ℝ) 1 := ae_all_iff.2 fun k =>
  (measurePreserving_eval_infinitePi (fun _ : SeedKey => seedLaw) k).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ico)
end CriticalFK.P1999
