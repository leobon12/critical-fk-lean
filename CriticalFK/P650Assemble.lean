import CriticalFK.P650Geometry
import CriticalFK.S44StatementsSource
import CriticalFK.S09StatementsLabels

/-! P650: **the assembly.** `S48.StepExists` from the facts on the sample `law` (measurability, laws, geometry of the pieces, place of the pieces, loops)
and the named statements of S44. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P650
open S48 (LoopDisk unitLaw StepExists)
open S44 (levelLaw)

/-- Path, disks, fields and charts of the pieces are measurable up to null sets. -/
def Meas : Prop := AEMeasurable path law ∧ (∀ n, AEMeasurable (fun w => dsk w n) law) ∧ (∀ n, AEMeasurable (fun w => fld w n) law) ∧
  ∀ (n : ℕ) (z : S07.ClosedDisk), AEMeasurable (fun w => (step w).shut n z) law

/-- The disks of the pieces are independent critical disks of length 1, given the path. -/
def Disks : Prop := law.map (fun w => (path w, dsk w)) = (S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => S05.K 2 1)

/-- The fields of the pieces are independent free fields, given the path and the disks. -/
def Fresh : Prop := law.map (fun w => ((path w, dsk w), fld w)) =
  (law.map fun w => (path w, dsk w)).prod (Measure.infinitePi fun _ : ℕ => levelLaw 0)

theorem explored_ae (h5 : S44.P5_3) (hm : S44.P5_3_mixed) (hl : S09.LabelInput_critical) (hs : S44.Q16_source) (hp : AEMeasurable path law) :
    ∀ᵐ w ∂law, Explored w := by
  filter_upwards [ae_mix hm, ae_mix hl, ae_mix hs, start_ae h5 hp] with w a b c d
  exact ⟨b, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, c, d⟩

theorem kids_ae (hM : Meas) (hD : Disks) (hf : Fresh) : ∀ᵐ w ∂law, ∀ n, DiskOK (dsk w n) ∧ LoopsIn (nst (fld w n)) := by
  obtain ⟨hp, hd, hF, -⟩ := hM
  have aD : AEMeasurable dsk law := AEMeasurable.of_eval hd
  have aF : AEMeasurable fld law := AEMeasurable.of_eval hF
  have aX : AEMeasurable (fun w => ((path w, dsk w), fld w)) law := (hp.prodMk aD).prodMk aF
  have pX : IsProbabilityMeasure (law.map fun w => (path w, dsk w)) := (Measure.isProbabilityMeasure_map_iff (hp.prodMk aD)).2 inferInstance
  have pU : IsProbabilityMeasure (S07.uniformSplitLaw 1) := by
    have h := pX
    rw [hD] at h
    refine ⟨?_⟩
    have := h.measure_univ
    rwa [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := Measure.infinitePi fun _ : ℕ => S05.K 2 1), mul_one] at this
  refine ae_all_iff.2 fun n => ?_
  have q1 : ∀ᵐ x ∂law.map (fun w => (path w, dsk w)), DiskOK (x.2 n) := by
    rw [hD]
    exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => S05.K 2 1) n).comp measurePreserving_snd).quasiMeasurePreserving.ae ae_diskOK
  have q2 : ∀ᵐ x ∂law.map (fun w => ((path w, dsk w), fld w)), LoopsIn (nst (x.2 n)) := by
    rw [hf]
    exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => levelLaw 0) n).comp measurePreserving_snd).quasiMeasurePreserving.ae ae_loopsIn
  filter_upwards [ae_of_ae_map (hp.prodMk aD) q1, ae_of_ae_map aX q2] with w a b using ⟨a, b⟩

/-- **The assembly.** -/
theorem assemble (h5 : S44.P5_3) (hm : S44.P5_3_mixed) (hl : S09.LabelInput_critical) (hs : S44.Q16_source)
    (hM : Meas) (hD : Disks) (hf : Fresh)
    (hF : ∀ᵐ w ∂law, ∀ n c, pc w n = some c → Fits w n c)
    (hX : ∀ᵐ w ∂law, ∀ n c, pc w n = some c → S07.ProxyChange w.1.1.1 (S08.scaleDisk (c.perimeter ^ 2) (dsk w n).1) (cht w n))
    (hP : ∀ᵐ w ∂law, Placed w) (hL : ∀ᵐ w ∂law, Loops w) : StepExists := by
  have := standard_smp
  have hE := explored_ae h5 hm hl hs hM.1
  have mD : Measurable fun w : Smp => ((w.1.1, nst w.1.2.2) : LoopDisk) := measurable_fst.fst.prodMk (nst_spec.1.comp measurable_fst.snd.snd)
  refine step_exists (μ := law) (S := step) mD.aemeasurable hM.1
    (fun n => (hM.2.1 n).prodMk (nst_spec.1.comp_aemeasurable (hM.2.2.1 n))) hM.2.2.2 disk_law
    (kids_law hM.1 hM.2.1 hM.2.2.1 hD hf) ?_ ?_
  · filter_upwards [disk_ae ae_diskOK, fld_ae ae_loopsIn, kids_ae hM hD hf, hE, hF, hX, hP, hL] with w a b c d e f g h
    exact step_geometry a b c d e f g h
  · refine Eq.trans (Measure.map_congr ?_) ask_law
    filter_upwards [hE] with w h
    show (((w.1.1, nst w.1.2.2) : LoopDisk), ((path w).2.val 0).1) = _
    rw [h.start]

end CriticalFK.P650
