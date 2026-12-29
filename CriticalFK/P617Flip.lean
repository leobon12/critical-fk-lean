import CriticalFK.P617Area
import CriticalFK.P38CollectionAction
import MoT.S04C1B
import MoT.SrfGroup

/-! P617: an explicit measurable candidate for the inverse cut. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P617
open S49 ST3

def flipLoops : LoopCollection → LoopCollection :=
  mapCollection Lib.SphereTopology.invertHomeo

def fullRim (I : Core) : Rim :=
  (0, (fun n => chg 2 (ringWin (radius n)) id I.1), I.2)

def flipRecord (r : Rec deletedPlane) : Rec deletedPlane :=
  (((chg 2 deletedPlane S49.inv r.1.1.1, flipLoops r.1.1.2),
    r.1.2.map Lib.SphereTopology.invertHomeo),
    r.2.1⁻¹, fullRim r.core, r.rim.core)

theorem ring_le_pWin (n : ℕ) : ringWin (radius n) ≤ pWin := by
  intro z hz
  change z ∈ points (ringWin (radius n)) at hz
  change z ∈ points (ringWin 0)
  rw [P615.points_ringWin] at hz ⊢
  exact ⟨(radius_mem n).1.trans_lt hz.1, hz.2⟩

theorem measurable_fullRim : Measurable fullRim := by
  have hf (n : ℕ) : Measurable (fun I : Core => chg 2 (ringWin (radius n)) id I.1) :=
    (measurable_chg 2 ⟨differentiableOn_id, injOn_id _, ring_le_pWin n⟩).comp measurable_fst
  exact measurable_const.prodMk ((Measurable.of_eval hf).prodMk measurable_snd)

theorem measurable_flipRecord : Measurable flipRecord := by
  have hf : Measurable (chg 2 deletedPlane S49.inv : CField → CField) := by
    have hc : Conf S49.inv deletedPlane deletedPlane := by
      change Conf (fun z : ℂ => z⁻¹) deletedPlane deletedPlane
      simpa only [one_div] using S04C1.conf_inv_plane
    exact measurable_chg 2 hc
  have hlc : Continuous (fun L : Loop => L.map Lib.SphereTopology.invertHomeo) :=
    (P12.Curve.map_uniformContinuous (X := LoopCircle) Lib.SphereTopology.invertHomeo).continuous
  have hl : Measurable (fun L : Loop => L.map Lib.SphereTopology.invertHomeo) :=
    hlc.measurable
  have hΓ : Measurable flipLoops :=
    (mapCollection_continuous Lib.SphereTopology.invertHomeo).measurable
  unfold flipRecord
  exact (((hf.comp measurable_fst.fst.fst).prodMk
    (hΓ.comp measurable_fst.fst.snd)).prodMk (hl.comp measurable_fst.snd)).prodMk
    ((measurable_fst.comp measurable_snd).inv.prodMk
      ((measurable_fullRim.comp measurable_snd.snd.snd).prodMk
        (by fun_prop [Rec.rim, Rim.core])))

@[simp] theorem fullRim_core (I : Core) : (fullRim I).core = I := by
  change (chg 2 pWin id I.1, I.2) = I
  rw [chg_id]

theorem invSphere_eq_invert : invSphere = invert := by
  funext x
  induction x using OnePoint.rec with
  | infty => simp [invSphere, pole, invert, pt]
  | coe z =>
      by_cases hz : z = 0
      · subst z; simp [invSphere, pole, invert, pt]
      · simp [invSphere, pole, invert, pt, value, hz]

theorem flipped_flipRecord (r : Rec deletedPlane) : Flipped r (flipRecord r) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · dsimp only [flipRecord, flipLoops]
    obtain ⟨e, he⟩ := mapCollection_spec Lib.SphereTopology.invertHomeo r.1.1.2
    refine ⟨e.symm, fun i => ?_⟩
    have hi := he (e.symm i)
    simp only [e.apply_symm_apply] at hi
    rw [invSphere_eq_invert, hi, P38.loop_map_trace, image_image]
    have hh : (fun x => invert (Lib.SphereTopology.invertHomeo x)) = id := by
      funext x
      exact Lib.SphereTopology.invert_invert x
    rw [hh, image_id]
    rfl
  · refine ⟨?_, rfl⟩
    change (r.1.2.map Lib.SphereTopology.invertHomeo).trace = invSphere '' r.1.2.trace
    rw [P38.loop_map_trace, invSphere_eq_invert]
    rfl
  · exact ⟨rfl, fullRim_core r.core⟩

#print axioms measurable_flipRecord
#print axioms flipped_flipRecord
end CriticalFK.P617
