import CriticalFK.P650Reduce

/-! P650: the disks of the pieces from their classes. If the classes `rt w n` are, given the path, independent classes of critical disks of length 1
(`Roots`), then the redrawn disks `dsk w n` are independent critical disks of length 1, and almost surely each has the class `rt w n`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P650
open S44 (levelLaw)

/-- The class of a critical disk of length 1. -/
def clsLaw : Measure S05.D := (S05.K 2 1).map (P107.root 2)

instance : IsProbabilityMeasure clsLaw := (Measure.isProbabilityMeasure_map_iff (P107.measurable_root 2).aemeasurable).2 inferInstance

/-- Path and classes of the pieces are measurable; given the path the classes are independent classes of critical disks of length 1. -/
def Roots : Prop := AEMeasurable path law ∧ (∀ n, AEMeasurable (fun w => rt w n) law) ∧
  law.map (fun w => (path w, rt w)) = (S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => clsLaw)

/-- The part of the sample without the uniform variables. -/
abbrev Rest := Inp × ((ℕ → S05.D) × (ℕ → Fld dWin))
def restLaw : Measure Rest := inpLaw.prod ((Measure.infinitePi fun _ : ℕ => S05.K 2 1).prod (Measure.infinitePi fun _ : ℕ => levelLaw 0))
instance : IsProbabilityMeasure restLaw := by unfold restLaw; infer_instance

/-- The sample from its parts. -/
def glue (z : Rest × (ℕ → I)) : Smp := (z.1.1, fun n => (z.1.2.1 n, (z.2 n, z.1.2.2 n)))

theorem meas_glue : Measurable glue :=
  measurable_fst.fst.prodMk (Measurable.of_eval fun n => ((measurable_pi_apply n).comp measurable_fst.snd.fst).prodMk
    (((measurable_pi_apply n).comp measurable_snd).prodMk ((measurable_pi_apply n).comp measurable_fst.snd.snd)))

theorem glue_law : MeasurePreserving glue (restLaw.prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))) law := by
  set A := Measure.infinitePi fun _ : ℕ => S05.K 2 1
  set B := Measure.infinitePi fun _ : ℕ => levelLaw 0
  set U := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  have z1 := P485.zip_law (volume : Measure I) (levelLaw 0)
  have z2 := P485.zip_law (S05.K 2 1) ((volume : Measure I).prod (levelLaw 0))
  have s1 : MeasurePreserving (fun q : ((ℕ → S05.D) × (ℕ → Fld dWin)) × (ℕ → I) => (q.1.1, (q.2, q.1.2))) ((A.prod B).prod U) (A.prod (U.prod B)) :=
    ((MeasurePreserving.id A).prod Measure.measurePreserving_swap).comp (measurePreserving_prodAssoc A B U)
  have s2 := z2.comp (((MeasurePreserving.id A).prod z1).comp s1)
  exact ((MeasurePreserving.id inpLaw).prod s2).comp (measurePreserving_prodAssoc inpLaw (A.prod B) U)

/-- The path and the classes do not see the uniform variables. -/
def pr (x : Rest) : S07.CornerPath × (ℕ → S05.D) := (path (glue (x, 0)), rt (glue (x, 0)))

theorem pr_eq (z : Rest × (ℕ → I)) : (path (glue z), rt (glue z)) = pr z.1 := rfl

theorem noise_law (h : Roots) : law.map (fun w => ((path w, rt w), fun n => (w.2 n).2.1)) =
    ((S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => clsLaw)).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have aR : AEMeasurable (fun w => (path w, rt w)) law := h1.prodMk (AEMeasurable.of_eval h2)
  have aU : Measurable fun w : Smp => fun n => (w.2 n).2.1 := Measurable.of_eval fun n => ((measurable_pi_apply n).comp measurable_snd).snd.fst
  set U := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  have a1 : AEMeasurable (fun z : Rest × (ℕ → I) => pr z.1) (restLaw.prod U) := by
    have := aR; rw [← glue_law.map_eq] at this
    exact this.comp_measurable meas_glue
  have a2 : AEMeasurable pr restLaw := by
    have h := Measure.ae_ae_of_ae_prod (μ := U) (ν := restLaw) ((Measure.measurePreserving_swap (μ := U) (ν := restLaw)).quasiMeasurePreserving.ae a1.ae_eq_mk)
    obtain ⟨u, hu⟩ := h.exists
    exact ⟨fun x => a1.mk _ (x, u), a1.measurable_mk.comp measurable_prodMk_right, hu⟩
  have e : law.map (fun w => ((path w, rt w), fun n => (w.2 n).2.1)) = (restLaw.map pr).prod U := by
    have e1 := (glue_law.map_eq).symm
    have a3 : AEMeasurable (fun w => ((path w, rt w), fun n => (w.2 n).2.1)) law := aR.prodMk aU.aemeasurable
    rw [e1] at a3 ⊢
    rw [AEMeasurable.map_map_of_aemeasurable a3 meas_glue.aemeasurable]
    have e2 : restLaw.map pr = restLaw.map (a2.mk pr) := Measure.map_congr a2.ae_eq_mk
    have e3 := Measure.map_prod_map restLaw U a2.measurable_mk measurable_id
    rw [Measure.map_id] at e3
    rw [e2, e3]
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae a2.ae_eq_mk] with z hz
    exact Prod.ext hz rfl
  have e4 : restLaw.map pr = (S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => clsLaw) := by
    rw [← h3]
    have a5 : AEMeasurable (fun w => (path w, rt w)) ((restLaw.prod U).map glue) := by rw [glue_law.map_eq]; exact aR
    conv_rhs => rw [← glue_law.map_eq, AEMeasurable.map_map_of_aemeasurable a5 meas_glue.aemeasurable]
    have e5 : (restLaw.prod U).map Prod.fst = restLaw := measurePreserving_fst.map_eq
    have a6 : AEMeasurable pr ((restLaw.prod U).map Prod.fst) := by rw [e5]; exact a2
    conv_lhs => rw [← e5, AEMeasurable.map_map_of_aemeasurable a6 measurable_fst.aemeasurable]
    rfl
  rw [e, e4]

theorem split_prob (h : Roots) : IsProbabilityMeasure (S07.uniformSplitLaw 1) := by
  have h' : law.map path = S07.uniformSplitLaw 1 := by
    have e := congrArg (Measure.map Prod.fst) h.2.2
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (h.1.prodMk (AEMeasurable.of_eval h.2.1)), Measure.map_fst_prod,
      measure_univ, one_smul] at e
  rw [← h']; exact (Measure.isProbabilityMeasure_map_iff h.1).2 inferInstance

theorem meas_unif (n : ℕ) : Measurable fun w : Smp => (w.2 n).2.1 := ((measurable_pi_apply n).comp measurable_snd).snd.fst

theorem dsk_meas (h : Roots) (n : ℕ) : AEMeasurable (fun w => dsk w n) law :=
  rs_spec.1.comp_aemeasurable ((h.2.1 n).prodMk (meas_unif n).aemeasurable)

/-- **The disks of the pieces** are independent critical disks of length 1, given the path. -/
theorem disks_of (h : Roots) :
    law.map (fun w => (path w, dsk w)) = (S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => S05.K 2 1) := by
  have := split_prob h
  set U := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  set C := Measure.infinitePi fun _ : ℕ => clsLaw
  have mf : MeasurePreserving (fun f : ℕ → S05.D × I => fun n => rs (f n).1 (f n).2) (Measure.infinitePi fun _ : ℕ => clsLaw.prod (volume : Measure I))
      (Measure.infinitePi fun _ : ℕ => S05.K 2 1) := by
    refine ⟨Measurable.of_eval fun n => rs_spec.1.comp (measurable_pi_apply n), ?_⟩
    have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => clsLaw.prod (volume : Measure I)) (f := fun _ => fun z => rs z.1 z.2) fun _ => rs_spec.1
    exact h.trans (congrArg _ (funext fun _ => rs_law))
  have q := ((MeasurePreserving.id (S07.uniformSplitLaw 1)).prod (mf.comp (P485.zip_law clsLaw (volume : Measure I)))).comp
    (measurePreserving_prodAssoc (S07.uniformSplitLaw 1) C U)
  have e := q.map_eq
  have aX : AEMeasurable (fun w => ((path w, rt w), fun n => (w.2 n).2.1)) law :=
    (h.1.prodMk (AEMeasurable.of_eval h.2.1)).prodMk (Measurable.of_eval meas_unif).aemeasurable
  rw [← noise_law h, AEMeasurable.map_map_of_aemeasurable q.measurable.aemeasurable aX] at e
  exact e

/-- Each redrawn disk is good and has the class of the piece. -/
theorem class_ae (h : Roots) : ∀ᵐ w ∂law, ∀ n, P107.Ok (dsk w n) ∧ P107.root 2 (dsk w n) = rt w n := by
  have := split_prob h
  refine ae_all_iff.2 fun n => ?_
  set U := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  set C := Measure.infinitePi fun _ : ℕ => clsLaw
  have aX : AEMeasurable (fun w => ((path w, rt w), fun n => (w.2 n).2.1)) law :=
    (h.1.prodMk (AEMeasurable.of_eval h.2.1)).prodMk (Measurable.of_eval meas_unif).aemeasurable
  have q : MeasurePreserving (fun z : (S07.CornerPath × (ℕ → S05.D)) × (ℕ → I) => (z.1.2 n, z.2 n)) (((S07.uniformSplitLaw 1).prod C).prod U)
      (clsLaw.prod (volume : Measure I)) :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ => clsLaw) n).comp measurePreserving_snd).prod
      (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) n)
  have k := q.quasiMeasurePreserving.ae rs_class
  rw [← noise_law h] at k
  exact ae_of_ae_map aX k

end CriticalFK.P650
