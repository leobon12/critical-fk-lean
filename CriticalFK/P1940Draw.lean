import CriticalFK.P1940Seed
import CriticalFK.P1940View

/-! P1940, part 5: what is known by induction at an address (`Core`, `Place`), and what follows for the sample there: it has no singular part to
`P650.law`, and the fields (the disks) of its pieces are independent of the past (of rim and marks). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1940
open S44 (levelLaw)
open P1854 P650
open P908 (Coord toCoord)

/-- **What holds at the address a.** The field is independent of disk, view, rim and marks; the disk is independent of rim and marks. -/
structure Core (a : List ℕ) : Prop where
  ms : AEMeasurable (sta a) seedLaw
  mf : AEMeasurable (field a) seedLaw
  ind : seedLaw.map (fun ζ => (sta a ζ,field a ζ)) = (seedLaw.map (sta a)).prod (levelLaw 0)
  dsk : seedLaw.map (fun ζ => (info a ζ,disk a ζ)) = (seedLaw.map (info a)).prod (S05.K 2 1)
  cont : ∀ᵐ ζ ∂seedLaw, ContinuousOn (gift ζ.1 ζ.2 a).view (Metric.closedBall 0 1)

/-- The place of the first target has no singular part. -/
def Place (a : List ℕ) : Prop := seedLaw.map (fun ζ => target (info a ζ)) ≪ P475.un

abbrev Noise := Fld dWin × Ext
def noiseLaw : Measure Noise := (levelLaw 0).prod extLaw
instance noise_prob : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
def noise (a : List ℕ) (ζ : P1854.Seed) : Noise := (field a ζ,ζ.2.2 a)
def param (a : List ℕ) (x : Sta) : S05.D × ℝ := (source a x.2 x.1.1,target x.2)

theorem param_meas (a : List ℕ) : Measurable (param a) :=
  ((source_meas a).comp (measurable_snd.prodMk measurable_fst.fst)).prodMk (target_meas.comp measurable_snd)

theorem sam_param (a : List ℕ) (ζ : P1854.Seed) : sam a ζ = P1940.join (param a (sta a ζ)) (noise a ζ) := sam_eq a ζ

section
variable {a : List ℕ} (h : Core a)
include h

theorem Core.mi : AEMeasurable (info a) seedLaw := measurable_snd.comp_aemeasurable h.ms
theorem Core.md : AEMeasurable (disk a) seedLaw := measurable_fst.fst.comp_aemeasurable h.ms
theorem Core.mn : AEMeasurable (noise a) seedLaw := h.mf.prodMk ((measurable_pi_apply a).comp measurable_snd.snd).aemeasurable
theorem Core.prob : IsProbabilityMeasure (seedLaw.map (sta a)) := (Measure.isProbabilityMeasure_map_iff h.ms).2 inferInstance
theorem Core.probi : IsProbabilityMeasure (seedLaw.map (info a)) := (Measure.isProbabilityMeasure_map_iff h.mi).2 inferInstance

/-- Field and spare variables are fresh. -/
theorem Core.draw : seedLaw.map (fun ζ => (sta a ζ,noise a ζ)) = (seedLaw.map (sta a)).prod noiseLaw := by
  have := h.prob
  have k := future a.length (A := fun ζ => (sta a ζ,field a ζ)) (h.ms.prodMk h.mf)
    (fun z m e e' he => by
      have g := gift_spares z m a he
      show ((((gift z (m,e) a).disk,_),((_,_,_),m)),(gift z (m,e) a).field) = ((((gift z (m,e') a).disk,_),((_,_,_),m)),(gift z (m,e') a).field)
      rw [g]) (B := fun e => e a) (measurable_pi_apply a) (fun e e' he => he a le_rfl)
  have e1 : sparesLaw.map (fun e => e a) = extLaw := (measurePreserving_eval_infinitePi (fun _ : List ℕ => extLaw) a).map_eq
  rw [e1, h.ind] at k
  have q := measurePreserving_prodAssoc (seedLaw.map (sta a)) (levelLaw 0) extLaw
  have q' := q.map_eq
  have t : AEMeasurable (fun ζ : P1854.Seed => ((sta a ζ,field a ζ),ζ.2.2 a)) seedLaw :=
    (h.ms.prodMk h.mf).prodMk ((measurable_pi_apply a).comp measurable_snd.snd).aemeasurable
  rw [← k, AEMeasurable.map_map_of_aemeasurable q.measurable.aemeasurable t] at q'
  exact q'

/-- The disk rooted at its source is a critical disk, independent of rim and marks. -/
theorem Core.rooted : (seedLaw.map (sta a)).map (fun x : Sta => (x.2,source a x.2 x.1.1)) = (seedLaw.map (info a)).prod (S05.K 2 1) := by
  have := h.probi
  have q : MeasurePreserving (fun z : Info × S05.D => (z.1,source a z.1 z.2)) ((seedLaw.map (info a)).prod (S05.K 2 1)) ((seedLaw.map (info a)).prod (S05.K 2 1)) :=
    (MeasurePreserving.id _).skew_product (g := fun r d => source a r d) (source_meas a) (Eventually.of_forall fun r => source_law a r)
  have m : Measurable fun x : Sta => (x.2,source a x.2 x.1.1) := measurable_snd.prodMk ((source_meas a).comp (measurable_snd.prodMk measurable_fst.fst))
  rw [AEMeasurable.map_map_of_aemeasurable m.aemeasurable h.ms]
  have e := q.map_eq
  rw [← h.dsk, AEMeasurable.map_map_of_aemeasurable q.measurable.aemeasurable (h.mi.prodMk h.md), h.dsk] at e
  exact e

theorem Core.draw2 : seedLaw.map (fun ζ => (info a ζ,(source a (info a ζ) (disk a ζ),noise a ζ))) =
    (seedLaw.map (info a)).prod ((S05.K 2 1).prod noiseLaw) := by
  have := h.prob
  have := h.probi
  have m : Measurable fun x : Sta => (x.2,source a x.2 x.1.1) := measurable_snd.prodMk ((source_meas a).comp (measurable_snd.prodMk measurable_fst.fst))
  have q1 : MeasurePreserving (fun x : Sta => (x.2,source a x.2 x.1.1)) (seedLaw.map (sta a)) ((seedLaw.map (info a)).prod (S05.K 2 1)) := ⟨m,h.rooted⟩
  have q := (measurePreserving_prodAssoc (seedLaw.map (info a)) (S05.K 2 1) noiseLaw).comp (q1.prod (MeasurePreserving.id noiseLaw))
  have e := q.map_eq
  rw [← h.draw, AEMeasurable.map_map_of_aemeasurable q.measurable.aemeasurable (h.ms.prodMk h.mn)] at e
  exact e

variable (hp : Place a)
include hp

theorem Core.param_ac : (seedLaw.map (sta a)).map (param a) ≪ (S05.K 2 1).prod P475.un := by
  have := h.prob
  have := h.probi
  have ht : (seedLaw.map (info a)).map target ≪ P475.un := by
    rw [AEMeasurable.map_map_of_aemeasurable target_meas.aemeasurable h.mi]; exact hp
  have m : Measurable fun x : Sta => (x.2,source a x.2 x.1.1) := measurable_snd.prodMk ((source_meas a).comp (measurable_snd.prodMk measurable_fst.fst))
  have m2 : Measurable fun z : Info × S05.D => (z.2,target z.1) := measurable_snd.prodMk (target_meas.comp measurable_fst)
  have e : (seedLaw.map (sta a)).map (param a) = ((seedLaw.map (info a)).prod (S05.K 2 1)).map fun z => (z.2,target z.1) := by
    rw [← h.rooted, Measure.map_map m2 m]; rfl
  have e2 : ((seedLaw.map (info a)).prod (S05.K 2 1)).map (fun z => (z.2,target z.1)) = (S05.K 2 1).prod ((seedLaw.map (info a)).map target) := by
    have k := Measure.map_prod_map (S05.K 2 1) (seedLaw.map (info a)) measurable_id target_meas
    rw [Measure.map_id] at k
    rw [k, ← Measure.prod_swap, Measure.map_map m2 measurable_swap]
    rfl
  rw [e, e2]
  exact Measure.AbsolutelyContinuous.rfl.prod ht

theorem Core.sam_qmp : Measure.QuasiMeasurePreserving (fun z : Sta × Noise => P1940.join (param a z.1) z.2) ((seedLaw.map (sta a)).prod noiseLaw) law := by
  have := h.prob
  exact join_law.quasiMeasurePreserving.comp (qmp (ρ := noiseLaw) (param_meas a) (h.param_ac hp))

/-- What holds for almost every sample of `P650.law` holds at the address. -/
theorem Core.sam_ae {q : Smp → Prop} (hq : ∀ᵐ w ∂law, q w) : ∀ᵐ ζ ∂seedLaw, q (sam a ζ) := by
  have k := (h.sam_qmp hp).ae hq
  rw [← h.draw] at k
  filter_upwards [ae_of_ae_map (h.ms.prodMk h.mn) k] with ζ hζ
  rw [sam_param]; exact hζ

theorem Core.sam_meas {X : Type} [MeasurableSpace X] {F : Smp → X} (hF : AEMeasurable F law) : AEMeasurable (fun ζ => F (sam a ζ)) seedLaw := by
  have k := hF.comp_quasiMeasurePreserving (h.sam_qmp hp)
  rw [← h.draw] at k
  have k2 := k.comp_aemeasurable (h.ms.prodMk h.mn)
  refine k2.congr (Eventually.of_forall fun ζ => ?_)
  show F (P1940.join (param a (sta a ζ)) (noise a ζ)) = F (sam a ζ)
  rw [sam_param]

/-- **The fields of the pieces are fresh.** -/
theorem Core.fields (K : Known) : seedLaw.map (fun ζ => ((sta a ζ,past (sam a ζ)),fld (sam a ζ))) =
    (seedLaw.map fun ζ => (sta a ζ,past (sam a ζ))).prod (Measure.infinitePi fun _ : ℕ => levelLaw 0) := by
  have := h.prob
  have aP : AEMeasurable past law := past_meas K.roots K.charts
  have aF : AEMeasurable fld law := AEMeasurable.of_eval K.charts.1
  have j : MeasurePreserving (fun z : (S05.D × ℝ) × Noise => P1940.join z.1 z.2) (((S05.K 2 1).prod P475.un).prod noiseLaw) law := join_law
  have k0 : ((((S05.K 2 1).prod P475.un).prod noiseLaw).map fun z => ((z.1,past (P1940.join z.1 z.2)),fld (P1940.join z.1 z.2))) =
      (((S05.K 2 1).prod P475.un).prod noiseLaw |>.map fun z => (z.1,past (P1940.join z.1 z.2))).prod (Measure.infinitePi fun _ : ℕ => levelLaw 0) := by
    have aL : AEMeasurable (fun w : Smp => ((w.1.1,w.1.2.1),past w)) law := (measurable_fst.fst.prodMk measurable_fst.snd.fst).aemeasurable.prodMk aP
    have e := K.fresh
    have aB := aL.prodMk aF
    rw [← j.map_eq] at e aL aB
    rw [AEMeasurable.map_map_of_aemeasurable aB j.measurable.aemeasurable, AEMeasurable.map_map_of_aemeasurable aL j.measurable.aemeasurable] at e
    exact e
  have k := fiber (F := fun z : (S05.D × ℝ) × Noise => past (P1940.join z.1 z.2)) (Q := fun z => fld (P1940.join z.1 z.2))
    (aP.comp_quasiMeasurePreserving j.quasiMeasurePreserving) (aF.comp_quasiMeasurePreserving j.quasiMeasurePreserving) k0
    (param_meas a) (h.param_ac hp)
  have b1 : AEMeasurable (fun z : Sta × Noise => (z.1,past (P1940.join (param a z.1) z.2))) ((seedLaw.map (sta a)).prod noiseLaw) :=
    measurable_fst.aemeasurable.prodMk (aP.comp_quasiMeasurePreserving (h.sam_qmp hp))
  have b2 := b1.prodMk (aF.comp_quasiMeasurePreserving (h.sam_qmp hp))
  rw [← h.draw] at k b1 b2
  have t := h.ms.prodMk h.mn
  have k1 := (AEMeasurable.map_map_of_aemeasurable b2 t).symm.trans (k.trans (congrArg (fun M => Measure.prod M _) (AEMeasurable.map_map_of_aemeasurable b1 t)))
  simp only [sam_param]
  exact k1

/-- **The disks of the pieces are fresh**, given rim, marks and path. -/
theorem Core.disks (K : Known) : seedLaw.map (fun ζ => ((info a ζ,path (sam a ζ)),P650.dsk (sam a ζ))) =
    (seedLaw.map fun ζ => (info a ζ,path (sam a ζ))).prod (Measure.infinitePi fun _ : ℕ => S05.K 2 1) := by
  have := h.probi
  have aP : AEMeasurable path law := K.roots.1
  have aF : AEMeasurable P650.dsk law := AEMeasurable.of_eval (dsk_meas K.roots)
  have j : MeasurePreserving (fun z : ℝ × (S05.D × Noise) => P1940.join (z.2.1,z.1) z.2.2) (P475.un.prod ((S05.K 2 1).prod noiseLaw)) law := by
    have q1 := (measurePreserving_prodAssoc P475.un (S05.K 2 1) noiseLaw).symm
    have q2 := (Measure.measurePreserving_swap (μ := P475.un) (ν := S05.K 2 1)).prod (MeasurePreserving.id noiseLaw)
    exact join_law.comp (q2.comp q1)
  have k0 : ((P475.un.prod ((S05.K 2 1).prod noiseLaw)).map fun z => ((z.1,path (P1940.join (z.2.1,z.1) z.2.2)),P650.dsk (P1940.join (z.2.1,z.1) z.2.2))) =
      ((P475.un.prod ((S05.K 2 1).prod noiseLaw)).map fun z => (z.1,path (P1940.join (z.2.1,z.1) z.2.2))).prod (Measure.infinitePi fun _ : ℕ => S05.K 2 1) := by
    have aL : AEMeasurable (fun w : Smp => (w.1.2.1,path w)) law := measurable_fst.snd.fst.aemeasurable.prodMk aP
    have e := K.disks
    have aB := aL.prodMk aF
    rw [← j.map_eq] at e aL aB
    rw [AEMeasurable.map_map_of_aemeasurable aB j.measurable.aemeasurable, AEMeasurable.map_map_of_aemeasurable aL j.measurable.aemeasurable] at e
    exact e
  have ht : (seedLaw.map (info a)).map target ≪ P475.un := by
    rw [AEMeasurable.map_map_of_aemeasurable target_meas.aemeasurable h.mi]; exact hp
  have k := fiber (F := fun z : ℝ × (S05.D × Noise) => path (P1940.join (z.2.1,z.1) z.2.2)) (Q := fun z => P650.dsk (P1940.join (z.2.1,z.1) z.2.2))
    (aP.comp_quasiMeasurePreserving j.quasiMeasurePreserving) (aF.comp_quasiMeasurePreserving j.quasiMeasurePreserving) k0 target_meas ht
  have g := j.quasiMeasurePreserving.comp (qmp (ρ := (S05.K 2 1).prod noiseLaw) target_meas ht)
  have b1 : AEMeasurable (fun z : Info × (S05.D × Noise) => (z.1,path (P1940.join (z.2.1,target z.1) z.2.2))) ((seedLaw.map (info a)).prod ((S05.K 2 1).prod noiseLaw)) :=
    measurable_fst.aemeasurable.prodMk (aP.comp_quasiMeasurePreserving g)
  have b2 := b1.prodMk (aF.comp_quasiMeasurePreserving g)
  rw [← h.draw2] at k b1 b2
  have t : AEMeasurable (fun ζ => (info a ζ,(source a (info a ζ) (disk a ζ),noise a ζ))) seedLaw :=
    h.mi.prodMk (((source_meas a).comp_aemeasurable (h.mi.prodMk h.md)).prodMk h.mn)
  have k1 := (AEMeasurable.map_map_of_aemeasurable b2 t).symm.trans (k.trans (congrArg (fun M => Measure.prod M _) (AEMeasurable.map_map_of_aemeasurable b1 t)))
  simp only [sam_param]
  exact k1
end

end CriticalFK.P1940
