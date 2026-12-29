import CriticalFK.P1945Root
import CriticalFK.P1945Read
import CriticalFK.P1945Field
import CriticalFK.P227Condition
import CriticalFK.P1637Bare

/-! P1945, part 5: **chart and field of the disk at A as random variables** on (scenes × tapes): `chart_eq` (the chart is a Borel function of frame and state),
`field_fresh` (the field is independent of frame and state), `disk_fresh` (the disk is independent of length, rim, sign, marks). `descend`: what is measurable
after a map is measurable on the image. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1945
open S44 (levelLaw)
open P1854 P650 P1940
open P908 (Coord toCoord)

/-! ### General -/

/-- **Measurability goes down to an image law.** -/
theorem descend {X Y Z : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] [Nonempty Z] {μ : Measure X} [IsFiniteMeasure μ] {g : X → Y} (hg : AEMeasurable g μ) {f : Y → Z}
    (h : AEMeasurable (fun x => f (g x)) μ) : AEMeasurable f (μ.map g) := by
  refine NullMeasurable.aemeasurable fun s hs => ?_
  let N := toMeasurable μ {x | ¬(g x = hg.mk g x ∧ f (g x) = h.mk _ x)}
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN : μ N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 (hg.ae_eq_mk.and h.ae_eq_mk)
  have hG : ∀ x, x ∉ N → g x = hg.mk g x ∧ f (g x) = h.mk _ x := fun x hx => by_contra fun k => hx (subset_toMeasurable _ _ k)
  have e : μ.map g = μ.map (hg.mk g) := Measure.map_congr hg.ae_eq_mk
  rw [e]
  have n1 : NullMeasurableSet (hg.mk g '' (Nᶜ ∩ h.mk _ ⁻¹' s)) (μ.map (hg.mk g)) :=
    InteractingSLE.nullMeasurableSet_image_of_measurable hg.measurable_mk (mN.compl.inter (h.measurable_mk hs)) _
  have n2 : NullMeasurableSet (hg.mk g '' Nᶜ) (μ.map (hg.mk g)) :=
    InteractingSLE.nullMeasurableSet_image_of_measurable hg.measurable_mk mN.compl _
  have h0 : ∀ᵐ y ∂μ.map (hg.mk g), y ∈ hg.mk g '' Nᶜ := by
    refine ae_iff.2 ?_
    rw [show {y | ¬y ∈ hg.mk g '' Nᶜ} = (hg.mk g '' Nᶜ)ᶜ from rfl, Measure.map_apply₀ hg.measurable_mk.aemeasurable n2.compl]
    exact measure_mono_null (fun x hx => by_contra fun k => hx ⟨x, k, rfl⟩) hN
  refine n1.congr (h0.mono fun y hy => propext ⟨?_, fun hs' => ?_⟩)
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    obtain ⟨a, b⟩ := hG x hx
    show f (hg.mk g x) ∈ s
    rw [← a, b]; exact hx'
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨a, b⟩ := hG x hx
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    show h.mk _ x ∈ s
    rw [← b, a]; exact hs'

theorem scene_borel : StandardBorelSpace Scene := by
  have h1 : StandardBorelSpace S10.AuxiliaryField := P206.auxiliary_standardBorel
  have h2 : StandardBorelSpace S09.SphereMarked := inferInstance
  have h3 : StandardBorelSpace SideMap := side_standard
  infer_instance

/-! ### The seed of a side -/

variable {Λ : Measure Scene}

/-- Frame of the scene and state of the address. -/
abbrev Shown := Frame × Sta
def shownAt (A : Adr) (p : Scene × Tapes) : Shown := (frameOf p.1,sta A.2 (seedAt A.1 p))
def fieldAt (A : Adr) (p : Scene × Tapes) : Fld dWin := P1940.field A.2 (seedAt A.1 p)

theorem k_prob : IsProbabilityMeasure (S05.K 2 1) := inferInstance

/-- Frame and seed. -/
theorem frame_seed (h : IsScene Λ) (b : Bool) : (Λ.prod tapesLaw).map (fun p => (frameOf p.1,seedAt b p)) =
    ((Λ.map frameOf).prod ((levelLaw 0).prod tapeLaw)).map fun z => (z.1,((z.1.2.1 b,z.2.1),z.2.2)) := by
  have m : Measurable fun z : Frame × (Fld dWin × Tape) => ((z.1,((z.1.2.1 b,z.2.1),z.2.2)) : Frame × P1854.Seed) :=
    measurable_fst.prodMk ((((measurable_pi_apply b).comp measurable_fst.snd.fst).prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  have m1 : Measurable fun p : Scene × Tapes => (frameOf p.1,fill b p) := (frame_meas.comp measurable_fst).prodMk (fill_meas b)
  rw [← fill_law h b]
  exact (Measure.map_map m m1).symm

theorem disk_law (h : IsScene Λ) (b : Bool) : (Λ.map frameOf).map (fun x => x.2.1 b) = S05.K 2 1 := by
  have := P1361.mixedLength_prob
  have m : Measurable fun x : Frame => (x.1,x.2.1 b) := measurable_fst.prodMk ((measurable_pi_apply b).comp measurable_snd.fst)
  have e := congrArg (Measure.map Prod.snd) (frame_disk h b)
  rw [Measure.map_map measurable_snd m, Measure.map_snd_prod, measure_univ, one_smul] at e
  exact e

theorem len_seed (h : IsScene Λ) (b : Bool) : (Λ.prod tapesLaw).map (fun p => (p.1.len,seedAt b p)) = S48.mixedLength.prod seedLaw := by
  have := h.prob
  have : IsProbabilityMeasure (Λ.map frameOf) := (Measure.isProbabilityMeasure_map_iff frame_meas.aemeasurable).2 inferInstance
  have := P1361.mixedLength_prob
  have m : Measurable fun z : Frame × (Fld dWin × Tape) => ((z.1,((z.1.2.1 b,z.2.1),z.2.2)) : Frame × P1854.Seed) :=
    measurable_fst.prodMk ((((measurable_pi_apply b).comp measurable_fst.snd.fst).prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  have m1 : Measurable fun z : Frame × P1854.Seed => (z.1.1,z.2) := measurable_fst.fst.prodMk measurable_snd
  have m0 : Measurable fun p : Scene × Tapes => (frameOf p.1,seedAt b p) := (frame_meas.comp measurable_fst).prodMk (seedAt_meas b)
  have e := congrArg (Measure.map fun z : Frame × P1854.Seed => (z.1.1,z.2)) (frame_seed h b)
  rw [Measure.map_map m1 m0, Measure.map_map m1 m] at e
  refine e.trans ?_
  have m3 : Measurable fun x : Frame => (x.1,x.2.1 b) := measurable_fst.prodMk ((measurable_pi_apply b).comp measurable_snd.fst)
  have q1 : MeasurePreserving (fun x : Frame => (x.1,x.2.1 b)) (Λ.map frameOf) (S48.mixedLength.prod (S05.K 2 1)) := ⟨m3, frame_disk h b⟩
  have q2 := measurePreserving_prodAssoc S48.mixedLength (S05.K 2 1) ((levelLaw 0).prod tapeLaw)
  have q3 := (measurePreserving_prodAssoc (S05.K 2 1) (levelLaw 0) tapeLaw).symm
  exact (((MeasurePreserving.id S48.mixedLength).prod q3).comp (q2.comp (q1.prod (MeasurePreserving.id ((levelLaw 0).prod tapeLaw))))).map_eq

theorem seed_pres (h : IsScene Λ) (b : Bool) : MeasurePreserving (seedAt b) (Λ.prod tapesLaw) seedLaw := by
  have := P1361.mixedLength_prob
  refine ⟨seedAt_meas b, ?_⟩
  have m : Measurable fun p : Scene × Tapes => (p.1.len,seedAt b p) := (frame_meas.fst.comp measurable_fst).prodMk (seedAt_meas b)
  have e := congrArg (Measure.map Prod.snd) (len_seed h b)
  rw [Measure.map_map measurable_snd m, Measure.map_snd_prod, measure_univ, one_smul] at e
  exact e

/-! ### Freshness -/

section
variable (h : IsScene Λ) (K : Known) (A : Adr)
include h K

theorem shown_meas : AEMeasurable (shownAt A) (Λ.prod tapesLaw) :=
  (frame_meas.comp measurable_fst).aemeasurable.prodMk ((all_ae K A.2).1.ms.comp_quasiMeasurePreserving (seed_pres h A.1).quasiMeasurePreserving)

theorem fieldAt_meas : AEMeasurable (fieldAt A) (Λ.prod tapesLaw) :=
  (all_ae K A.2).1.mf.comp_quasiMeasurePreserving (seed_pres h A.1).quasiMeasurePreserving

/-- **The field at A is free, given frame, disk and place.** -/
theorem field_fresh : (Λ.prod tapesLaw).map (fun p => (shownAt A p,fieldAt A p)) = ((Λ.prod tapesLaw).map (shownAt A)).prod (levelLaw 0) := by
  have := h.prob
  have pF : IsProbabilityMeasure (Λ.map frameOf) := (Measure.isProbabilityMeasure_map_iff frame_meas.aemeasurable).2 inferInstance
  obtain ⟨b, a⟩ := A
  have H := (all_ae K a).1
  have j : MeasurePreserving (fun z : S05.D × (Fld dWin × Tape) => (((z.1,z.2.1),z.2.2) : P1854.Seed)) ((S05.K 2 1).prod ((levelLaw 0).prod tapeLaw)) seedLaw :=
    (measurePreserving_prodAssoc (S05.K 2 1) (levelLaw 0) tapeLaw).symm
  have aF : AEMeasurable (fun z : S05.D × (Fld dWin × Tape) => sta a ((z.1,z.2.1),z.2.2)) ((S05.K 2 1).prod ((levelLaw 0).prod tapeLaw)) :=
    H.ms.comp_quasiMeasurePreserving j.quasiMeasurePreserving
  have aQ : AEMeasurable (fun z : S05.D × (Fld dWin × Tape) => P1940.field a ((z.1,z.2.1),z.2.2)) ((S05.K 2 1).prod ((levelLaw 0).prod tapeLaw)) :=
    H.mf.comp_quasiMeasurePreserving j.quasiMeasurePreserving
  have k0 : ((S05.K 2 1).prod ((levelLaw 0).prod tapeLaw)).map (fun z => ((z.1,sta a ((z.1,z.2.1),z.2.2)),P1940.field a ((z.1,z.2.1),z.2.2))) =
      (((S05.K 2 1).prod ((levelLaw 0).prod tapeLaw)).map fun z => (z.1,sta a ((z.1,z.2.1),z.2.2))).prod (levelLaw 0) := by
    have e := root_ind K a
    unfold RootInd at e
    have a1 := (rsta_meas H).prodMk H.mf
    have a2 := rsta_meas H
    rw [← j.map_eq] at e a1 a2
    rw [AEMeasurable.map_map_of_aemeasurable a1 j.measurable.aemeasurable, AEMeasurable.map_map_of_aemeasurable a2 j.measurable.aemeasurable] at e
    exact e
  have mc : Measurable fun x : Frame => x.2.1 b := (measurable_pi_apply b).comp measurable_snd.fst
  have k := fiber aF aQ k0 (μ := Λ.map frameOf) mc (by rw [disk_law h b])
  have m : Measurable fun z : Frame × (Fld dWin × Tape) => ((z.1,((z.1.2.1 b,z.2.1),z.2.2)) : Frame × P1854.Seed) :=
    measurable_fst.prodMk ((((measurable_pi_apply b).comp measurable_fst.snd.fst).prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  have pl : MeasurePreserving (fun p : Scene × Tapes => (frameOf p.1,fill b p)) (Λ.prod tapesLaw) ((Λ.map frameOf).prod ((levelLaw 0).prod tapeLaw)) :=
    ⟨(frame_meas.comp measurable_fst).prodMk (fill_meas b), fill_law h b⟩
  have a1 : AEMeasurable (shownAt (b,a)) (Λ.prod tapesLaw) := shown_meas h K (b,a)
  have q := qmp (ρ := (levelLaw 0).prod tapeLaw) (ν := S05.K 2 1) (μ := Λ.map frameOf) mc (by rw [disk_law h b])
  have b1 : AEMeasurable (fun z : Frame × (Fld dWin × Tape) => (z.1,sta a ((z.1.2.1 b,z.2.1),z.2.2))) ((Λ.map frameOf).prod ((levelLaw 0).prod tapeLaw)) :=
    measurable_fst.aemeasurable.prodMk (aF.comp_quasiMeasurePreserving q)
  have b2 := b1.prodMk (aQ.comp_quasiMeasurePreserving q)
  rw [← pl.map_eq] at k b1 b2
  exact (AEMeasurable.map_map_of_aemeasurable b2 pl.measurable.aemeasurable).symm.trans
    (k.trans (congrArg (fun M => Measure.prod M _) (AEMeasurable.map_map_of_aemeasurable b1 pl.measurable.aemeasurable)))

/-- Length of the central loop with rim, size, sign, marks. -/
def lenInfo (A : Adr) (p : Scene × Tapes) : ℝ × Info := (p.1.len,info A.2 (seedAt A.1 p))
def diskOf (A : Adr) (p : Scene × Tapes) : S05.D := P1940.disk A.2 (seedAt A.1 p)

/-- **The disk at A is a critical disk, given its length.** -/
theorem disk_fresh : (Λ.prod tapesLaw).map (fun p => (lenInfo A p,diskOf A p)) = ((Λ.prod tapesLaw).map (lenInfo A)).prod (S05.K 2 1) := by
  have := P1361.mixedLength_prob
  obtain ⟨b, a⟩ := A
  have H := (all_ae K a).1
  have := H.probi
  have q : MeasurePreserving (fun p : Scene × Tapes => (p.1.len,seedAt b p)) (Λ.prod tapesLaw) (S48.mixedLength.prod seedLaw) :=
    ⟨(frame_meas.fst.comp measurable_fst).prodMk (seedAt_meas b), len_seed h b⟩
  have i1 : AEMeasurable (fun z : ℝ × P1854.Seed => (z.1,info a z.2)) (S48.mixedLength.prod seedLaw) :=
    measurable_fst.aemeasurable.prodMk (H.mi.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have i2 : AEMeasurable (fun z : ℝ × P1854.Seed => (z.1,(info a z.2,P1940.disk a z.2))) (S48.mixedLength.prod seedLaw) :=
    measurable_fst.aemeasurable.prodMk ((H.mi.prodMk H.md).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have e1 : (S48.mixedLength.prod seedLaw).map (fun z => (z.1,info a z.2)) = S48.mixedLength.prod (seedLaw.map (info a)) := by
    have := map_prod_ae (μ := S48.mixedLength) (ν := seedLaw) (f := id) (g := info a) aemeasurable_id H.mi
    rw [Measure.map_id] at this; exact this
  have e2 : (S48.mixedLength.prod seedLaw).map (fun z => (z.1,(info a z.2,P1940.disk a z.2))) =
      S48.mixedLength.prod ((seedLaw.map (info a)).prod (S05.K 2 1)) := by
    have := map_prod_ae (μ := S48.mixedLength) (ν := seedLaw) (f := id) (g := fun ζ => (info a ζ,P1940.disk a ζ)) aemeasurable_id (H.mi.prodMk H.md)
    rw [Measure.map_id, H.dsk] at this; exact this
  have r := (measurePreserving_prodAssoc S48.mixedLength (seedLaw.map (info a)) (S05.K 2 1)).symm
  have e3 := r.map_eq
  rw [← e2, AEMeasurable.map_map_of_aemeasurable r.measurable.aemeasurable i2, ← e1] at e3
  have j1 := (AEMeasurable.map_map_of_aemeasurable (by rw [q.map_eq]; exact i1) q.measurable.aemeasurable).symm
  have j2 := (AEMeasurable.map_map_of_aemeasurable (by rw [q.map_eq]; exact r.measurable.comp_aemeasurable i2) q.measurable.aemeasurable).symm
  rw [q.map_eq] at j1 j2
  exact j2.trans (e3.trans (congrArg (fun M => Measure.prod M _) j1.symm))

end

end CriticalFK.P1945
