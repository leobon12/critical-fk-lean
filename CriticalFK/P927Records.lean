import CriticalFK.P927Coordinates

/-! Closed-disk raw records, with the least excursion side. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P927
open S05 P474 P474.TameSamples
variable {X : Type} [MeasurableSpace X] (P : TameSamples X)

theorem rawRecord_meas
    (γ : ℝ) (n : ℕ) {side : {x | P.valid n x} → Bool} (hside : Measurable side) :
    Measurable fun x : {x | P.valid n x} =>
      rawRecord γ (P.disk x) (P.geo x) (rationalPoint n) (side x) := by
  let V := P.cutRegions n
  let Q : TameSamples {x | P.valid n x} := {
    disk := fun x => P.disk x
    geo := fun x => P.geo x
    disk_meas := P.disk_meas.comp measurable_subtype_coe
    geo_meas := P.geo_meas.comp measurable_subtype_coe
    marks := fun x => P.marks x
    tame := fun x => P.tame x }
  have ht : Measurable fun x : {x | P.valid n x} =>
      (birthTime (P.disk x) (P.geo x) (rationalPoint n)).toNNReal := by
    simpa only [P.birth_eq, rawTime, Function.comp_def] using
      (P.rawTime_meas (rationalPoint n)).comp measurable_subtype_coe
  have hr := Q.trace_meas ht
  have hf : Measurable fun x : {x | P.valid n x} =>
      closedComponentChart (bornRegion (P.disk x) (P.geo x) (rationalPoint n)) := by
    apply measurable_pi_iff.2
    intro z
    simpa only [V, cutRegions, P.region_eq] using
      V.closedChart_meas (measurable_const (a := z))
  have hd : Measurable fun x : {x | P.valid n x} =>
      pulledDisk γ (P.disk x).1.1
        (componentChart (bornRegion (P.disk x) (P.geo x) (rationalPoint n))) := by
    simpa only [V, cutRegions, P.region_eq] using
      V.pulledDisk_meas γ Q.disk_meas.fst.fst
  have hp : Measurable fun x : {x | P.valid n x} =>
      primePreimage (componentChart (bornRegion (P.disk x) (P.geo x) (rationalPoint n)))
        (parentTrace (P.disk x) (P.geo x)
          (birthTime (P.disk x) (P.geo x) (rationalPoint n)).toNNReal) := by
    simpa only [V, cutRegions, P.region_eq] using V.prime_meas hr
  have hb := hd.snd.snd
  have hl := (P91.measurable_mass.comp hb).ennreal_toReal
  have hpos : Measurable fun x : {x | P.valid n x} =>
      decide (isPositiveBirth (P.geo x)
        (birthTime (P.disk x) (P.geo x) (rationalPoint n)).toNNReal) := by
    apply measurable_to_bool
    convert Q.positive_meas ht using 1
    ext x
    simp [Q]
  have hprime : Measurable fun x : {x | P.valid n x} =>
      (rawRecord γ (P.disk x) (P.geo x) (rationalPoint n) (side x)).prime := by
    apply measurable_pi_iff.2
    intro q
    have hs : Measurable fun x => if side x then q else -q :=
      (measurable_of_countable (fun b : Bool => if b then q else -q)).comp hside
    exact P91.measurable_label.comp (hb.prodMk (hp.prodMk (hs.div hl)))
  exact measurable_comap_iff.2 ((hd.prodMk hp).prodMk (ht.prodMk (hside.prodMk
    (hpos.prodMk (hl.prodMk (hr.prodMk (hf.prodMk
      (hprime.prodMk (measurable_subtype_coe.comp hb)))))))))

theorem rawRecord_aemeasurable
    (hc : ∀ x, S44.Steady (P.geo x)) (γ : ℝ) (n : ℕ)
    (μ : Measure {x | P.valid n x}) [SFinite μ] :
    AEMeasurable (fun x : {x | P.valid n x} => rawRecord γ (P.disk x) (P.geo x)
      (rationalPoint n) (P474.birthSide (P.disk x) (P.geo x) (rationalPoint n))) μ := by
  have hs := P.side_measurable_on_valid hc n μ
  have hm := rawRecord_meas P γ n hs.measurable_mk
  apply hm.aemeasurable.congr
  filter_upwards [hs.ae_eq_mk] with x hx
  rw [hx]


end CriticalFK.P927
