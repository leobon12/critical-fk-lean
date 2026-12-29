import CriticalFK.P474TotalCharts
import CriticalFK.P474TameSides
import CriticalFK.P474TameCount

/-! A cut record with its side supplied separately. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P474
open S05

def rawRecord (γ : ℝ) (d : MarkedD) (g : Geometry) (q : ℂ) (side : Bool) : PinchDisk S05.D :=
  let s := birthTime d g q
  let f := componentChart (bornRegion d g q)
  let ds := pulledDisk γ d.1.1 f
  let root := parentTrace d g s.toNNReal
  let p := primePreimage f root
  let l := (ds.2.2 univ).toReal
  { disk := (ds, p), time := s.toNNReal, side := side
    positive := decide (isPositiveBirth g s.toNNReal)
    perimeter := l, root := root, chart := f, boundary := ds.2.2
    prime := fun h => S04.boundaryLabel ds.2.2 p ((if side then h else -h) / l) }

theorem rawRecord_side (γ : ℝ) (d : MarkedD) (g : Geometry) (q : ℂ) :
    rawRecord γ d g q (S05.birthSide d g q) = P100.recd γ d g q := rfl

namespace TameSamples
variable {X : Type} [MeasurableSpace X] (P : TameSamples X)

theorem rawRecord_meas
    (radialExtension_outside : ∀ f z, 1 < ‖z‖ → S05.radialExtension f z = 0)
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
      componentChart (bornRegion (P.disk x) (P.geo x) (rationalPoint n)) := by
    apply measurable_pi_iff.2
    intro z
    simpa only [V, cutRegions, P.region_eq] using
      V.chart_meas_all radialExtension_outside (measurable_const (a := z))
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
    (radialExtension_outside : ∀ f z, 1 < ‖z‖ → S05.radialExtension f z = 0)
    (hc : ∀ x, S44.Steady (P.geo x)) (γ : ℝ) (n : ℕ)
    (μ : Measure {x | P.valid n x}) [SFinite μ] :
    AEMeasurable (fun x : {x | P.valid n x} => rawRecord γ (P.disk x) (P.geo x)
      (rationalPoint n) (P474.birthSide (P.disk x) (P.geo x) (rationalPoint n))) μ := by
  have hs := P.side_measurable_on_valid hc n μ
  have hm := P.rawRecord_meas radialExtension_outside γ n hs.measurable_mk
  apply hm.aemeasurable.congr
  filter_upwards [hs.ae_eq_mk] with x hx
  rw [hx]

end TameSamples
end CriticalFK.P474
