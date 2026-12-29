import CriticalFK.P927Records
import CriticalFK.P927Assembly

/-! Assemble pinch children from the incoming-prime coordinate. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P927
open S05 P474 P474.TameSamples

/-- The incoming access is the sole remaining coordinate on a valid cut. Its
value does not depend on the raw record's side, so the constant false is used. -/
def TameIncomingReader : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (P : TameSamples X) (γ : ℝ) (n : ℕ)
    (μ : Measure {x | P.valid n x}), IsFiniteMeasure μ →
    AEMeasurable (fun x : {x | P.valid n x} => incomingPrime (P.disk x) (P.geo x)
      (rawRecord γ (P.disk x) (P.geo x) (rationalPoint n) false)) μ

def repoint (c : PinchDisk S05.D) (p : ℂ) (t : ℝ≥0) : PinchDisk S05.D :=
  { c with
    disk := (c.disk.1, p)
    time := t
    prime := fun q => S04.boundaryLabel c.disk.1.2.2 p
      ((if c.side != c.positive then q else -q) / c.perimeter) }

theorem measurable_repoint : Measurable fun p : PinchDisk S05.D × ℂ × ℝ≥0 =>
    repoint p.1 p.2.1 p.2.2 := by
  have hc : Measurable fun p : PinchDisk S05.D × ℂ × ℝ≥0 =>
      (p.1.disk, p.1.time, p.1.side, p.1.positive, p.1.perimeter,
        p.1.root, p.1.chart, p.1.prime, p.1.boundary) :=
    (comap_measurable (fun c : PinchDisk S05.D =>
    (c.disk, c.time, c.side, c.positive, c.perimeter, c.root, c.chart,
      c.prime, c.boundary))).comp measurable_fst
  have hd := hc.fst
  have hs := hc.snd.snd.fst
  have hpos := hc.snd.snd.snd.fst
  have hl := hc.snd.snd.snd.snd.fst
  have hr := hc.snd.snd.snd.snd.snd.fst
  have hf := hc.snd.snd.snd.snd.snd.snd.fst
  have hb := hc.snd.snd.snd.snd.snd.snd.snd.snd
  have hp : Measurable fun p : PinchDisk S05.D × ℂ × ℝ≥0 =>
      (repoint p.1 p.2.1 p.2.2).prime := by
    apply measurable_pi_iff.2
    intro q
    have hn := (measurable_of_countable
      (fun b : Bool × Bool => if b.1 != b.2 then q else -q)).comp (hs.prodMk hpos)
    exact P91.measurable_label.comp (hd.fst.snd.snd.prodMk
      (measurable_snd.fst.prodMk (hn.div hl)))
  exact measurable_comap_iff.2 ((hd.fst.prodMk measurable_snd.fst).prodMk
    (measurable_snd.snd.prodMk (hs.prodMk (hpos.prodMk
      (hl.prodMk (hr.prodMk (hf.prodMk (hp.prodMk hb))))))))

theorem incomingPrime_rawRecord_side (γ : ℝ) (d : MarkedD) (g : Geometry)
    (q : ℂ) (i j : Bool) :
    incomingPrime d g (rawRecord γ d g q i) =
      incomingPrime d g (rawRecord γ d g q j) := rfl

variable {X : Type} [MeasurableSpace X] (P : TameSamples X)

theorem pinchChild_aemeasurable (hi : TameIncomingReader)
    (hc : ∀ x, S44.Steady (P.geo x)) (γ : ℝ) (n : ℕ)
    (μ : Measure {x | P.valid n x}) [IsFiniteMeasure μ] :
    AEMeasurable (fun x : {x | P.valid n x} =>
      pinchChild γ (P.disk x) (P.geo x)
        (rawRecord γ (P.disk x) (P.geo x) (rationalPoint n)
          (P474.birthSide (P.disk x) (P.geo x) (rationalPoint n)))) μ := by
  have hr := rawRecord_aemeasurable P hc γ n μ
  have hp := hi X P γ n μ inferInstance
  have ht : Measurable fun x : {x | P.valid n x} =>
      (quantumClock γ (P.disk x) (P.geo x)
        (birthTime (P.disk x) (P.geo x) (rationalPoint n)).toNNReal).toNNReal := by
    simpa only [P.clock_eq, P.birth_eq, rawTime, Function.comp_def] using
      ((P.clock_meas γ).comp (measurable_subtype_coe.prodMk
        ((P.rawTime_meas (rationalPoint n)).comp measurable_subtype_coe))).real_toNNReal
  exact measurable_repoint.comp_aemeasurable (hr.prodMk (hp.prodMk ht.aemeasurable))

theorem offspring_aemeasurable (hi : TameIncomingReader)
    (hc : ∀ x, S44.Steady (P.geo x)) (γ : ℝ) (μ : Measure X) [IsFiniteMeasure μ] :
    AEMeasurable (fun x => (run γ (P.disk x) (P.geo x)).offspring) μ := by
  apply aemeasurable_pi_iff.2
  intro n
  let V : Set X := {x | P.valid n x}
  have hv : MeasurableSet V := P.valid_meas n
  have hp : AEMeasurable (fun x => (run γ (P.disk x) (P.geo x)).offspring n)
      (μ.restrict V) := by
    apply (aemeasurable_restrict_iff_comap_subtype hv).2
    have h := MoT.measurable_some.comp_aemeasurable
      (pinchChild_aemeasurable P hi hc γ n (μ.comap ((↑) : V → X)))
    convert h using 1
    funext x
    have hx := (P.valid_iff n x.val).1 x.property
    change (rawCut γ (P.disk x) (P.geo x) n).map _ = some _
    rw [rawCut, ite_eq_left hx]
    rfl
  have hn : AEMeasurable (fun x => (run γ (P.disk x) (P.geo x)).offspring n)
      (μ.restrict Vᶜ) := by
    apply (aemeasurable_restrict_iff_comap_subtype hv.compl).2
    convert (measurable_const (a := (none : Option (PinchDisk S05.D)))).aemeasurable using 1
    funext x
    have hx : ¬ (P100.Cuts (P.disk x) (P.geo x) (rationalPoint n) ∧
        n = firstProbe (bornRegion (P.disk x) (P.geo x) (rationalPoint n))) :=
      fun h => x.property ((P.valid_iff n x.val).2 h)
    change (rawCut γ (P.disk x) (P.geo x) n).map _ = none
    rw [rawCut, ite_eq_right hx]
    rfl
  have h := aemeasurable_union_iff.2 ⟨hp, hn⟩
  simpa only [union_compl_self, Measure.restrict_univ] using h

theorem offspring_reader_of_incoming (hi : TameIncomingReader) : TameOffspringReader := by
  intro X _ P hc γ μ hμ
  letI := hμ
  exact offspring_aemeasurable P hi hc γ μ

end CriticalFK.P927
