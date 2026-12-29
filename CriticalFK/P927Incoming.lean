import CriticalFK.P927Limit
import CriticalFK.P927Offspring

/-! The incoming prime on the valid cuts of a tame family. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P927
open S05 P474 P474.TameSamples

theorem tameIncomingReader : TameIncomingReader := by
  intro X _ P γ n μ hμ
  letI := hμ
  let V := P.cutRegions n
  let Y := {x | P.valid n x} × ℝ≥0
  let Q : TameSamples Y := {
    disk := fun p => P.disk p.1
    geo := fun p => P.geo p.1
    disk_meas := P.disk_meas.comp (measurable_subtype_coe.comp measurable_fst)
    geo_meas := P.geo_meas.comp (measurable_subtype_coe.comp measurable_fst)
    marks := fun p => P.marks p.1
    tame := fun p => P.tame p.1 }
  let W : ComponentSamples Y := {
    region := fun p => V.region p.1
    meas := V.meas.comp measurable_fst
    sub := fun p => V.sub p.1
    conn := fun p => V.conn p.1
    closed := fun p => V.closed p.1 }
  let σ : {x | P.valid n x} → ℝ≥0 := fun x => P.rawTime (rationalPoint n) x
  have hσ : Measurable σ := (P.rawTime_meas _).comp measurable_subtype_coe
  have hv : Measurable fun p : Y => parentTrace (P.disk p.1) (P.geo p.1) p.2 :=
    Q.trace_meas measurable_snd
  have hr : Measurable fun p : Y => parentTrace (P.disk p.1) (P.geo p.1) (σ p.1) :=
    Q.trace_meas (hσ.comp measurable_fst)
  have hnorm (a : ℝ) : ‖S04.circleFrom 1 a‖ = 1 := by
    unfold S04.circleFrom; rw [one_mul, Complex.norm_exp_ofReal_mul_I]
  have hreg (x : {x | P.valid n x}) : points (V.region x) =
      bornRegion (P.disk x) (P.geo x) (rationalPoint n) := P.region_eq _ _
  let C : Y → ℂ → ℂ := fun p => componentChart (points (W.region p))
  have hu : MeasurableSet {p : Y | ∃! q, q ∈ S04.boundaryCircle ∧
      C p q = parentTrace (P.disk p.1) (P.geo p.1) p.2} :=
    P106.unique_meas (C := C)
      (fun p => (W.chart_cont p).comp P106.circleFrom_cont.continuousOn
        fun a _ => mem_closedBall_zero_iff.2 (hnorm a).le)
      (fun a _ => W.chart_meas measurable_const fun _ => (hnorm a).le) hv
  let I : {x | P.valid n x} → Set ℝ≥0 := fun x =>
    incomingTimes (P.disk x) (P.geo x)
      (rawRecord γ (P.disk x) (P.geo x) (rationalPoint n) false)
  have htime (x : {x | P.valid n x}) :
      (birthTime (P.disk x) (P.geo x) (rationalPoint n)).toNNReal = σ x := by
    rw [P.birth_eq]; rfl
  have hrec (x : {x | P.valid n x}) {q : ℂ} (hq : ‖q‖ ≤ 1) :
      (rawRecord γ (P.disk x) (P.geo x) (rationalPoint n) false).chart q =
        componentChart (points (V.region x)) q := by
    rw [hreg]
    exact ite_eq_left hq
  have hI : MeasurableSet {p : Y | p.2 ∈ I p.1} := by
    have h1 : MeasurableSet {p : Y | p.2 < σ p.1} :=
      measurableSet_lt measurable_snd (hσ.comp measurable_fst)
    convert h1.inter ((measurableSet_eq_fun hv hr).compl.inter hu) using 1
    ext p
    change (p.2 < (birthTime (P.disk p.1) (P.geo p.1) (rationalPoint n)).toNNReal ∧
      parentTrace (P.disk p.1) (P.geo p.1) p.2 ≠ parentTrace (P.disk p.1) (P.geo p.1)
        (birthTime (P.disk p.1) (P.geo p.1) (rationalPoint n)).toNNReal ∧ _) ↔ _
    rw [htime]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    refine existsUnique_congr fun q => and_congr_right fun hq => ?_
    rw [hrec p.1 (show ‖q‖ ≤ 1 from le_of_eq hq)]
  have hprime (x : {x | P.valid n x}) (z : ℂ) :
      primePreimage (rawRecord γ (P.disk x) (P.geo x) (rationalPoint n) false).chart z =
        primePreimage (componentChart (points (V.region x))) z := by
    unfold primePreimage
    simp only [hrec x (hnorm _).le]
  have hf : Measurable (Function.uncurry fun (x : {x | P.valid n x}) (s : ℝ≥0) =>
      primePreimage (rawRecord γ (P.disk x) (P.geo x) (rationalPoint n) false).chart
        (parentTrace (P.disk x) (P.geo x) s)) := by
    simp only [hprime]
    exact W.prime_meas hv
  have h := totalIncomingLimit _ μ hμ I σ _ hI hσ hf
    (fun x s hs => by rw [← htime]; exact hs.1) (fun x => P.rawTime_pos x.property)
  convert h using 1
  funext x
  rw [← htime x]
  rfl

end CriticalFK.P927
