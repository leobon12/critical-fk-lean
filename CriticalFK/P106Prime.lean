import CriticalFK.P106Field
import CriticalFK.P106Zero
import CriticalFK.P106Limit

/-! P106: the incoming access of a cut is a measurable function of the branch, up to null sets. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal Classical
namespace CriticalFK.P106
open CriticalFK.S05

/-- The chart on the closed disk. -/
def CB (n : ℕ) (g : Geometry) (z : ℂ) : ℂ := limUnder atTop fun k : ℕ =>
  MoT.S05M2.rmap (WW (rationalPoint n) g) (rationalPoint n) (((1 - 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z)

theorem CB_meas (n : ℕ) (z : ℂ) : Measurable fun g => CB n g z := by
  refine measurable_limUnder fun k => ?_
  have h : Measurable fun g : Geometry => (WW (rationalPoint n) g, rationalPoint n,
      ((1 - 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z) := (WW_meas _).prodMk measurable_const
  exact MoT.S05M2.measurable_rmap.comp h

theorem CB_eq {g : Geometry} (hg : Gen g) {n : ℕ} (hv : Vd n g) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    componentChart (bornRegion d0 g (rationalPoint n)) z = CB n g z := by
  have hC := (cut_chart hg hv).cont
  have ht : Tendsto (fun k : ℕ => (1 - 1 / ((k : ℝ) + 1) : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_sub 1
  have h1 : ∀ k : ℕ, ‖((1 - 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z‖ < 1 := fun k => by
    have a : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have b : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc _ ≤ (1 - 1 / ((k : ℝ) + 1)) * 1 := mul_le_mul_of_nonneg_left hz (by linarith)
      _ < 1 := by linarith
  have h2 : Tendsto (fun k : ℕ => ((1 - 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z) atTop (𝓝[Metric.closedBall 0 1] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have := ((Complex.continuous_ofReal.tendsto 1).comp ht).mul_const z
      simpa using this
    · exact mem_closedBall_zero_iff.2 (h1 k).le
  have h3 := (hC z (mem_closedBall_zero_iff.2 hz)).tendsto.comp h2
  refine (h3.congr fun k => ?_).limUnder_eq.symm
  exact chart_eq hg hv (mem_ball_zero_iff.2 (h1 k))

/-- The incoming times and the incoming access of the cut. -/
def IT (n : ℕ) (g : Geometry) (s : ℝ≥0) : Prop :=
  s < ct (rationalPoint n) g ∧ parentTrace d0 g s ≠ parentTrace d0 g (ct (rationalPoint n) g) ∧
    ∃! q, q ∈ S04.boundaryCircle ∧ componentChart (bornRegion d0 g (rationalPoint n)) q = parentTrace d0 g s

def PN (n : ℕ) (g : Geometry) : ℂ := limUnder (𝓝[{s | IT n g s}] (ct (rationalPoint n) g)) fun s =>
  primePreimage (componentChart (bornRegion d0 g (rationalPoint n))) (parentTrace d0 g s)

theorem PN_eq {g : Geometry} {n : ℕ} {c : PinchDisk S05.D} (h1 : c.time = ct (rationalPoint n) g)
    (h2 : c.root = parentTrace d0 g (ct (rationalPoint n) g))
    (h3 : c.chart = componentChart (bornRegion d0 g (rationalPoint n))) : incomingPrime d0 g c = PN n g := by
  unfold incomingPrime incomingTimes PN IT
  rw [h1, h2, h3]

variable {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Geometry} {n : ℕ}

theorem PN_meas (mG : Measurable G) (hG : ∀ ω, Gen (G ω) ∧ Vd n (G ω)) (μ : Measure Ω) [SFinite μ]
    (hp : ∀ ω, (𝓝[{s | IT n (G ω) s}] (ct (rationalPoint n) (G ω))).NeBot ∧
      Tendsto (fun s => primePreimage (componentChart (bornRegion d0 (G ω) (rationalPoint n))) (parentTrace d0 (G ω) s))
        (𝓝[{s | IT n (G ω) s}] (ct (rationalPoint n) (G ω))) (𝓝 (PN n (G ω)))) :
    AEMeasurable (fun ω => PN n (G ω)) μ := by
  have hS : Measurable fun ω => ct (rationalPoint n) (G ω) := (ct_meas _).comp mG
  have hnorm : ∀ a : ℝ, ‖S04.circleFrom 1 a‖ = 1 := fun a => by
    unfold S04.circleFrom; rw [one_mul, Complex.norm_exp_ofReal_mul_I]
  -- the chart along the circle
  have hc : ∀ p : Ω × ℝ≥0, ContinuousOn (fun a => CB n (G p.1) (S04.circleFrom 1 a)) (Icc 0 1) := fun p => by
    have h := (cut_chart (hG p.1).1 (hG p.1).2).cont.comp (circleFrom_cont.continuousOn (s := Icc 0 1))
      fun a _ => mem_closedBall_zero_iff.2 (hnorm a).le
    exact h.congr fun a _ => (CB_eq (hG p.1).1 (hG p.1).2 (hnorm a).le).symm
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, Measurable fun p : Ω × ℝ≥0 => CB n (G p.1) (S04.circleFrom 1 t) := fun t _ =>
    (CB_meas n _).comp (mG.comp measurable_fst)
  have hv : Measurable fun p : Ω × ℝ≥0 => PT (G p.1) p.2 := PT_meas (mG.comp measurable_fst) measurable_snd
  have hr : Measurable fun p : Ω × ℝ≥0 => PT (G p.1) (ct (rationalPoint n) (G p.1)) :=
    PT_meas (mG.comp measurable_fst) (hS.comp measurable_fst)
  have mI : MeasurableSet {p : Ω × ℝ≥0 | IT n (G p.1) p.2} := by
    have h1 : MeasurableSet {p : Ω × ℝ≥0 | p.2 < ct (rationalPoint n) (G p.1)} :=
      measurableSet_lt measurable_snd (hS.comp measurable_fst)
    have h2 := (measurableSet_eq_fun hv hr).compl
    have h3 := unique_meas (C := fun p : Ω × ℝ≥0 => CB n (G p.1)) hc hm hv
    convert h1.inter (h2.inter h3) using 1
    ext p
    show IT n (G p.1) p.2 ↔ _ ∧ (¬ _ ∧ _)
    unfold IT
    rw [PT_eq (hG p.1).1, PT_eq (hG p.1).1]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    refine existsUnique_congr fun q => and_congr_right fun hq => ?_
    rw [CB_eq (hG p.1).1 (hG p.1).2 (le_of_eq hq)]
  have mF : Measurable fun p : Ω × ℝ≥0 =>
      primePreimage (componentChart (bornRegion d0 (G p.1) (rationalPoint n))) (parentTrace d0 (G p.1) p.2) := by
    have h := circleFrom_cont.measurable.comp (first_meas hc hm hv)
    convert h using 1
    funext p
    unfold primePreimage first
    simp only [Function.comp_apply]
    congr 2
    ext a
    refine and_congr_right fun _ => ?_
    rw [CB_eq (hG p.1).1 (hG p.1).2 (hnorm a).le, PT_eq (hG p.1).1]
  have h1 : AEMeasurable (fun ω => (PN n (G ω)).re) μ :=
    limit_meas μ mI hS (Complex.measurable_re.comp mF) (fun ω s h => h.1) (fun ω => (hp ω).1)
      fun ω => (Complex.continuous_re.tendsto _).comp (hp ω).2
  have h2 : AEMeasurable (fun ω => (PN n (G ω)).im) μ :=
    limit_meas μ mI hS (Complex.measurable_im.comp mF) (fun ω s h => h.1) (fun ω => (hp ω).1)
      fun ω => (Complex.continuous_im.tendsto _).comp (hp ω).2
  have h3 := (Complex.measurable_ofReal.comp_aemeasurable h1).add
    ((Complex.measurable_ofReal.comp_aemeasurable h2).mul_const Complex.I)
  refine h3.congr (ae_of_all _ fun ω => ?_)
  exact Complex.re_add_im _

end CriticalFK.P106
