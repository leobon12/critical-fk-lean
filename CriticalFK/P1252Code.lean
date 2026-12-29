import CriticalFK.P1187Value
import CriticalFK.P206BoundaryDistance
import CriticalFK.P209Half

/-! P1252: the boundary value of a harmonic mean at the points of an open set `U`, on a compact
set `K`, as a measurable condition on countably many point readings. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P1252
open S10 P206

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- Uniform convergence to `e` near `K` in every rational ball which is compact in `U`. -/
def Code (U A : Window) (K : Region) (g : PlaneField) (e : ℝ) : Prop := ∀ i m : ℕ,
  closedBall (rationalPoint i) (1 / ((m : ℝ) + 1)) ⊆ points U →
    BoundaryZeroCode (ball (rationalPoint i) (1 / ((m : ℝ) + 1)) ∩ points A) (boundaryDistance K)
      fun z => P1187.value g z - e

theorem section_measurable {Ω : Type} [MeasurableSpace Ω] {F : Ω × ℂ → ℝ} (hF : Measurable F)
    (z : ℂ) : Measurable fun ω => F (ω, z) := hF.comp measurable_prodMk_right

theorem code_measurable {Ω : Type} [MeasurableSpace Ω] {U A : Ω → Window} (hU : Measurable U)
    (hA : Measurable A) {W : Ω → S10.Wall} (hW : Measurable W) {g : Ω → PlaneField}
    (hg : Measurable g) {e : Ω → ℝ} (he : Measurable e) :
    MeasurableSet {ω | Code (U ω) (A ω) (W ω).loop.trace (g ω) (e ω)} := by
  have hv : ∀ z : ℂ, Measurable fun ω => P1187.value (g ω) z := by
    have h0 := section_measurable (P1187.measurable_value hg)
    exact h0
  simp only [Code, ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun m => ?_
  have h1 : MeasurableSet {ω | closedBall (rationalPoint i) (1 / ((m : ℝ) + 1)) ⊆
      points (U ω)} := hU (Lib.N2_3.measurableSet_subset_window (isCompact_closedBall _ _))
  have h2 : MeasurableSet {ω | BoundaryZeroCode
      (ball (rationalPoint i) (1 / ((m : ℝ) + 1)) ∩ points (A ω))
      (boundaryDistance (W ω).loop.trace) fun z => P1187.value (g ω) z - e ω} := by
    refine measurableSet_boundaryZeroCode (fun z => ?_)
      (fun z => (measurable_wall_boundaryDistance z).comp hW) fun z => (hv z).sub he
    by_cases hz : z ∈ ball (rationalPoint i) (1 / ((m : ℝ) + 1))
    · have h3 : MeasurableSet {ω | {z} ⊆ points (A ω)} :=
        hA (Lib.N2_3.measurableSet_subset_window (isCompact_singleton (x := z)))
      simpa only [mem_inter_iff, hz, true_and, singleton_subset_iff] using h3
    · simp only [mem_inter_iff, hz, false_and]
      exact MeasurableSet.empty
  convert h1.compl.union h2 using 1
  ext ω
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
  tauto

variable {U A : Window} {K : Region} {g : PlaneField} {e : ℝ} {v : ℂ → ℝ}

theorem code_iff (hv : ContinuousOn v (points A))
    (hr : ∀ z ∈ points A, P1187.value g z = v z) (i m : ℕ) :
    BoundaryZeroCode (ball (rationalPoint i) (1 / ((m : ℝ) + 1)) ∩ points A) (boundaryDistance K)
        (fun z => P1187.value g z - e) ↔
      BoundaryZero (ball (rationalPoint i) (1 / ((m : ℝ) + 1)) ∩ points A) (boundaryDistance K)
        fun z => v z - e := by
  rw [boundaryZeroCode_congr (show EqOn (fun z => P1187.value g z - e) (fun z => v z - e)
    (ball (rationalPoint i) (1 / ((m : ℝ) + 1)) ∩ points A) from fun z hz => by
      simp only [hr z hz.2])]
  exact boundaryZeroCode_iff (isOpen_ball.inter A.isOpen) (continuous_boundaryDistance K)
    ((hv.mono inter_subset_right).sub continuousOn_const)

theorem distance_zero (hK : IsClosed K) (hne : K.Nonempty) (z : ℂ) :
    boundaryDistance K z = 0 ↔ pt z ∈ K := (hK.mem_iff_infDist_zero hne).symm

theorem code_of_values (hK : IsClosed K) (hne : K.Nonempty) (hv : ContinuousOn v (points A))
    (hr : ∀ z ∈ points A, P1187.value g z = v z)
    (h : ∀ z ∈ points U, pt z ∈ K → Tendsto v (𝓝[points A] z) (𝓝 e)) :
    Code U A K g e := by
  intro i m hsub
  rw [code_iff hv hr]
  intro ε hε
  by_contra hcon
  push Not at hcon
  choose y hy hd hbig using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz, φ, hφ, hlim⟩ := (isCompact_closedBall (rationalPoint i)
    (1 / ((m : ℝ) + 1))).tendsto_subseq fun n => ball_subset_closedBall (hy n).1
  have h0 : boundaryDistance K z = 0 := by
    refine le_antisymm ?_ infDist_nonneg
    exact le_of_tendsto_of_tendsto' (((continuous_boundaryDistance K).tendsto z).comp hlim)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) fun n => (hd (φ n)).le
  have h1 := (h z (hsub hz) ((distance_zero hK hne z).1 h0)).comp
    (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (hy (φ n)).2⟩)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 h1 ε hε).exists
  exact absurd hn (not_lt.2 (hbig (φ n)))

theorem values_of_code (hK : IsClosed K) (hne : K.Nonempty) (hv : ContinuousOn v (points A))
    (hr : ∀ z ∈ points A, P1187.value g z = v z) (hc : Code U A K g e) {z : ℂ}
    (hz : z ∈ points U) (hzK : pt z ∈ K) : Tendsto v (𝓝[points A] z) (𝓝 e) := by
  obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.1 U.isOpen z hz
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < r / 2 by linarith)
  have hp : (0:ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  obtain ⟨i, hi⟩ := P202.denseRange_rationalPoint.exists_mem_open
    Metric.isOpen_ball ⟨z, Metric.mem_ball_self hp⟩
  have hzi : z ∈ ball (rationalPoint i) (1 / ((m : ℝ) + 1)) := mem_ball_comm.1 hi
  have hsub : closedBall (rationalPoint i) (1 / ((m : ℝ) + 1)) ⊆ points U := by
    intro y hy
    refine hball ?_
    have h1 := mem_closedBall.1 hy
    have h2 := mem_ball.1 hi
    exact mem_ball.2 ((dist_triangle _ _ _).trans_lt (by linarith))
  have h1 := (code_iff hv hr i m).1 (hc i m hsub)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := h1 ε hε
  have h2 := (continuous_boundaryDistance K).continuousAt (x := z)
  have h3 : ∀ᶠ y in 𝓝 z, boundaryDistance K y < δ :=
    h2.eventually_lt_const (by rw [(distance_zero hK hne z).2 hzK]; exact hδ)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h3,
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzi)] with y hyA hyd hyb
  rw [Real.dist_eq]
  exact hb y ⟨hyb, hyA⟩ hyd

end CriticalFK.P1252
