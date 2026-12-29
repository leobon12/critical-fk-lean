import CriticalFK.P131Typical
import CriticalFK.P231Inputs
import CriticalFK.P1860Law
import CriticalFK.P1853Rim
import CriticalFK.P468Circle
import CriticalFK.P1853Rim

/-! P1991: the part of the rim between the first two targets of a random disk (`turnOf`) has no atoms (`turn_null`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1991
open K13 S11
open S04 (lengthTurn boundaryCircle CircleLength)

/-- `S04.lengthTurn` as a function of one variable. -/
def len1 (q : (S04.DiskState × ℂ) × ℂ) : ℝ := lengthTurn (q.1.1.2.2 : Measure ℂ) q.1.2 q.2
theorem len1_meas : Measurable len1 := P131.measurable_lengthTurn

/-- Part of the rim from target 0 to target 1. -/
def turnOf (d : S04.DiskState) (e : CallerEndpoints) : ℝ := len1 ((d,e.2 0),e.2 1)

theorem turnOf_measurable : Measurable fun p : S04.DiskState × CallerEndpoints => turnOf p.1 p.2 := by
  have h0 : Measurable fun p : S04.DiskState × CallerEndpoints => p.2.2 0 := (measurable_pi_apply 0).comp measurable_snd.snd
  have h1 : Measurable fun p : S04.DiskState × CallerEndpoints => p.2.2 1 := (measurable_pi_apply 1).comp measurable_snd.snd
  have h2 : Measurable fun p : S04.DiskState × CallerEndpoints => (((p.1,p.2.2 0),p.2.2 1) : (S04.DiskState × ℂ) × ℂ) := (measurable_fst.prodMk h0).prodMk h1
  exact len1_meas.comp h2

theorem turnOf_left (d : S04.DiskState) : Measurable (turnOf d) := by
  have h : Measurable fun e : CallerEndpoints => (((d,e.2 0),e.2 1) : (S04.DiskState × ℂ) × ℂ) :=
    (measurable_const.prodMk ((measurable_pi_apply 0).comp measurable_snd)).prodMk ((measurable_pi_apply 1).comp measurable_snd)
  exact len1_meas.comp h

/-- Two coordinates of a sequence of independent points are independent. -/
theorem pair_map {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)] {i j : ℕ} (h : i ≠ j) :
    (Measure.infinitePi μ).map (fun e => (e i,e j)) = (μ i).prod (μ j) := by
  have ind := (iIndepFun_infinitePi (P := μ) (X := fun _ x => x) fun _ => measurable_id).indepFun h
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).1 ind
  rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] at h2
  exact h2

/-- One value of the turn has no mass. -/
theorem turn_null {d : S04.DiskState} (h : P1853.GoodRim (d.2.2 : Measure ℂ)) (c : ℝ) :
    ((seedLaw 0 (d.2.2 : Measure ℂ)).prod (densePoolLaw 0 (d.2.2 : Measure ℂ))) {e | turnOf d e = c} = 0 := by
  obtain ⟨s,hs,H⟩ := h
  set ν : Measure ℂ := (d.2.2 : Measure ℂ) with hν
  have hse : seedLaw 0 ν = (ν univ)⁻¹ • ν := by
    unfold seedLaw lengthSampling
    rw [ite_eq_left]
    rw [H.2.1]; exact ⟨ENNReal.ofReal_pos.2 hs,ENNReal.ofReal_lt_top⟩
  have hac : seedLaw 0 ν ≪ ν := by rw [hse]; exact Measure.smul_absolutelyContinuous
  have p1 : IsProbabilityMeasure (seedLaw 0 ν) := by
    rw [hse]; constructor
    rw [Measure.smul_apply, smul_eq_mul, H.2.1]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top
  have p2 : IsProbabilityMeasure (densePoolLaw 0 ν) := by unfold densePoolLaw; infer_instance
  have m3 : Measurable fun p : ℂ × ℂ => (((d,p.1),p.2) : (S04.DiskState × ℂ) × ℂ) := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have m4 : Measurable fun p : ℂ × ℂ => lengthTurn ν p.1 p.2 := len1_meas.comp m3
  have mA : MeasurableSet {p : ℂ × ℂ | lengthTurn ν p.1 p.2 = c} := measurableSet_eq_fun m4 measurable_const
  have h1 : ((seedLaw 0 ν).prod (seedLaw 0 ν)) {p : ℂ × ℂ | lengthTurn ν p.1 p.2 = c} = 0 := by
    rw [Measure.measure_prod_null mA]
    have hc : ∀ᵐ x ∂seedLaw 0 ν, x ∈ boundaryCircle := hac.ae_le (show ∀ᵐ x ∂ν, x ∈ boundaryCircle from ae_iff.2 H.1)
    filter_upwards [hc] with x hx
    refine hac (measure_mono_null (t := {S04.boundaryLabel ν x c} ∪ boundaryCircleᶜ) (fun y hy => ?_) (measure_union_null (H.2.2.1 _) H.1))
    by_cases hyc : y ∈ boundaryCircle
    · left
      have := P468.label_coord hs H (a := x) hx (x := y) hyc
      rw [mem_singleton_iff, ← this]
      exact congrArg _ (show lengthTurn ν x y = c from hy)
    · exact .inr hyc
  have h2 : (densePoolLaw 0 ν).map (fun f => (f 0,f 1)) = (seedLaw 0 ν).prod (seedLaw 0 ν) := pair_map (fun _ => seedLaw 0 ν) zero_ne_one
  have m2 : Measurable fun f : ℕ → ℂ => (f 0,f 1) := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  rw [← h2, Measure.map_apply m2 mA] at h1
  have h3 : ((seedLaw 0 ν).prod (densePoolLaw 0 ν)).map Prod.snd = densePoolLaw 0 ν := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  rw [← h3, Measure.map_apply measurable_snd (m2 mA)] at h1
  exact h1

attribute [irreducible] turnOf

end CriticalFK.P1991
