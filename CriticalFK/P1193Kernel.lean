import CriticalFK.P564Topology
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Kernel.Defs

/-! P1193: a weakly continuous family of laws on a G-delta set extends to a kernel on the whole space which is weakly
continuous at every point of the set. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1193
open P564

/-- A family of laws is measurable if its averages of bounded continuous tests are. -/
theorem measurable_laws {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] (hY : Good Y)
    {K : X → Measure Y} (hp : ∀ x, IsProbabilityMeasure (K x))
    (h : ∀ g : Y →ᵇ ℝ, Measurable fun x => ∫ y, g y ∂K x) : Measurable K := by
  obtain ⟨_, _, _⟩ := hY
  let _ := pseudoMetrizableSpacePseudoMetric Y
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := {s | IsClosed s})
    (by rw [← borel_eq_generateFrom_isClosed]; exact BorelSpace.measurable_eq) isPiSystem_isClosed fun F hF => ?_
  have pos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine measurable_of_tendsto_metrizable (f := fun n x => ∫⁻ y, (thickenedIndicator (pos n) F y : ℝ≥0∞) ∂K x)
    (fun n => ?_) (tendsto_pi_nhds.2 fun x => tendsto_lintegral_thickenedIndicator_of_isClosed (K x) hF pos lim)
  let g : Y →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => ((thickenedIndicator (pos n) F y : NNReal) : ℝ))
    (NNReal.continuous_coe.comp (thickenedIndicator (pos n) F).continuous) 1 fun y => by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast thickenedIndicator_le_one (pos n) F y
  have e : ∀ x, ∫⁻ y, (thickenedIndicator (pos n) F y : ℝ≥0∞) ∂K x = ENNReal.ofReal (∫ y, g y ∂K x) := fun x => by
    rw [ofReal_integral_eq_lintegral_ofReal (g.integrable _) (.of_forall fun y => NNReal.coe_nonneg _)]
    exact lintegral_congr fun y => (ENNReal.ofReal_coe_nnreal).symm
  simp only [e]
  exact (h g).ennreal_ofReal

theorem extend_laws {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] (hX : Good X) [TopologicalSpace Y]
    [MeasurableSpace Y] (hY : Good Y) {R : Set X} (hR : IsGδ R) (hne : R.Nonempty) (κ : X → Measure Y)
    (hp : ∀ x ∈ R, IsProbabilityMeasure (κ x)) (hc : ∀ g : Y →ᵇ ℝ, ContinuousOn (fun x => ∫ y, g y ∂κ x) R) :
    ∃ K : Kernel X Y, IsMarkovKernel K ∧ (∀ x ∈ R, K x = κ x) ∧
      ∀ g : Y →ᵇ ℝ, ∀ x ∈ R, ContinuousAt (fun x => ∫ y, g y ∂K x) x := by
  obtain ⟨_, _, _⟩ := hX
  let _ := pseudoMetrizableSpacePseudoMetric X
  have : Nonempty R := hne.to_subtype
  have hRm : MeasurableSet R := hR.measurableSet
  obtain ⟨U, hUo, hU⟩ := hR.eq_iInter_nat
  let r : ℕ → R := denseSeq R
  have h1 : ∀ x, ∃ m, x ∉ U m ∨ x ∈ R := fun x => by
    by_cases hx : x ∈ R
    · exact ⟨0, .inr hx⟩
    · rw [hU, mem_iInter, not_forall] at hx
      exact hx.imp fun m hm => .inl hm
  let N : X → ℕ := fun x => Nat.find (h1 x)
  have hN : Measurable N := measurable_find h1 fun k => (hUo k).measurableSet.compl.union hRm
  let ρ : X → ℝ := fun x => Metric.infDist x R + 1 / ((N x : ℝ) + 1)
  have hρ : Measurable ρ := (Metric.continuous_infDist_pt R).measurable.add
    ((measurable_of_countable fun n : ℕ => 1 / ((n : ℝ) + 1)).comp hN)
  have h2 : ∀ x, ∃ n, dist x (r n : X) < ρ x := fun x => by
    have a1 : Metric.infDist x R < ρ x := lt_add_of_pos_right _ (by positivity)
    obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hne).1 a1
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.1 (denseRange_denseSeq R) ⟨y, hy⟩ (ρ x - dist x y) (sub_pos.2 hxy)
    refine ⟨n, ?_⟩
    have a2 : dist y (r n : X) < ρ x - dist x y := hn
    linarith [dist_triangle x y (r n : X)]
  let s : X → ℕ := fun x => Nat.find (h2 x)
  have hs : Measurable s := measurable_find h2 fun k => measurableSet_lt (measurable_id.dist measurable_const) hρ
  let K : X → Measure Y := fun x => if x ∈ R then κ x else κ (r (s x))
  have hK : ∀ x, IsProbabilityMeasure (K x) := fun x => by
    by_cases hx : x ∈ R
    · simpa only [K, hx, ite_true] using hp x hx
    · simpa only [K, hx, ite_false] using hp _ (r (s x)).2
  have hKm : Measurable K := by
    refine measurable_laws hY hK fun g => ?_
    refine measurable_of_restrict_of_restrict_compl hRm ?_ ?_
    · have e : R.domRestrict (fun x => ∫ y, g y ∂K x) = R.domRestrict fun x => ∫ y, g y ∂κ x := by
        funext x
        simp only [domRestrict_apply, K, x.2, ite_true]
      rw [e]
      exact (continuousOn_iff_continuous_domRestrict.1 (hc g)).measurable
    · have e : Rᶜ.domRestrict (fun x => ∫ y, g y ∂K x) = fun x : (Rᶜ : Set X) => ∫ y, g y ∂κ (r (s x)) := by
        funext x
        have hx : (x : X) ∉ R := x.2
        simp only [domRestrict_apply, K, hx, ite_false]
      rw [e]
      exact (measurable_of_countable fun n : ℕ => ∫ y, g y ∂κ (r n)).comp (hs.comp measurable_subtype_coe)
  refine ⟨⟨K, hKm⟩, ⟨hK⟩, fun x hx => ite_eq_left hx, fun g x hx => ?_⟩
  change ContinuousAt (fun x => ∫ y, g y ∂K x) x
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hxK : K x = κ x := ite_eq_left hx
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousOn_iff.1 (hc g) x hx ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / 4 by positivity)
  have hV : ∀ᶠ z in 𝓝 x, ∀ m ∈ Finset.range (M + 1), z ∈ U m := by
    rw [Filter.eventually_all_finset]
    exact fun m _ => (hUo m).mem_nhds (mem_iInter.1 (hU ▸ hx) m)
  filter_upwards [hV, Metric.ball_mem_nhds x (show (0 : ℝ) < δ / 4 by positivity)] with z hz hzx
  rw [hxK]
  rw [Metric.mem_ball] at hzx
  by_cases hzR : z ∈ R
  · have e : K z = κ z := ite_eq_left hzR
    rw [e]
    exact hδg z hzR (by linarith)
  · have e : K z = κ (r (s z)) := ite_eq_right hzR
    rw [e]
    refine hδg _ (r (s z)).2 ?_
    have b1 : dist z (r (s z) : X) < ρ z := Nat.find_spec (h2 z)
    have b2 : Metric.infDist z R ≤ dist z x := Metric.infDist_le_dist_of_mem hx
    have b3 : M < N z := by
      by_contra hle
      rcases Nat.find_spec (h1 z) with h | h
      · exact h (hz _ (Finset.mem_range.2 (by change N z < M + 1; omega)))
      · exact hzR h
    have b4 : 1 / ((N z : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
      have : (M : ℝ) ≤ N z := by exact_mod_cast b3.le
      gcongr
    have b5 := dist_triangle_left (r (s z) : X) x z
    simp only [ρ] at b1
    linarith

end CriticalFK.P1193
