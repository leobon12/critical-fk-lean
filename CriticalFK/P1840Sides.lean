import CriticalFK.P1830Plan
import CriticalFK.P191Comparison

/-! P1840. The area restricted to a side of a loop depends continuously on area and loop, if the limit loop has no area. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace CriticalFK.P1840

theorem weakly_of {μ : ℕ → ST1.AreaMeasure} {ν : ST1.AreaMeasure} (h : Tendsto μ atTop (𝓝 ν)) :
    S09.FiniteWeakly (fun j => (μ j : Measure ST3.Sphere)) (ν : Measure ST3.Sphere) := by
  refine ⟨fun n => inferInstance, inferInstance, fun f hf _ => ?_⟩
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h (BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩)

/-- Two sums: lower bounds on both parts and an upper bound on the sum give convergence of one part. -/
theorem part_tendsto {a b t : ℕ → ℝ≥0∞} {a₀ b₀ : ℝ≥0∞} (ha : a₀ ≤ liminf a atTop) (hb : b₀ ≤ liminf b atTop)
    (hab : ∀ᶠ j in atTop, a j + b j ≤ t j) (ht : Tendsto t atTop (𝓝 (a₀ + b₀))) (h0 : a₀ + b₀ ≠ ⊤) : Tendsto a atTop (𝓝 a₀) := by
  have hbt : b₀ ≠ ⊤ := fun h => h0 (by simp [h])
  refine tendsto_order.2 ⟨fun d hd => eventually_lt_of_lt_liminf (hd.trans_le ha), fun u hu => ?_⟩
  obtain ⟨ε, hε, hεu⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hu
  have hε2 : ((ε / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simpa using hε.ne'
  have h1 : ∀ᶠ j in atTop, b₀ ≤ b j + (ε / 2 : ℝ≥0) := by
    rcases le_or_gt b₀ ((ε / 2 : ℝ≥0) : ℝ≥0∞) with h | h
    · exact .of_forall fun j => h.trans le_add_self
    · have : b₀ - (ε / 2 : ℝ≥0) < b₀ := ENNReal.sub_lt_self hbt (h.ne_bot) hε2
      exact (eventually_lt_of_lt_liminf (this.trans_le hb)).mono fun j hj => tsub_le_iff_right.1 hj.le
  filter_upwards [h1, hab, ht.eventually (gt_mem_nhds (ENNReal.lt_add_right h0 hε2))] with j e1 e2 e3
  have hbj : b j ≠ ⊤ := ne_top_of_le_ne_top (ne_top_of_lt e3) (le_add_self.trans e2)
  refine lt_trans ?_ hεu
  have e4 : a j + b j < (a₀ + ε) + b j := by
    refine (e2.trans_lt e3).trans_le ((add_le_add_left (add_le_add_right e1 a₀) _).trans_eq ?_)
    have : (ε : ℝ≥0∞) = (ε / 2 : ℝ≥0) + (ε / 2 : ℝ≥0) := by rw [← ENNReal.coe_add, add_halves]
    rw [this]; ring
  exact (ENNReal.add_lt_add_iff_right hbj).1 e4

theorem side_restrict {μ : ℕ → ST1.AreaMeasure} {ν : ST1.AreaMeasure} (h : Tendsto μ atTop (𝓝 ν)) {ζ : ℕ → ST3.Loop} {η : ST3.Loop}
    (hζ : ∀ n, (ζ n).IsSimple) (hη : η.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ η.trace)
    (h0 : (ν : Measure ST3.Sphere) η.trace = 0) (hl : Tendsto ζ atTop (𝓝 η)) (s : Bool) :
    Tendsto (fun n => (μ n).toFiniteMeasure.restrict (S08.sideDomain (ζ n) s)) atTop
      (𝓝 (ν.toFiniteMeasure.restrict (S08.sideDomain η s))) := by
  have hw := weakly_of h
  have hop (θ : P192.JordanLoop) (t : Bool) : IsOpen (S08.sideDomain θ.val t) :=
    (P192.isOpen_jordan_side t).preimage (continuous_const.prodMk continuous_id)
  have hinf : ∀ᶠ n in atTop, (OnePoint.infty : ST3.Sphere) ∉ (ζ n).trace :=
    hl.eventually (P191.trace_open_plane.mem_nhds hi)
  have low (t : Bool) (U : Set ST3.Sphere) (hU : IsOpen U) : (ν : Measure ST3.Sphere).restrict (S08.sideDomain η t) U ≤
      liminf (fun n => (μ n : Measure ST3.Sphere).restrict (S08.sideDomain (ζ n) t) U) atTop := by
    refine le_of_forall_lt fun d hd => ?_
    obtain ⟨d', hd1, hd2⟩ := exists_between hd
    refine hd1.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
    rw [Measure.restrict_apply hU.measurableSet] at hd2
    obtain ⟨ε, hε, he⟩ := P192.open_mass_lower hw (fun θ : P192.JordanLoop => U ∩ S08.sideDomain θ.val t)
      ((hU.preimage continuous_snd).inter (P192.isOpen_jordan_side t)) ⟨η,hη,hi⟩ hd2
    filter_upwards [he, hinf, hl.eventually (Metric.ball_mem_nhds η hε)] with n h1 h2 h3
    rw [Measure.restrict_apply hU.measurableSet]
    exact (h1 ⟨ζ n,hζ n,h2⟩ h3).le
  rw [FiniteMeasure.tendsto_iff_forall_lintegral_tendsto]
  intro f
  have lint (t : Bool) := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (f := fun x => (f x : ℝ)) (by fun_prop) (fun x => (f x).2) (low t)
  simp only [ENNReal.ofReal_coe_nnreal] at lint
  have htot : Tendsto (fun n => ∫⁻ x, f x ∂(μ n : Measure ST3.Sphere)) atTop (𝓝 (∫⁻ x, f x ∂(ν : Measure ST3.Sphere))) :=
    ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 h f
  have hsum : ∫⁻ x, f x ∂(ν : Measure ST3.Sphere) = ∫⁻ x in S08.sideDomain η s, f x ∂(ν : Measure ST3.Sphere) +
      ∫⁻ x in S08.sideDomain η (!s), f x ∂(ν : Measure ST3.Sphere) := by
    rw [← lintegral_union (hop ⟨η,hη,hi⟩ (!s)).measurableSet (P192.sides_disjoint η s)]
    have hU : S08.sideDomain η s ∪ S08.sideDomain η (!s) =ᵐ[(ν : Measure ST3.Sphere)] univ :=
      ae_eq_univ.2 (measure_mono_null (P192.sides_cover η s) h0)
    rw [setLIntegral_congr hU, setLIntegral_univ]
  rw [hsum] at htot
  refine part_tendsto (lint s) (lint (!s)) ?_ htot ?_
  · change ∀ᶠ n in atTop, ∫⁻ x in S08.sideDomain (ζ n) s, f x ∂(μ n : Measure ST3.Sphere) +
      ∫⁻ x in S08.sideDomain (ζ n) (!s), f x ∂(μ n : Measure ST3.Sphere) ≤ _
    filter_upwards [hinf] with n hn
    rw [← lintegral_union (hop ⟨ζ n,hζ n,hn⟩ (!s)).measurableSet (P192.sides_disjoint (ζ n) s)]
    exact setLIntegral_le_lintegral _ _
  · refine hsum.symm.trans_ne ?_
    exact (f.lintegral_lt_top_of_nnreal _).ne

end CriticalFK.P1840
