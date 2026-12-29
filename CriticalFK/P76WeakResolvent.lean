import CriticalFK.P76WeakCauchy
import CriticalFK.F03PVRegularization

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology BigOperators

namespace CriticalFK.P76

def splitResolvent (a b q : ℝ) (ρ : ℝ → ℝ) (y ε : ℝ) : ℝ :=
  (∫ w in a..y-ε, (1/(y-w)+1/(2*q-y-w))*ρ w) +
    ∫ w in y+ε..b, (1/(y-w)+1/(2*q-y-w))*ρ w

lemma reflected_intervalIntegrable {a b q y : ℝ} {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (hab : a ≤ b) (hbq : b < q) (hy : y ≤ b) :
    IntervalIntegrable (fun w => ρ w/(2*q-y-w)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hρ.continuousOn.div (by fun_prop)
    (fun w hw => ne_of_gt (by linarith [hw.2]))

theorem deletedCauchy_tendsto_of_resolvent {a b q y M L : ℝ} {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (hM : ∀ w, ‖ρ w‖ ≤ M) (hbq : b < q)
    (hy : y ∈ Ioo a b)
    (hPV : Tendsto (splitResolvent a b q ρ y) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (deletedCauchy (volume.restrict (Icc a b)) ρ y) (𝓝[>] 0)
      (𝓝 (L-∫ w in a..b, ρ w/(2*q-y-w))) := by
  have hab := hy.1.le.trans hy.2.le
  have hri := reflected_intervalIntegrable hρ hab hbq hy.2.le
  have he : (deletedCauchy (volume.restrict (Icc a b)) ρ y) =ᶠ[𝓝[>] 0]
      (fun ε => splitResolvent a b q ρ y ε -
        ((∫ w in a..y-ε, ρ w/(2*q-y-w)) + ∫ w in y+ε..b, ρ w/(2*q-y-w))) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (sub_pos.mpr hy.1)).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (sub_pos.mpr hy.2)).filter_mono nhdsWithin_le_nhds]
      with ε hε hεa hεb
    change 0 < ε at hε
    have hl : a ≤ y-ε := by linarith
    have hr : y+ε ≤ b := by linarith
    rw [deletedCauchy_split hρ.measurable hM hε hl hr]
    have hiL : IntervalIntegrable (fun w => ρ w/(y-w)) volume a (y-ε) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hl]
      exact hρ.continuousOn.div (by fun_prop) (fun w hw => ne_of_gt (by linarith [hw.2]))
    have hiR : IntervalIntegrable (fun w => ρ w/(y-w)) volume (y+ε) b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr]
      exact hρ.continuousOn.div (by fun_prop) (fun w hw => ne_of_lt (by linarith [hw.1]))
    have hrL := hri.mono_set' (show uIoc a (y-ε) ⊆ uIoc a b by
      rw [uIoc_of_le hl, uIoc_of_le hab]
      exact Ioc_subset_Ioc le_rfl (by linarith [hy.2]))
    have hrR := hri.mono_set' (show uIoc (y+ε) b ⊆ uIoc a b by
      rw [uIoc_of_le hr, uIoc_of_le hab]
      exact Ioc_subset_Ioc (by linarith [hy.1]) le_rfl)
    have hk : (fun w => (1/(y-w)+1/(2*q-y-w))*ρ w) =
        (fun w => ρ w/(y-w)+ρ w/(2*q-y-w)) := by funext w; ring
    rw [splitResolvent, hk, intervalIntegral.integral_add hiL hrL,
      intervalIntegral.integral_add hiR hrR]
    ring
  exact (hPV.sub ((F03.tendsto_split_integral hy hri).mono_left nhdsWithin_le_nhds)).congr' he.symm

lemma reflectedPair_integrable {a b q : ℝ} {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (hbq : b < q) (p : ℕ) :
    Integrable (fun z : ℝ × ℝ => z.1^p*ρ z.1*(ρ z.2/(2*q-z.1-z.2)))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
  rw [Measure.prod_restrict]
  apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  apply ContinuousOn.mul (by fun_prop)
  exact (hρ.comp continuous_snd).continuousOn.div (by fun_prop)
    (fun z hz => ne_of_gt (by linarith [hz.1.2, hz.2.2]))

/-- The resolvent equation implies the moment recursion in integral form. -/
theorem resolvent_moment_integral {a b q C M : ℝ} {ρ : ℝ → ℝ}
    (hab : a < b) (hbq : b < q) (hρ : Continuous ρ)
    (hs : Function.support ρ ⊆ Ioo a b) (hM : ∀ w, ‖ρ w‖ ≤ M) (hC : 0 ≤ C)
    (hh : ∀ v w, |ρ v-ρ w| ≤ C*sqrt |v-w|)
    (hPV : ∀ y ∈ Ioo a b, Tendsto (splitResolvent a b q ρ y) (𝓝[>] 0) (𝓝 (y/2)))
    (p : ℕ) :
    (∫ y in Icc a b, y^(p+1)*ρ y) =
      (∑ i ∈ Finset.range p, (∫ y in Icc a b, y^i*ρ y)*
        (∫ y in Icc a b, y^(p-1-i)*ρ y)) +
      2*(∫ y in Icc a b, ∫ w in Icc a b, y^p*ρ y*(ρ w/(2*q-y-w))) := by
  let μ := volume.restrict (Icc a b)
  have hpv := weakCauchy_polynomial hab hρ hs hM hC hh
    (fun y hy => deletedCauchy_tendsto_of_resolvent hρ hM hbq hy (hPV y hy)) p
  have hr : Integrable (fun y => y^p*ρ y*(∫ w in a..b, ρ w/(2*q-y-w))) μ := by
    have h := (reflectedPair_integrable (a := a) hρ hbq p).integral_prod_left
    simpa only [← integral_const_mul, intervalIntegral.integral_of_le hab.le,
      integral_Icc_eq_integral_Ioc] using h
  have hm : Integrable (fun y => y^(p+1)*ρ y) μ :=
    ((continuous_id.pow (p+1)).mul hρ).integrableOn_Icc
  have he : (fun y => y^p*ρ y*(y/2-∫ w in a..b, ρ w/(2*q-y-w))) =
      (fun y => y^(p+1)*ρ y/2-y^p*ρ y*(∫ w in a..b, ρ w/(2*q-y-w))) := by
    funext y
    rw [pow_succ]
    ring
  rw [he, integral_sub (hm.div_const 2) hr, integral_div] at hpv
  have hd : (∫ y, y^p*ρ y*(∫ w in a..b, ρ w/(2*q-y-w)) ∂μ) =
      ∫ y in Icc a b, ∫ w in Icc a b, y^p*ρ y*(ρ w/(2*q-y-w)) := by
    simp only [integral_const_mul, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hab.le, μ]
  change (∫ y, y^(p+1)*ρ y ∂μ) = _
  rw [hd] at hpv
  linarith

end CriticalFK.P76
