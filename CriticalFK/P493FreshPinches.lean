import CriticalFK.P493RandomIndex
import CriticalFK.S09StatementsBoundary

/-! A fresh filling has vanishing relative pinch, also at a random perimeter. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48

def relativePinch (C : S08.Filling) : ℝ := (S09.maximalPinch C.2 : ℝ) / C.1

theorem relativePinch_nonneg (C : S08.Filling) : 0 ≤ relativePinch C := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem bareLaw_pinch_bound (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    bareLaw p {C | ε ≤ relativePinch C} ≤ S03.criticalDisk p (S09.pinchEvent p ε) := by
  have hB : MeasurableSet {C : S08.Filling | ε ≤ relativePinch C} :=
    measurableSet_le measurable_const (measurable_of_countable relativePinch)
  rw [bareLaw, Measure.map_apply (measurable_from_top (f := Sigma.mk p))
    hB]
  apply measure_mono
  intro D hD
  change ε * p ≤ (S09.maximalPinch D : ℝ)
  change ε ≤ (S09.maximalPinch D : ℝ) / p at hD
  by_cases hp : p = 0
  · subst p
    simp at hD
    exact (hε.not_ge hD).elim
  · exact (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hp)).1 hD

theorem filled_apply {O : Type} [MeasurableSpace O] (ρ : Measure O)
    {p : O → ℕ} (hp : Measurable p) {B : Set (O × S08.Filling)} (hB : MeasurableSet B) :
    filled ρ p B = ∫⁻ o, bareLaw (p o) {C | (o, C) ∈ B} ∂ρ := by
  have hκ : Measurable (fun o => (bareLaw (p o)).map (Prod.mk o)) :=
    measurable_countable_map bareLaw hp (f := fun z : O × S08.Filling => z) measurable_id
  rw [filled_eq_bind, Measure.bind_apply hB hκ.aemeasurable]
  exact lintegral_congr fun o => Measure.map_apply
    (measurable_const.prodMk measurable_id) hB

theorem filled_pinch_tendsto (hP : S09.L5_12_fresh)
    {O : Type} [MeasurableSpace O] (ρ : Measure O) [IsProbabilityMeasure ρ]
    (p : ℕ → O → ℕ) (hp : ∀ n, Measurable (p n))
    (htop : ∀ᵐ o ∂ρ, Tendsto (fun n => p n o) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => filled ρ (p n) {z | ε ≤ relativePinch z.2}) atTop (𝓝 0) := by
  haveI (j : ℕ) : IsProbabilityMeasure (S03.criticalDisk j) :=
    P308.criticalDisk_probability j
  have hB : MeasurableSet {z : O × S08.Filling | ε ≤ relativePinch z.2} :=
    measurableSet_le measurable_const ((measurable_of_countable relativePinch).comp measurable_snd)
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := ρ)
    (F := fun n o => S03.criticalDisk (p n o) (S09.pinchEvent (p n o) ε))
    (f := fun _ => 0) (fun _ => 1)
    (fun n => (measurable_of_countable
      (fun j => S03.criticalDisk j (S09.pinchEvent j ε))).comp (hp n))
    (fun _ => Eventually.of_forall fun _ => prob_le_one)
    (by simp [measure_ne_top]) (htop.mono fun o ho => (hP.1 ε hε).comp ho)
  simp only [lintegral_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) (fun n => ?_)
  rw [filled_apply ρ (hp n) hB]
  exact lintegral_mono fun o => bareLaw_pinch_bound (p n o) hε

theorem fresh_pinches_inMeasure (hP : S09.L5_12_fresh)
    {O Z : Type} [MeasurableSpace O] [MeasurableSpace Z]
    (ρ : Measure O) [IsProbabilityMeasure ρ] (ν : Measure Z)
    (p : ℕ → O → ℕ) (hp : ∀ n, Measurable (p n))
    (htop : ∀ᵐ o ∂ρ, Tendsto (fun n => p n o) atTop atTop)
    (o : Z → O) (C : ℕ → Z → S08.Filling) (ho : Measurable o)
    (hC : ∀ n, Measurable (C n))
    (hl : ∀ n, ν.map (fun z => (o z, C n z)) = filled ρ (p n)) :
    TendstoInMeasure ν (fun n z => relativePinch (C n z)) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hB : MeasurableSet {z : O × S08.Filling | ε ≤ relativePinch z.2} :=
    measurableSet_le measurable_const ((measurable_of_countable relativePinch).comp measurable_snd)
  have he (n : ℕ) : ν {z | ε ≤ dist (relativePinch (C n z)) 0} =
      filled ρ (p n) {z | ε ≤ relativePinch z.2} := by
    rw [← hl n, Measure.map_apply (ho.prodMk (hC n)) hB]
    congr 1
    ext z
    simp only [mem_setOf_eq, mem_preimage, Real.dist_eq, sub_zero,
      abs_of_nonneg (relativePinch_nonneg _)]
  simp_rw [he]
  exact filled_pinch_tendsto hP ρ p hp htop hε

theorem no_pinch_of_relativePinch {C : S08.Filling} (hp : 0 < C.1) {ε : ℝ}
    (h : relativePinch C < ε) : C.2 ∉ S09.pinchEvent C.1 ε := by
  change ¬ ε * C.1 ≤ (S09.maximalPinch C.2 : ℝ)
  exact not_le.mpr ((div_lt_iff₀ (by exact_mod_cast hp)).1 h)

#print axioms fresh_pinches_inMeasure
end CriticalFK.P493
