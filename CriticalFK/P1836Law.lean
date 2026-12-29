import CriticalFK.P1830Links
import CriticalFK.P659ReadCode
import CriticalFK.P1829Seeds

/-! P1836: at every stage, given the bare map the central flag is drawn with the weights `weightAt`: the mean of a function of bare map and
central flag is the mean of its weighted average over the flags (`stage_mean`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1836
open I01 P704 P1830

/-- A function of bare map and flag is Borel, if it is for every map and flag as a function of the marks. -/
abbrev FlagFun := (b : Bare) → ST1.Flag (ST4.size b.1) → ℝ≥0∞

def Borel (H : FlagFun) : Prop :=
  ∀ (k : ℕ) (t : ST1.Flag (ST4.size k)), Measurable fun s : ST1.Sample (ST4.size k) => H ⟨k,s⟩ t

/-- The weighted average over the flags. -/
def average (P : ℝ) (H : FlagFun) (b : Bare) : ℝ≥0∞ := (massAt P b)⁻¹ * ∑ t, weightAt P b t * H b t

/-- The function on the finite samples. -/
def onSample (H : FlagFun) (z : PalmSample) : ℝ≥0∞ := H (bareOf z) z.2.2

theorem weight_borel (P : ℝ) : Borel (weightAt P) := fun k t => by
  have h : Measurable fun s : ST1.Sample (ST4.size k) => (((s,fun _ => 0),t) : FiniteSample k × ST1.Flag (ST4.size k)) :=
    (measurable_id.prodMk measurable_const).prodMk measurable_const
  exact (P659.palmWeight_measurable P).comp ((P191.measurable_sigma_in k).comp h)

theorem mass_measurable (P : ℝ) (k : ℕ) : Measurable fun s : ST1.Sample (ST4.size k) => massAt P ⟨k,s⟩ := by
  change Measurable fun s : ST1.Sample (ST4.size k) => ∑ t : ST1.Flag (ST4.size k), weightAt P ⟨k,s⟩ t
  exact Finset.measurable_sum _ fun t _ => weight_borel P k t

variable {H : FlagFun} (hH : Borel H) (P : ℝ)
include hH

theorem average_measurable : Measurable (average P H) := by
  refine P191.measurable_sigma_out _ fun k => ?_
  have h3 : Measurable fun s : ST1.Sample (ST4.size k) => ∑ t : ST1.Flag (ST4.size k), weightAt P ⟨k,s⟩ t * H ⟨k,s⟩ t :=
    Finset.measurable_sum _ fun t _ => (weight_borel P k t).mul (hH k t)
  exact (mass_measurable P k).inv.mul h3

theorem onSample_measurable : Measurable (onSample H) := by
  refine P191.measurable_sigma_out _ fun k => measurable_from_prod_countable_left fun t => ?_
  exact (hH k t).comp measurable_fst

/-- One size. -/
theorem size_mean (k : ℕ) : ∫⁻ z, palmWeight P z * onSample H z ∂((finiteLaw k).prod Measure.count).map (Sigma.mk k) =
    ∫⁻ z, palmWeight P z * average P H (bareOf z) ∂((finiteLaw k).prod Measure.count).map (Sigma.mk k) := by
  have hk : Measurable fun z : FiniteSample k × ST1.Flag (ST4.size k) => (⟨k,z⟩ : PalmSample) := P191.measurable_sigma_in k
  have : SFinite (finiteLaw k) := by unfold finiteLaw; infer_instance
  have hw := P659.palmWeight_measurable P
  have key (F : PalmSample → ℝ≥0∞) (hF : Measurable F) : ∫⁻ z, F z ∂((finiteLaw k).prod Measure.count).map (Sigma.mk k) =
      ∫⁻ y, ∑ t, F ⟨k,(y,t)⟩ ∂finiteLaw k := by
    rw [lintegral_map hF hk]
    refine (lintegral_prod _ (hF.comp hk).aemeasurable).trans (lintegral_congr fun y => ?_)
    rw [lintegral_count, tsum_fintype]
    rfl
  rw [key _ (hw.fun_mul (onSample_measurable hH)), key _ (hw.fun_mul (show Measurable fun z => average P H (bareOf z) from
    (average_measurable hH P).comp bareOf_measurable))]
  refine lintegral_congr fun y => ?_
  have e1 (t : ST1.Flag (ST4.size k)) : palmWeight P ⟨k,(y,t)⟩ = weightAt P ⟨k,y.1⟩ t := rfl
  change ∑ t, weightAt P ⟨k,y.1⟩ t * H ⟨k,y.1⟩ t = ∑ t, weightAt P ⟨k,y.1⟩ t * average P H ⟨k,y.1⟩
  rw [← Finset.sum_mul]
  change _ = massAt P ⟨k,y.1⟩ * average P H ⟨k,y.1⟩
  rcases eq_or_ne (massAt P ⟨k,y.1⟩) 0 with h0 | h0
  · rw [h0, zero_mul]
    exact Finset.sum_eq_zero fun t ht => by rw [Finset.sum_eq_zero_iff.1 h0 t ht, zero_mul]
  · have hm : massAt P ⟨k,y.1⟩ ≠ ⊤ := ENNReal.sum_ne_top.2 fun t _ => weight_top P _ t
    rw [average, ← mul_assoc, ENNReal.mul_inv_cancel h0 hm, one_mul]

theorem weighted_mean {S : Measure PalmSample} (h : ∫⁻ z, palmWeight P z * onSample H z ∂S = ∫⁻ z, palmWeight P z * average P H (bareOf z) ∂S) :
    ∫⁻ z, onSample H z ∂S15.weightedPrototype S (palmWeight P) =
      ∫⁻ z, average P H (bareOf z) ∂S15.weightedPrototype S (palmWeight P) := by
  have hw := P659.palmWeight_measurable P
  unfold S15.weightedPrototype
  rw [lintegral_smul_measure, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hw (onSample_measurable hH),
    lintegral_withDensity_eq_lintegral_mul _ hw (show Measurable fun z => average P H (bareOf z) from
      (average_measurable hH P).comp bareOf_measurable)]
  exact congrArg _ h

omit hH in
/-- **Given the bare map the central flag has the chances of its weights.** -/
theorem stage_mean (hH : Borel H) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) (j : ℕ) :
    ∫⁻ ω, onSample H (x.primary.finite j ω) ∂x.primary.law =
      ∫⁻ ω, average (x.primary.scale j) H (bare x j ω) ∂x.primary.law := by
  have hm := finite_measurable hx j
  have m1 := onSample_measurable hH
  have m2 := (average_measurable hH (x.primary.scale j)).comp bareOf_measurable
  change _ = ∫⁻ ω, (average (x.primary.scale j) H ∘ bareOf) (x.primary.finite j ω) ∂x.primary.law
  rw [← lintegral_map m1 hm, ← lintegral_map m2 hm]
  cases κ with
  | free =>
    rw [(hx.1.1.1.2.1 j).2.2]
    refine weighted_mean hH _ ?_
    rw [palmSource, lintegral_sum_measure, lintegral_sum_measure]
    exact tsum_congr fun k => size_mean hH _ k
  | unit n =>
    rw [(hx.1.2.2.1 j).2]
    exact weighted_mean hH _ (size_mean hH _ (n j))

end CriticalFK.P1836
