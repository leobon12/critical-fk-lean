import CriticalFK.P659Law
import CriticalFK.P659Coordinates

/-! Seed-independent biasing and measurable changes of the seed coordinates. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P659
open I01 ST1

def SeedConstant (H : PalmSample → ℝ≥0∞) : Prop :=
  ∀ k (y : Sample (ST4.size k)) t u,
    H ⟨k,(y,u),t⟩ = H ⟨k,(y,fun _ => 0),t⟩

theorem finite_factor (H G : PalmSample → ℝ≥0∞) (hH : Measurable H)
    (hG : Measurable G) (hc : SeedConstant H) (C : ℝ≥0∞)
    (hC : ∀ k (y : Sample (ST4.size k)) t,
      (∫⁻ u, G ⟨k,(y,u),t⟩ ∂seedsLaw) = C) (k : ℕ) :
    (∫⁻ z : FiniteSample k × Flag (ST4.size k), G ⟨k,z⟩ * H ⟨k,z⟩
      ∂(finiteLaw k).prod Measure.count) =
        C * ∫⁻ z : FiniteSample k × Flag (ST4.size k), H ⟨k,z⟩
          ∂(finiteLaw k).prod Measure.count := by
  have : IsProbabilityMeasure seedsLaw := seeds_probability
  have : IsProbabilityMeasure (finiteLaw k) := by unfold finiteLaw; infer_instance
  have hm : Measurable (fun z : FiniteSample k × Flag (ST4.size k) =>
      G ⟨k,z⟩ * H ⟨k,z⟩) := (hG.mul hH).comp (P191.measurable_sigma_in k)
  have hh : Measurable (fun z : FiniteSample k × Flag (ST4.size k) => H ⟨k,z⟩) :=
    hH.comp (P191.measurable_sigma_in k)
  rw [lintegral_prod_symm _ hm.aemeasurable,lintegral_prod_symm _ hh.aemeasurable,
    ← lintegral_const_mul C (measurable_of_countable
      (fun t : Flag (ST4.size k) => ∫⁻ y : FiniteSample k, H ⟨k,y,t⟩ ∂finiteLaw k))]
  apply lintegral_congr
  intro t
  have ht : Measurable (fun y : FiniteSample k => H ⟨k,y,t⟩) :=
    hH.comp ((P191.measurable_sigma_in k).comp (measurable_id.prodMk measurable_const))
  have hg : Measurable (fun y : FiniteSample k => G ⟨k,y,t⟩) :=
    hG.comp ((P191.measurable_sigma_in k).comp (measurable_id.prodMk measurable_const))
  have hmul : Measurable (fun y : FiniteSample k => G ⟨k,y,t⟩ * H ⟨k,y,t⟩) := hg.mul ht
  rw [finiteLaw,lintegral_prod _ hmul.aemeasurable,lintegral_prod _ ht.aemeasurable,
    ← lintegral_const_mul C (Measurable.lintegral_prod_right' ht)]
  apply lintegral_congr
  intro y
  simp_rw [hc k y t]
  have hu : Measurable (fun u : Seeds => G ⟨k,(y,u),t⟩) :=
    hg.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_mul_const _ hu,hC,lintegral_const,measure_univ,mul_one]

theorem palm_factor (H G : PalmSample → ℝ≥0∞) (hH : Measurable H)
    (hG : Measurable G) (hc : SeedConstant H) (C : ℝ≥0∞)
    (hC : ∀ k (y : Sample (ST4.size k)) t,
      (∫⁻ u, G ⟨k,(y,u),t⟩ ∂seedsLaw) = C) :
    (∫⁻ x, G x * H x ∂palmSource) = C * ∫⁻ x, H x ∂palmSource := by
  rw [palmSource,lintegral_sum_measure,lintegral_sum_measure,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  have hmul : Measurable (fun x => G x * H x) := hG.mul hH
  rw [lintegral_map hmul (P191.measurable_sigma_in k),
    lintegral_map hH (P191.measurable_sigma_in k)]
  exact finite_factor H G hH hG hc C hC k

theorem weighted_map_set {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (w : A → ℝ≥0∞) (g : A → B) (hg : Measurable g)
    {s : Set B} (hs : MeasurableSet s) :
    ((μ.withDensity w).map g) s =
      ∫⁻ x, w x * s.indicator (fun _ => 1) (g x) ∂μ := by
  rw [Measure.map_apply hg hs,withDensity_apply _ (hg hs),
    ← lintegral_indicator (hg hs)]
  apply lintegral_congr
  intro x
  by_cases hx : g x ∈ s <;> simp [hx]

/-- A seed readout with the same law at every fixed map stays independent of the cut. -/
theorem pairLaw_independent {B : Type*} [MeasurableSpace B]
    (hr : S03.U3_ring) {P : ℝ} (hP : 0 < P) (g : PalmSample → B)
    (hg : Measurable g) (ρ : Measure B) [IsProbabilityMeasure ρ]
    (hlaw : ∀ k (y : Sample (ST4.size k)) t,
      seedsLaw.map (fun u => g ⟨k,(y,u),t⟩) = ρ) :
    (pairLaw P).map (fun x => (readCode x,g x)) = (S48.mixedCode P).prod ρ := by
  have : IsProbabilityMeasure (pairLaw P) := pairLaw_probability hr hP
  have : IsProbabilityMeasure (S48.mixedCode P) := mixedCode_probability hr hP
  apply Measure.ext_prod
  intro A B hA hB
  let H : PalmSample → ℝ≥0∞ := fun x => palmWeight P x * A.indicator (fun _ => 1) (readCode x)
  let G : PalmSample → ℝ≥0∞ := fun x => B.indicator (fun _ => 1) (g x)
  have hH : Measurable H := (palmWeight_measurable P).mul
    ((measurable_const.indicator hA).comp readCode_measurable)
  have hG : Measurable G := (measurable_const.indicator hB).comp hg
  have hc : SeedConstant H := by intro k y t u; rfl
  have hC : ∀ k (y : Sample (ST4.size k)) t,
      (∫⁻ u, G ⟨k,(y,u),t⟩ ∂seedsLaw) = ρ B := by
    intro k y t
    have hm : Measurable (fun u : Seeds => g ⟨k,(y,u),t⟩) :=
      hg.comp ((P191.measurable_sigma_in k).comp
        ((measurable_const.prodMk measurable_id).prodMk measurable_const))
    have hi := lintegral_map (μ := seedsLaw)
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hB) hm
    rw [hlaw] at hi
    exact hi.symm.trans (by rw [lintegral_indicator hB,lintegral_const,
      Measure.restrict_apply_univ,one_mul])
  rw [Measure.prod_prod,← pairLaw_readCode hr P]
  unfold pairLaw S15.weightedPrototype
  rw [Measure.map_smul _ (readCode_measurable.prodMk hg).aemeasurable,
    Measure.map_smul _ readCode_measurable.aemeasurable,
    Measure.smul_apply,Measure.smul_apply,
    weighted_map_set _ _ _ (readCode_measurable.prodMk hg) (hA.prod hB),
    weighted_map_set _ _ _ readCode_measurable hA]
  have hi : (fun x : PalmSample => palmWeight P x *
      (A ×ˢ B).indicator (fun _ => 1) (readCode x,g x)) = fun x => G x * H x := by
    funext x
    by_cases ha : readCode x ∈ A <;> by_cases hb : g x ∈ B <;> simp [G,H,ha,hb]
  rw [hi,palm_factor H G hH hG hc (ρ B) hC]
  simp only [smul_eq_mul]
  ac_rfl

end CriticalFK.P659

#print axioms CriticalFK.P659.pairLaw_independent
