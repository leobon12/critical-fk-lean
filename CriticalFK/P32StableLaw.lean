import CriticalFK.P32Definitions
import MoT.Pf.S02_Lap
import MoT.Pf.S02_B3bL

/-! Uniqueness of stable-subordinator observations after normalizing speed. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P32.StableLaw

open MoT.Lev

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma nonneg {β c : ℝ} {X : ℝ≥0 → Ω → ℝ} (hX : IsStableSub β c X P) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω := by
  filter_upwards [hX.zero, hX.mono] with ω h0 hm t
  change X 0 ω = 0 at h0
  simpa only [path, h0] using hm (show (0 : ℝ≥0) ≤ t from zero_le)

lemma identDistrib_of_laplace {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y Q)
    (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) (hY0 : ∀ᵐ ω ∂Q, 0 ≤ Y ω)
    (hlap : ∀ s : ℝ, 0 < s →
      ∫ ω, Real.exp (-s * X ω) ∂P = ∫ ω, Real.exp (-s * Y ω) ∂Q) :
    IdentDistrib X Y P Q := by
  have mx := hX.real_toNNReal
  have my := hY.real_toNNReal
  have : IsProbabilityMeasure (P.map fun ω => (X ω).toNNReal) :=
    (Measure.isProbabilityMeasure_map_iff mx).2 inferInstance
  have : IsProbabilityMeasure (Q.map fun ω => (Y ω).toNNReal) :=
    (Measure.isProbabilityMeasure_map_iff my).2 inferInstance
  have heq : P.map (fun ω => (X ω).toNNReal) = Q.map (fun ω => (Y ω).toNNReal) := by
    apply MoT.Pf.S02_Lap.ext_of_laplace
    intro s hs
    have hm : Measurable (fun x : ℝ≥0 => Real.exp (-(s * x))) := by fun_prop
    rw [integral_map mx hm.aestronglyMeasurable, integral_map my hm.aestronglyMeasurable]
    calc
      _ = ∫ ω, Real.exp (-s * X ω) ∂P := integral_congr_ae
        (hX0.mono fun ω h => by rw [Real.coe_toNNReal _ h]; ring_nf)
      _ = ∫ ω, Real.exp (-s * Y ω) ∂Q := hlap s hs
      _ = _ := integral_congr_ae
        (hY0.mono fun ω h => by rw [Real.coe_toNNReal _ h]; ring_nf)
  have hi : IdentDistrib (fun ω => (X ω).toNNReal) (fun ω => (Y ω).toNNReal) P Q :=
    ⟨mx, my, heq⟩
  have h := hi.comp measurable_coe_nnreal_real
  exact (IdentDistrib.of_ae_eq h.aemeasurable_fst
    (hX0.mono fun ω h => Real.coe_toNNReal _ h)).symm.trans
    (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd
      (hY0.mono fun ω h => Real.coe_toNNReal _ h)))

lemma normalized_marginal {β c d : ℝ} {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hc : 0 < c) (hd : 0 < d) (hX : IsStableSub β c X P) (hY : IsStableSub β d Y Q)
    (a : ℝ≥0) : IdentDistrib (X (a / c.toNNReal)) (Y (a / d.toNNReal)) P Q := by
  apply identDistrib_of_laplace (hX.meas _) (hY.meas _)
    ((nonneg hX).mono fun _ h => h _) ((nonneg hY).mono fun _ h => h _)
  intro s hs
  rw [hX.laplace _ s hs.le, hY.laplace _ s hs.le,
    NNReal.coe_div, NNReal.coe_div, Real.coe_toNNReal _ hc.le, Real.coe_toNNReal _ hd.le]
  congr 2
  field_simp

def normalizedVersion {β c : ℝ} {X : ℝ≥0 → Ω → ℝ} (hX : IsStableSub β c X P)
    (a : ℝ≥0) : Ω → ℝ := (hX.meas (a / c.toNNReal)).mk _

lemma measurable_normalizedVersion {β c : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStableSub β c X P) (a : ℝ≥0) : Measurable (normalizedVersion hX a) :=
  (hX.meas _).measurable_mk

lemma normalizedVersion_ae {β c : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStableSub β c X P) (a : ℝ≥0) :
    X (a / c.toNNReal) =ᵐ[P] normalizedVersion hX a := (hX.meas _).ae_eq_mk

lemma normalizedVersion_law {β c d : ℝ} {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hc : 0 < c) (hd : 0 < d) (hX : IsStableSub β c X P) (hY : IsStableSub β d Y Q) :
    IdentDistrib (path (normalizedVersion hX)) (path (normalizedVersion hY)) P Q := by
  have eX := normalizedVersion_ae hX
  have eY := normalizedVersion_ae hY
  have eI : ∀ a b, (fun ω => X (b / c.toNNReal) ω - X (a / c.toNNReal) ω) =ᵐ[P]
      fun ω => normalizedVersion hX b ω - normalizedVersion hX a ω := by
    intro a b
    filter_upwards [eX a, eX b] with ω ha hb
    rw [ha, hb]
  have eJ : ∀ a b, (fun ω => Y (b / d.toNNReal) ω - Y (a / d.toNNReal) ω) =ᵐ[Q]
      fun ω => normalizedVersion hY b ω - normalizedVersion hY a ω := by
    intro a b
    filter_upwards [eY a, eY b] with ω ha hb
    rw [ha, hb]
  apply MoT.Pf.S02_B3bL.identDistrib_of_increments
    (measurable_normalizedVersion hX) (measurable_normalizedVersion hY)
  · intro n t ht
    exact (hX.indep n (fun i => t i / c.toNNReal)
      (fun i j hij => div_le_div_of_nonneg_right (ht hij) zero_le)).congr fun i => eI _ _
  · intro n t ht
    exact (hY.indep n (fun i => t i / d.toNNReal)
      (fun i j hij => div_le_div_of_nonneg_right (ht hij) zero_le)).congr fun i => eJ _ _
  · filter_upwards [hX.zero, eX 0] with ω h0 he
    simpa only [zero_div, h0] using he.symm
  · filter_upwards [hY.zero, eY 0] with ω h0 he
    simpa only [zero_div, h0] using he.symm
  · intro a b hab
    have hx := hX.stat (a / c.toNNReal) (b / c.toNNReal)
      (div_le_div_of_nonneg_right hab zero_le)
    have hy := hY.stat (a / d.toNNReal) (b / d.toNNReal)
      (div_le_div_of_nonneg_right hab zero_le)
    rw [← NNReal.sub_div] at hx hy
    exact (IdentDistrib.of_ae_eq hx.aemeasurable_fst (eI a b)).symm.trans
      (hx.trans ((normalized_marginal hc hd hX hY (b - a)).trans
        (hy.symm.trans (IdentDistrib.of_ae_eq hy.aemeasurable_fst (eJ a b)))))

lemma normalized_observations_law {ι : Type*} [Countable ι]
    {β c d : ℝ} {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hc : 0 < c) (hd : 0 < d) (hX : IsStableSub β c X P) (hY : IsStableSub β d Y Q)
    (u : ι → ℝ≥0) :
    IdentDistrib (fun ω i => X (u i / c.toNNReal) ω)
      (fun ω i => Y (u i / d.toNNReal) ω) P Q := by
  have h := (normalizedVersion_law hc hd hX hY).comp
    (show Measurable (fun x : ℝ≥0 → ℝ => fun i => x (u i)) from
      measurable_pi_iff.2 fun i => measurable_pi_apply _)
  have ex : (fun ω i => X (u i / c.toNNReal) ω) =ᵐ[P]
      fun ω i => normalizedVersion hX (u i) ω := by
    filter_upwards [ae_all_iff.2 fun i => normalizedVersion_ae hX (u i)] with ω hw
    exact funext hw
  have ey : (fun ω i => Y (u i / d.toNNReal) ω) =ᵐ[Q]
      fun ω i => normalizedVersion hY (u i) ω := by
    filter_upwards [ae_all_iff.2 fun i => normalizedVersion_ae hY (u i)] with ω hw
    exact funext hw
  exact (IdentDistrib.of_ae_eq h.aemeasurable_fst ex.symm).symm.trans
    (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd ey.symm))

#print axioms normalized_observations_law

end CriticalFK.P32.StableLaw
