import CriticalFK.P58Fubini
import CriticalFK.P58Diagonal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P58

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

def pairDiff (μ : Measure Ω) (A B : Ω → X → ℝ) (q : X × X) : ℝ :=
  ∫ h, (A h q.1 - B h q.1) * (A h q.2 - B h q.2) ∂μ

lemma pairDiff_expand {μ : Measure Ω} [IsFiniteMeasure μ] {A B : Ω → X → ℝ}
    (hA : BoundedKernel μ A) (hB : BoundedKernel μ B) (q : X × X) :
    pairDiff μ A B q = (∫ h, A h q.1 * A h q.2 ∂μ) -
      (∫ h, A h q.1 * B h q.2 ∂μ) - (∫ h, B h q.1 * A h q.2 ∂μ) +
      (∫ h, B h q.1 * B h q.2 ∂μ) := by
  unfold pairDiff
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub (f := fun h => A h q.1 * A h q.2 - A h q.1 * B h q.2)
    (g := fun h => B h q.1 * A h q.2 - B h q.1 * B h q.2) ((hA.pair_integrable hA q.1 q.2).sub (hA.pair_integrable hB q.1 q.2))
    ((hB.pair_integrable hA q.1 q.2).sub (hB.pair_integrable hB q.1 q.2)),
    integral_sub (hA.pair_integrable hA q.1 q.2) (hA.pair_integrable hB q.1 q.2),
    integral_sub (hB.pair_integrable hA q.1 q.2) (hB.pair_integrable hB q.1 q.2)]
  ring

lemma pairDiff_norm_bound {μ : Measure Ω} [IsFiniteMeasure μ] {A B : Ω → X → ℝ}
    (hA : BoundedKernel μ A) (hB : BoundedKernel μ B) (q : X × X) {D : ℝ}
    (haa : (∫ h, A h q.1 * A h q.2 ∂μ) ∈ Icc 0 D)
    (hab : (∫ h, A h q.1 * B h q.2 ∂μ) ∈ Icc 0 D)
    (hba : (∫ h, B h q.1 * A h q.2 ∂μ) ∈ Icc 0 D)
    (hbb : (∫ h, B h q.1 * B h q.2 ∂μ) ∈ Icc 0 D) :
    ‖pairDiff μ A B q‖ ≤ 4 * D := by
  rw [pairDiff_expand hA hB, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [haa.1, haa.2, hab.1, hab.2, hba.1, hba.2, hbb.1, hbb.2]

lemma eventual_square_bound {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure X} [IsFiniteMeasure ν]
    {A B : ι → Ω → X → ℝ} {S : Set (X × X)} (mS : MeasurableSet S)
    {D : X × X → ℝ} (iD : Integrable D (ν.prod ν)) {E : ℝ}
    (hE : (∫ q in S, D q ∂ν.prod ν) ≤ E)
    (hv : ∀ᶠ p in l, BoundedKernel μ (A p) ∧ BoundedKernel μ (B p))
    (hb : ∀ᶠ p in l, ∀ᵐ q ∂ν.prod ν, ‖pairDiff μ (A p) (B p) q‖ ≤ D q)
    (hl : ∀ᵐ q ∂ν.prod ν, q ∉ S → Tendsto (fun p => pairDiff μ (A p) (B p) q) l (𝓝 0))
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ p in l, (∫ h, ((∫ x, A p h x ∂ν) - (∫ x, B p h x ∂ν)) ^ 2 ∂μ) ≤ E + ζ := by
  have hi : ∀ᶠ p in l, Integrable (pairDiff μ (A p) (B p)) (ν.prod ν) := by
    filter_upwards [hv] with p hp
    exact ((hp.1.sub hp.2).pair_fubini (hp.1.sub hp.2)).1
  have hlim : Tendsto (fun p => ∫ q in Sᶜ, pairDiff μ (A p) (B p) q ∂ν.prod ν) l (𝓝 0) := by
    have hh := tendsto_integral_filter_of_dominated_convergence D
      (hi.mono fun p hp => hp.aestronglyMeasurable.restrict)
      (hb.mono fun p hp => ae_restrict_of_ae hp) iD.restrict
      (by
        filter_upwards [ae_restrict_of_ae hl, ae_restrict_mem mS.compl] with q hq hqS
        exact hq hqS)
    simpa only [integral_zero] using hh
  filter_upwards [hv, hi, hb, hlim.eventually (gt_mem_nhds hζ)] with p hp hip hbp hfp
  have hnear : (∫ q in S, pairDiff μ (A p) (B p) q ∂ν.prod ν) ≤ E := by
    apply le_trans _ hE
    apply integral_mono_ae hip.restrict iD.restrict
    exact (ae_restrict_of_ae hbp).mono fun q hq => (le_abs_self _).trans hq
  have he : (∫ h, ((∫ x, A p h x ∂ν) - (∫ x, B p h x ∂ν)) ^ 2 ∂μ) =
      ∫ q, pairDiff μ (A p) (B p) q ∂ν.prod ν := by
    have hf := ((hp.1.sub hp.2).pair_fubini (ν := ν) (hp.1.sub hp.2)).2
    simp only [pairDiff]
    rw [← hf]
    apply integral_congr_ae
    filter_upwards [hp.1.section_integrable (ν := ν), hp.2.section_integrable (ν := ν)] with h hA hB
    rw [integral_sub hA hB, pow_two]
  rw [he, ← integral_add_compl mS hip]
  linarith

open S31

lemma pairVolume_ae {K : Set ℂ} (hK : MeasurableSet K) :
    ∀ᵐ q ∂pairVolume K, q.1 ∈ K ∧ q.2 ∈ K ∧ q.1 ≠ q.2 := by
  have hd : ∀ᵐ q ∂pairVolume K, q.1 ≠ q.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    exact ae_of_all _ fun x => ((volume.restrict K).ae_ne x).mono fun y hy => Ne.symm hy
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hK),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hK), hd] with q hx hy hxy
  exact ⟨hx, hy, hxy⟩

end CriticalFK.P58
