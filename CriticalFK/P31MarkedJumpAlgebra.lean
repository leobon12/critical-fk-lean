import CriticalFK.P31JumpAlgebra
import CriticalFK.P31SignedMeasures
import MoT.S32L5M

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma jump_add {f g : ℝ≥0 → ℝ} (hf : IsCadlag f) (hg : IsCadlag g) (s : ℝ≥0) :
    MoT.Lev.jump (fun t => f t + g t) s = MoT.Lev.jump f s + MoT.Lev.jump g s := by
  rcases eq_or_ne (𝓝[<] s) ⊥ with hs | hs
  · simp [MoT.Lev.jump, leftLim_eq_of_eq_bot _ hs]
  · have : (𝓝[<] s).NeBot := ⟨hs⟩
    have he : Function.leftLim (fun t => f t + g t) s =
        Function.leftLim f s + Function.leftLim g s :=
      leftLim_eq_of_tendsto ((hf.tendsto_nhdsLT_leftLim s).add (hg.tendsto_nhdsLT_leftLim s))
    simp only [MoT.Lev.jump, he]
    ring

lemma atoms_split {ν : Measure JumpSpace} (hzero : ν (univ ×ˢ {0}) = 0) :
    ν = positiveAtoms ν + (negativeAtoms ν).map (fun z => (z.1, -z.2)) := by
  have hm : Measurable fun z : JumpSpace => (z.1, -z.2) := by fun_prop
  have he : (negativeAtoms ν).map (fun z => (z.1, -z.2)) = ν.restrict (univ ×ˢ Iio 0) := by
    rw [negativeAtoms, Measure.map_map hm hm]
    simp only [Function.comp_def, neg_neg, Prod.eta]
    exact Measure.map_id
  rw [he, positiveAtoms]
  have hs : (univ ×ˢ Iio (0 : ℝ) : Set JumpSpace) =ᵐ[ν] (univ ×ˢ Ioi 0)ᶜ := by
    have hn : ∀ᵐ z ∂ν, z.2 ≠ 0 := by
      have he : {z : JumpSpace | ¬z.2 ≠ 0} = univ ×ˢ {0} := by ext z; simp
      rw [ae_iff, he]
      exact hzero
    filter_upwards [hn] with z hz
    simp only [mem_prod, mem_univ, true_and, mem_Iio, mem_compl_iff, mem_Ioi, not_lt]
    exact propext (lt_iff_le_and_ne.trans (and_iff_left hz))
  rw [Measure.restrict_congr_set hs,
    Measure.restrict_add_restrict_compl (MeasurableSet.univ.prod measurableSet_Ioi)]

lemma markMeasure_apply_indicator (J : Set ℝ≥0) (m : ℝ≥0 → ℝ)
    {B : Set JumpSpace} (hB : MeasurableSet B) :
    MoT.Lev.markMeasure J m B = ∑' t, J.indicator (fun t => B.indicator 1 (t, m t)) t := by
  rw [MoT.Lev.markMeasure, Measure.sum_apply _ hB]
  simp_rw [Measure.dirac_apply' _ hB]
  exact tsum_subtype J (fun t : ℝ≥0 => B.indicator (1 : JumpSpace → ℝ≥0∞) (t, m t))

lemma markMeasure_signed {p q : ℝ≥0 → ℝ} (hp : ∀ t, 0 ≤ p t) (hq : ∀ t, 0 ≤ q t)
    (hd : Disjoint {t | 0 < p t} {t | 0 < q t}) :
    MoT.Lev.markMeasure {t | p t - q t ≠ 0} (fun t => p t - q t) =
      MoT.Lev.markMeasure {t | 0 < p t} p +
        MoT.Lev.markMeasure {t | 0 < q t} (fun t => -q t) := by
  classical
  apply Measure.ext
  intro B hB
  rw [Measure.add_apply, markMeasure_apply_indicator _ _ hB,
    markMeasure_apply_indicator _ _ hB, markMeasure_apply_indicator _ _ hB,
    ← ENNReal.tsum_add]
  apply tsum_congr
  intro t
  have he : p t = 0 ∨ q t = 0 := by
    by_cases hpt : 0 < p t
    · exact Or.inr (le_antisymm (not_lt.mp (fun hqt => disjoint_left.mp hd hpt hqt)) (hq t))
    · exact Or.inl (le_antisymm (not_lt.mp hpt) (hp t))
  rcases he with he | he
  · by_cases hqt : q t = 0
    · simp [Set.indicator, he, hqt]
    · have hqt' : 0 < q t := lt_of_le_of_ne (hq t) (Ne.symm hqt)
      simp [Set.indicator, he, hqt, hqt']
  · by_cases hpt : p t = 0
    · simp [Set.indicator, he, hpt]
    · have hpt' : 0 < p t := lt_of_le_of_ne (hp t) (Ne.symm hpt)
      simp [Set.indicator, he, hpt, hpt']

lemma atoms_of_separated_halves {ν : Measure JumpSpace} {f g : ℝ≥0 → ℝ}
    (hzero : ν (univ ×ˢ {0}) = 0)
    (hp : ∀ t, 0 ≤ MoT.Lev.jump f t) (hq : ∀ t, 0 ≤ MoT.Lev.jump g t)
    (hpm : positiveAtoms ν = MoT.Lev.markMeasure (MoT.Lev.jumps f) (MoT.Lev.jump f))
    (hqm : negativeAtoms ν = MoT.Lev.markMeasure (MoT.Lev.jumps g) (MoT.Lev.jump g))
    (hd : Disjoint (MoT.Lev.jumps f) (MoT.Lev.jumps g)) :
    ν = MoT.Lev.markMeasure {t | MoT.Lev.jump f t - MoT.Lev.jump g t ≠ 0}
      (fun t => MoT.Lev.jump f t - MoT.Lev.jump g t) := by
  rw [atoms_split hzero, hpm, hqm]
  have he := MoT.S32L5.map_markMeasure (MoT.Lev.jumps g) (MoT.Lev.jump g) measurable_neg
  change (MoT.Lev.markMeasure (MoT.Lev.jumps g) (MoT.Lev.jump g)).map
    (fun z => (z.1, -z.2)) = _ at he
  rw [he]
  exact (markMeasure_signed hp hq hd).symm

end CriticalFK.P31
