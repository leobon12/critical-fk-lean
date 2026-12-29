import CriticalFK.P45ProbMarkov

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P45
open S31

lemma good_zero_nonpos {a T R : ℝ} (ha : 0 < a) (hT : a ≤ T) (hR : R ≤ 0) :
    brownLaw (brownGood 0 a T R) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [MoT.S04L1.ae_wiener_zero] with w hw
  intro hg
  have hp := P41.good_subset_alive ha hg a ⟨le_rfl,hT⟩
  simp only [brownRho, sub_self, Real.toNNReal_zero, hw, zero_mul, add_zero, sub_zero] at hp
  exact (not_lt.mpr hR) hp

lemma prefix_survival_loss {a v T R : ℝ} (ha : 0 < a) (hav : a ≤ v) (hvT : v ≤ T) :
    |Real.sqrt T * (brownLaw (brownGood 0 a T R)).toReal -
      Real.sqrt T * (brownLaw (brownGood 0 a v R ∩ brownAlive 0 a T R)).toReal| ≤
      Real.sqrt T * (brownLaw (brownBad 0 a v T R)).toReal := by
  let A := brownGood 0 a v R ∩ brownAlive 0 a T R
  have hsub : brownGood 0 a T R ⊆ A :=
    fun w hw => ⟨P41.good_mono hvT hw,P41.good_subset_alive ha hw⟩
  have hsub' : A ⊆ brownGood 0 a T R ∪ brownBad 0 a v T R := by
    intro w hw
    by_cases hg : w ∈ brownGood 0 a T R
    · exact Or.inl hg
    · apply Or.inr
      refine ⟨hw.2, ?_⟩
      change ¬∀ s ∈ Icc a T, barrier s ≤ brownRho 0 a R w s at hg
      push_neg at hg
      obtain ⟨s,hs,hl⟩ := hg
      have hvs : v ≤ s := by
        by_contra hn
        exact (not_lt.mpr (hw.1 s ⟨hs.1,(lt_of_not_ge hn).le⟩)) hl
      exact ⟨s,⟨hvs,hs.2⟩,hl⟩
  have hle := prob_mono hsub
  have hle' := (prob_mono hsub').trans (measureReal_union_le _ _)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg T)))]
  have hh := mul_le_mul_of_nonneg_left hle' (Real.sqrt_nonneg T)
  dsimp only [Measure.real, A] at *
  nlinarith

end CriticalFK.P45
