import CriticalFK.P32BrownianOffset
import CriticalFK.P32PassagePair

/-! Translations and reflections of Brownian passage ranges. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P32

namespace Affine

def map (a : ℝ) (reverse : Bool) (x : ℝ) : ℝ := a + if reverse then -x else x

lemma measurable_map (a : ℝ) (e : Bool) : Measurable (map a e) := by
  cases e
  · exact measurable_const.add measurable_id
  · exact measurable_const.add measurable_id.neg

lemma closure_image (a : ℝ) (e : Bool) (s : Set ℝ) :
    closure (map a e '' s) = map a e '' closure s := by
  cases e
  · exact ((Homeomorph.addLeft a).image_closure s).symm
  · exact (((Homeomorph.neg ℝ).trans (Homeomorph.addLeft a)).image_closure s).symm

end Affine

namespace BrownianRecords

open MoT.Pf.S01_E5

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B₁ B₂ : ℝ≥0 → Ω → ℝ}

lemma ae_difference_records (h : BMPair B₁ B₂ P) (d : ℝ) :
    ∀ᵐ ω ∂P, ∀ t ∈ recordTimes (B₁ · ω), ∀ u ∈ recordTimes (B₂ · ω),
      (t : ℝ) - u = d → t = 0 ∧ u = 0 := by
  rcases le_total 0 d with hd | hd
  · filter_upwards [ae_offset_records h d.toNNReal] with ω hω t ht u hu he
    apply hω t ht u hu
    apply NNReal.coe_injective
    rw [NNReal.coe_add, Real.coe_toNNReal _ hd]
    linarith
  · filter_upwards [ae_offset_records h.symm (-d).toNNReal] with ω hω t ht u hu he
    have hh := hω u hu t ht (by
      apply NNReal.coe_injective
      rw [NNReal.coe_add, Real.coe_toNNReal _ (neg_nonneg.2 hd)]
      linarith)
    exact hh.symm

lemma ae_sum_records (h : BMPair B₁ B₂ P) (d : ℝ) :
    ∀ᵐ ω ∂P, ∀ t ∈ recordTimes (B₁ · ω), ∀ u ∈ recordTimes (B₂ · ω),
      (t : ℝ) + u = d → t = 0 ∧ u = 0 := by
  by_cases hd : 0 ≤ d
  · filter_upwards [ae_opposite_records h d.toNNReal] with ω hω t ht u hu he
    apply hω t ht u hu
    apply NNReal.coe_injective
    rw [NNReal.coe_add, Real.coe_toNNReal _ hd]
    exact he
  · exact ae_of_all _ fun _ t _ u _ he => False.elim
      (hd (he ▸ add_nonneg t.coe_nonneg u.coe_nonneg))

lemma ae_affine_records (h : BMPair B₁ B₂ P) (a b : ℝ) (e₁ e₂ : Bool) :
    ∀ᵐ ω ∂P, ∀ t ∈ recordTimes (B₁ · ω), ∀ u ∈ recordTimes (B₂ · ω),
      Affine.map a e₁ t = Affine.map b e₂ u → t = 0 ∧ u = 0 := by
  cases e₁ <;> cases e₂
  · filter_upwards [ae_difference_records h (b - a)] with ω hω t ht u hu he
    exact hω t ht u hu (by simp only [Affine.map, Bool.false_eq_true, ↓reduceIte] at he; linarith)
  · filter_upwards [ae_sum_records h (b - a)] with ω hω t ht u hu he
    exact hω t ht u hu (by simp only [Affine.map, Bool.false_eq_true, ↓reduceIte] at he; linarith)
  · filter_upwards [ae_sum_records h (a - b)] with ω hω t ht u hu he
    exact hω t ht u hu (by simp only [Affine.map, Bool.false_eq_true, ↓reduceIte] at he; linarith)
  · filter_upwards [ae_difference_records h (a - b)] with ω hω t ht u hu he
    exact hω t ht u hu (by simp only [Affine.map, Bool.false_eq_true, ↓reduceIte] at he; linarith)

end BrownianRecords

namespace Passage

open MoT.Lev

theorem ae_pair_affine (a b : ℝ) (e₁ e₂ : Bool) :
    ∀ᵐ w : WienerPair ∂pairLaw,
      Affine.map a e₁ '' closure (range fun t => (Time w.1 t : ℝ)) ∩
      Affine.map b e₂ '' closure (range fun t => (Time w.2 t : ℝ))
      ⊆ {z | z = a ∧ z = b} := by
  have mf : MeasurePreserving Prod.fst pairLaw wiener := measurePreserving_fst
  have ms : MeasurePreserving Prod.snd pairLaw wiener := measurePreserving_snd
  filter_upwards [mf.quasiMeasurePreserving.ae ae_range_subset_records,
    ms.quasiMeasurePreserving.ae ae_range_subset_records,
    BrownianRecords.ae_affine_records brownian_pair a b e₁ e₂] with w h₁ h₂ hi
  rintro z ⟨⟨x, hx, hzx⟩, ⟨y, hy, hzy⟩⟩
  rw [closure_coe_range] at hx hy
  rcases hx with ⟨t, ht, rfl⟩
  rcases hy with ⟨u, hu, rfl⟩
  obtain ⟨rfl, rfl⟩ := hi t (h₁ ht) u (h₂ hu) (hzx.trans hzy.symm)
  constructor
  · simpa [Affine.map] using hzx.symm
  · simpa [Affine.map] using hzy.symm

#print axioms ae_pair_affine

end Passage
end CriticalFK.P32
