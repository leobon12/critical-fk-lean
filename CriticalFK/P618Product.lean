import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! P618: a shift invariant measure is a product. -/
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace CriticalFK.P618
/-- **A shift invariant measure on `ℝ × S`** with a finite strip is a product. -/
theorem shift_product {S : Type*} [MeasurableSpace S] {M : Measure (ℝ × S)} (hM : ∀ a : ℝ, M.map (fun x => (x.1 + a, x.2)) = M)
    (hf : M {x | x.1 ∈ Ico 0 1} ≠ ⊤) : M = (volume : Measure ℝ).prod ((M.restrict {x | x.1 ∈ Ico 0 1}).map Prod.snd) := by
  have hI : MeasurableSet {x : ℝ × S | x.1 ∈ Ico (0 : ℝ) 1} := measurable_fst measurableSet_Ico
  have hfin : IsFiniteMeasure (M.restrict {x | x.1 ∈ Ico (0 : ℝ) 1}) := ⟨by rw [Measure.restrict_apply_univ]; exact hf.lt_top⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  set m : Measure ℝ := (M.restrict (Prod.snd ⁻¹' t)).map Prod.fst with hm
  have hmA : ∀ A, MeasurableSet A → m A = M (A ×ˢ t) := fun A hA => by
    rw [hm, Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]; rfl
  have hinv : m.IsAddLeftInvariant := ⟨fun g => by
    ext A hA
    have hg : Measurable fun x : ℝ => g + x := by fun_prop
    rw [Measure.map_apply hg hA, hmA _ (hg hA), hmA _ hA]
    conv_rhs => rw [← hM g]
    rw [Measure.map_apply (by fun_prop) (hA.prod ht)]
    congr 1
    ext x; simp [add_comm]⟩
  have h01 : m (Ico 0 1) = M ({x | x.1 ∈ Ico (0 : ℝ) 1} ∩ Prod.snd ⁻¹' t) := by rw [hmA _ measurableSet_Ico]; rfl
  have hsf : SigmaFinite m := by
    refine Measure.sigmaFinite_of_countable (S := range fun n : ℤ => Ico (n : ℝ) (n + 1)) (countable_range _) ?_ ?_
    · rintro _ ⟨n, rfl⟩
      have h1 := hinv.map_add_left_eq_self (n : ℝ)
      have h2 : m (Ico (n : ℝ) (n + 1)) = m (Ico 0 1) := by
        conv_lhs => rw [← h1]
        rw [Measure.map_apply (by fun_prop) measurableSet_Ico]
        congr 1; ext x; simp
      show m _ < ⊤
      rw [h2, h01]
      exact (measure_mono inter_subset_left).trans_lt hf.lt_top
    · refine eq_univ_of_forall fun x => ⟨_, ⟨⌊x⌋, rfl⟩, Int.floor_le x, Int.lt_floor_add_one x⟩
  have hu := Measure.addHaarMeasure_unique m TopologicalSpace.PositiveCompacts.Icc01
  rw [addHaarMeasure_eq_volume] at hu
  set κ := m (TopologicalSpace.PositiveCompacts.Icc01 : Set ℝ) with hκ
  have hκ1 : m (Ico 0 1) = κ := by
    rw [hu, Measure.smul_apply, Real.volume_Ico]; simp
  rw [← hmA s hs, hu, Measure.smul_apply, smul_eq_mul, mul_comm, ← hκ1, h01, Measure.map_apply measurable_snd ht,
    Measure.restrict_apply (measurable_snd ht), inter_comm]

#print axioms shift_product
end CriticalFK.P618
