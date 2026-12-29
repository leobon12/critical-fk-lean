import IGBlueprint.Chordal
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! Finite strictly increasing clocks, including both endpoints. -/
noncomputable section
open Set Topology IGBlueprint
open scoped NNReal ENNReal
namespace CriticalFK.P225

structure FiniteClock (S : ℝ) where
  nonneg : 0 ≤ S
  toFun : ℝ → ℝ
  zero : toFun 0 = 0
  strict : StrictMonoOn toFun (Icc 0 S)
  cont : ContinuousOn toFun (Icc 0 S)

namespace FiniteClock
variable {S : ℝ} (c : FiniteClock S)

theorem nonneg_at {t : ℝ} (ht : t ∈ Icc 0 S) : 0 ≤ c.toFun t := by
  rw [← c.zero]
  exact c.strict.monotoneOn ⟨le_rfl, c.nonneg⟩ ht ht.1

theorem mem_at {t : ℝ} (ht : t ∈ Icc 0 S) :
    c.toFun t ∈ Icc 0 (c.toFun S) :=
  ⟨c.nonneg_at ht, c.strict.monotoneOn ht ⟨c.nonneg, le_rfl⟩ ht.2⟩

def equiv : Icc (0 : ℝ) S ≃o Icc (0 : ℝ) (c.toFun S) :=
  StrictMono.orderIsoOfSurjective (fun t => ⟨c.toFun t, c.mem_at t.2⟩)
    (fun a b hab => c.strict a.2 b.2 hab) (by
      rintro ⟨y, hy⟩
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc c.nonneg c.cont
        (show y ∈ Icc (c.toFun 0) (c.toFun S) by simpa [c.zero] using hy)
      exact ⟨⟨t, ht⟩, Subtype.ext he⟩)

@[simp] theorem equiv_apply (t : Icc (0 : ℝ) S) :
    (c.equiv t : ℝ) = c.toFun t := rfl

def inverse (s : ℝ) : ℝ :=
  c.equiv.symm (projIcc 0 (c.toFun S) (c.nonneg_at ⟨c.nonneg, le_rfl⟩) s)

theorem inverse_mem (s : ℝ) : c.inverse s ∈ Icc 0 S :=
  (c.equiv.symm _).2

theorem continuous_inverse : Continuous c.inverse :=
  continuous_subtype_val.comp (c.equiv.symm.toHomeomorph.continuous.comp
    continuous_projIcc)

theorem inverse_at {t : ℝ} (ht : t ∈ Icc 0 S) :
    c.inverse (c.toFun t) = t := by
  unfold inverse
  rw [projIcc_of_mem _ (c.mem_at ht)]
  exact congrArg Subtype.val (c.equiv.symm_apply_apply ⟨t, ht⟩)

theorem at_inverse {s : ℝ} (hs : s ∈ Icc 0 (c.toFun S)) :
    c.toFun (c.inverse s) = s := by
  unfold inverse
  rw [projIcc_of_mem _ hs]
  exact congrArg Subtype.val (c.equiv.apply_symm_apply ⟨s, hs⟩)

@[simp] theorem inverse_zero : c.inverse 0 = 0 := by
  calc c.inverse 0 = c.inverse (c.toFun 0) := congrArg c.inverse c.zero.symm
    _ = 0 := c.inverse_at ⟨le_rfl, c.nonneg⟩

theorem inverse_after {s : ℝ} (hs : c.toFun S ≤ s) : c.inverse s = S := by
  have he : projIcc 0 (c.toFun S) (c.nonneg_at ⟨c.nonneg, le_rfl⟩) s =
      projIcc 0 (c.toFun S) (c.nonneg_at ⟨c.nonneg, le_rfl⟩) (c.toFun S) := by
    apply Subtype.ext
    simp [projIcc, min_eq_left hs, max_eq_right (c.nonneg_at ⟨c.nonneg, le_rfl⟩)]
  change (c.equiv.symm _ : ℝ) = S
  rw [he]
  exact c.inverse_at ⟨c.nonneg, le_rfl⟩

theorem inverse_mono : Monotone c.inverse := by
  intro s t hst
  exact c.equiv.symm.monotone (monotone_projIcc _ hst)

def nn (t : ℝ) : ℝ≥0 := (c.toFun t).toNNReal

@[simp] theorem coe_nn {t : ℝ} (ht : t ∈ Icc 0 S) :
    (c.nn t : ℝ) = c.toFun t := Real.coe_toNNReal _ (c.nonneg_at ht)

@[simp] theorem nn_zero : c.nn 0 = 0 := by simp [nn, c.zero]

theorem continuousOn_nn : ContinuousOn c.nn (Icc 0 S) :=
  continuous_real_toNNReal.comp_continuousOn c.cont

theorem strictMonoOn_nn : StrictMonoOn c.nn (Icc 0 S) := by
  intro s hs t ht hst
  exact_mod_cast (show (c.nn s : ℝ) < (c.nn t : ℝ) by
    rw [c.coe_nn hs, c.coe_nn ht]; exact c.strict hs ht hst)

theorem inverse_nn {t : ℝ} (ht : t ∈ Icc 0 S) : c.inverse (c.nn t) = t := by
  rw [c.coe_nn ht, c.inverse_at ht]

theorem track_inverse {t : ℝ} (ht : t ∈ Icc 0 S) :
    (fun s : ℝ≥0 => c.inverse s) '' Icc 0 (c.nn t) = Icc 0 t := by
  ext u
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(c.inverse_mem s).1, ?_⟩
    rw [← c.inverse_nn ht]
    exact c.inverse_mono (by exact_mod_cast hs.2)
  · intro hu
    have huS : u ∈ Icc 0 S := ⟨hu.1, hu.2.trans ht.2⟩
    refine ⟨c.nn u, ⟨bot_le, ?_⟩, c.inverse_nn huS⟩
    exact c.strictMonoOn_nn.monotoneOn huS ht hu.2

end FiniteClock
end CriticalFK.P225
