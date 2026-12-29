import CriticalFK.P165Walk
import CriticalFK.P165Path

/-! Elementary jump calculus for the exact discrete clock. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

lemma floor_path_left {E : Type*} [TopologicalSpace E] [T2Space E]
    {τ t : ℝ≥0} (hτ : 0 < τ) (ht : 0 < t) (x : ℕ → E) :
    ∃ i : ℕ, (i : ℝ≥0) * τ < t ∧ t ≤ ((i : ℝ≥0) + 1) * τ ∧
      Function.leftLim (fun s : ℝ≥0 => x ⌊s / τ⌋₊) t = x i := by
  let i := ⌈t / τ⌉₊ - 1
  have hc : 0 < ⌈t / τ⌉₊ := Nat.ceil_pos.mpr (div_pos ht hτ)
  have hi : i + 1 = ⌈t / τ⌉₊ := Nat.sub_add_cancel hc
  have hlt : (i : ℝ≥0) * τ < t := by
    rw [← lt_div_iff₀ hτ]
    exact Nat.lt_ceil.mp (by omega)
  have hle : t ≤ ((i : ℝ≥0) + 1) * τ := by
    rw [← div_le_iff₀ hτ]
    have h := Nat.le_ceil (t / τ)
    rw [← hi] at h
    exact_mod_cast h
  haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  refine ⟨i, hlt, hle, leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
  have hf : ⌊s / τ⌋₊ = i := by
    rw [Nat.floor_eq_iff (zero_le : (0 : ℝ≥0) ≤ s / τ)]
    exact ⟨(le_div_iff₀ hτ).mpr hs.1.le,
      (div_lt_iff₀ hτ).mpr (hs.2.trans_le hle)⟩
  simp only [hf]

lemma floor_path_jump {E : Type*} [TopologicalSpace E] [T2Space E]
    {τ t : ℝ≥0} (hτ : 0 < τ) (ht : 0 < t) (x : ℕ → E)
    (hj : x ⌊t / τ⌋₊ ≠ Function.leftLim (fun s : ℝ≥0 => x ⌊s / τ⌋₊) t) :
    ∃ i : ℕ, t = ((i : ℝ≥0) + 1) * τ ∧
      Function.leftLim (fun s : ℝ≥0 => x ⌊s / τ⌋₊) t = x i ∧
      x ⌊t / τ⌋₊ = x (i + 1) := by
  obtain ⟨i, hlt, hle, hl⟩ := floor_path_left hτ ht x
  have he : t = ((i : ℝ≥0) + 1) * τ := by
    by_contra hn
    have hf : ⌊t / τ⌋₊ = i := by
      rw [Nat.floor_eq_iff (zero_le : (0 : ℝ≥0) ≤ t / τ)]
      exact ⟨(le_div_iff₀ hτ).mpr hlt.le,
        (div_lt_iff₀ hτ).mpr (lt_of_le_of_ne hle hn)⟩
    exact hj (by rw [hl, hf])
  refine ⟨i, he, hl, ?_⟩
  rw [he, mul_div_cancel_right₀ _ hτ.ne']
  have hf : ⌊(i : ℝ≥0) + 1⌋₊ = i + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.floor_natCast (R := ℝ≥0) (i + 1)
  rw [hf]

lemma timeChange_left_close {f g : ℝ≥0 → ℝ} (hf : IsCadlag f) (hg : IsCadlag g)
    (l : ℝ≥0 ≃o ℝ≥0) {t : ℝ≥0} (ht : 0 < t) {ε : ℝ}
    (hc : ∀ s ≤ t, |f (l s) - g s| ≤ ε) :
    |Function.leftLim f (l t) - Function.leftLim g t| ≤ ε := by
  haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hl : Tendsto l (𝓝[<] t) (𝓝[<] (l t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨l.continuous.continuousWithinAt,
      eventually_nhdsWithin_of_forall fun s hs => l.strictMono hs⟩
  exact le_of_tendsto (((hf.tendsto_nhdsLT_leftLim (l t)).comp hl).sub
    (hg.tendsto_nhdsLT_leftLim t)).abs
    (eventually_nhdsWithin_of_forall fun s hs => hc s hs.le)

#print axioms floor_path_jump
#print axioms timeChange_left_close
end CriticalFK.P163
