import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-! Diagonal extraction. The selection argument follows `AlmostSureLFPP.Pfb.diag`,
with only the elementary filter dependencies needed here. -/

noncomputable section
open Filter Topology

namespace CriticalFK.F01

theorem diagonal_subsequence {q : ℕ → (ℕ → ℕ) → Prop}
    (hq : ∀ i t, q i t → ∀ u : ℕ → ℕ, Tendsto u atTop atTop → q i (fun n => t (u n)))
    (hc : ∀ i t t' N, q i t → (∀ n, N ≤ n → t' n = t n) → q i t')
    (h : ∀ i, ∀ t : ℕ → ℕ, StrictMono t →
      ∃ t' : ℕ → ℕ, StrictMono t' ∧ q i (fun n => t (t' n))) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ i, q i t := by
  choose g hg hgq using fun (i : ℕ) (t : {t : ℕ → ℕ // StrictMono t}) => h i t.1 t.2
  let T : ℕ → {t : ℕ → ℕ // StrictMono t} := fun i =>
    Nat.rec ⟨fun n => g 0 ⟨id, strictMono_id⟩ n, hg _ _⟩
      (fun i t => ⟨fun n => t.1 (g (i + 1) t n), t.2.comp (hg _ _)⟩) i
  have hT : ∀ i, T (i + 1) =
      ⟨fun n => (T i).1 (g (i + 1) (T i) n), (T i).2.comp (hg _ _)⟩ := fun _ => rfl
  have hTq : ∀ i, q i (T i).1 := fun i => by
    cases i with
    | zero => exact hgq 0 ⟨id, strictMono_id⟩
    | succ i => rw [hT]; exact hgq (i + 1) (T i)
  have hsub : ∀ i m, ∃ u : ℕ → ℕ, StrictMono u ∧
      ∀ n, (T (i + m)).1 n = (T i).1 (u n) := fun i m => by
    induction m with
    | zero => exact ⟨id, strictMono_id, fun _ => rfl⟩
    | succ m ih =>
      obtain ⟨u, hu, h1⟩ := ih
      refine ⟨fun n => u (g (i + m + 1) (T (i + m)) n), hu.comp (hg _ _), fun n => ?_⟩
      rw [← add_assoc, hT]
      exact h1 _
  refine ⟨fun n => (T n).1 n, strictMono_nat_of_lt_succ fun n => ?_, fun i => ?_⟩
  · rw [hT]
    exact (T n).2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hg _ _).le_apply)
  · choose u hu hu' using hsub i
    have h1 := hq i _ (hTq i) (fun n => u (n - i) n)
      (tendsto_atTop_mono (fun n => (hu (n - i)).le_apply) tendsto_id)
    refine hc i _ _ i h1 fun n hn => ?_
    rw [← hu' (n - i) n, Nat.add_sub_cancel' hn]

theorem locallyUniform_subsequence {α β : Type*} [TopologicalSpace α] [UniformSpace β]
    {F : ℕ → α → β} {f : α → β} {s : Set α}
    (h : TendstoLocallyUniformlyOn F f atTop s) {t : ℕ → ℕ}
    (ht : Tendsto t atTop atTop) :
    TendstoLocallyUniformlyOn (fun n => F (t n)) f atTop s := by
  intro u hu x hx
  obtain ⟨v, hv, he⟩ := h u hu x hx
  exact ⟨v, hv, ht.eventually he⟩

end CriticalFK.F01
