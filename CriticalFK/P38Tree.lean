import Mathlib.Order.KonigLemma
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! The compactness step in local finiteness of a nested family. Per-level
local finiteness alone is insufficient: one must also rule out a branch
whose diameters stay bounded away from zero. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped Classical

namespace CriticalFK.P38

theorem uniform_small_levels {α : ℕ → Type*}
    (π : {i j : ℕ} → i ≤ j → α j → α i)
    (π_refl : ∀ i (a : α i), π le_rfl a = a)
    (π_trans : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k) (a : α k),
      π hij (π hjk a) = π (hij.trans hjk) a)
    (w : (n : ℕ) → α n → ℝ)
    (hmono : ∀ i j (hij : i ≤ j) (a : α j), w j a ≤ w i (π hij a))
    (hfinite : ∀ n ε, 0 < ε → {a : α n | ε ≤ w n a}.Finite)
    (hbranch : ∀ f : (n : ℕ) → α n,
      (∀ i j (hij : i ≤ j), π hij (f j) = f i) →
      Tendsto (fun n => w n (f n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ a : α n, w n a < ε := by
  by_contra h
  push Not at h
  let β (n : ℕ) := {a : α n // ε ≤ w n a}
  have hne (n : ℕ) : Nonempty (β n) := by
    obtain ⟨j, hnj, a, ha⟩ := h n
    exact ⟨⟨π hnj a, ha.trans (hmono n j hnj a)⟩⟩
  let (n : ℕ) : Nonempty (β n) := hne n
  let (n : ℕ) : Finite (β n) := (hfinite n ε hε).to_subtype
  let q : {i j : ℕ} → i ≤ j → β j → β i :=
    fun {i j} hij a => ⟨π hij a.val, a.property.trans (hmono i j hij a.val)⟩
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite q
    (by intro i a; exact Subtype.ext (π_refl i a.val))
    (by intro i j k hij hjk a; exact Subtype.ext (π_trans i j k hij hjk a.val))
    (fun _ _ => Set.toFinite _)
  have ht := hbranch (fun n => (f n).val)
    (fun i j hij => congrArg Subtype.val (hf hij))
  have hev : ∀ᶠ n in atTop, w n (f n).val < ε :=
    ht.eventually (gt_mem_nhds hε)
  obtain ⟨n, hn⟩ := hev.exists
  exact (not_lt_of_ge (f n).property) hn

/-- The union over all depths is locally finite once compatible infinite
branches shrink and each individual depth is locally finite. -/
theorem finite_large_nodes {α : ℕ → Type*}
    (π : {i j : ℕ} → i ≤ j → α j → α i)
    (π_refl : ∀ i (a : α i), π le_rfl a = a)
    (π_trans : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k) (a : α k),
      π hij (π hjk a) = π (hij.trans hjk) a)
    (w : (n : ℕ) → α n → ℝ)
    (hmono : ∀ i j (hij : i ≤ j) (a : α j), w j a ≤ w i (π hij a))
    (hfinite : ∀ n ε, 0 < ε → {a : α n | ε ≤ w n a}.Finite)
    (hbranch : ∀ f : (n : ℕ) → α n,
      (∀ i j (hij : i ≤ j), π hij (f j) = f i) →
      Tendsto (fun n => w n (f n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    {a : (n : ℕ) × α n | ε ≤ w a.1 a.2}.Finite := by
  obtain ⟨N, hN⟩ := uniform_small_levels π π_refl π_trans w hmono hfinite hbranch hε
  have hf : (⋃ n : Fin N, Sigma.mk n.val '' {a : α n.val | ε ≤ w n.val a}).Finite :=
    Set.finite_iUnion (fun n => (hfinite n.val ε hε).image (Sigma.mk n.val))
  apply hf.subset
  rintro ⟨n, a⟩ ha
  have hn : n < N := by
    by_contra hh
    exact (not_lt_of_ge ha) (hN n (le_of_not_gt hh) a)
  exact mem_iUnion.mpr ⟨⟨n, hn⟩, mem_image_of_mem _ ha⟩

#print axioms uniform_small_levels
#print axioms finite_large_nodes

end CriticalFK.P38
