import CriticalFK.P468BeadPhase

/-! Termination of the alternating cutting scheme. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25

theorem PrefixState.leaf_next {v : PrefixState} (hv : criticalPm.Leaf v.ty) (s : Side) :
    PrefixState.next true v s = v := by
  cases v with
  | root =>
    have h := lm4_pos
    simp only [ty, Pm.Leaf, criticalPm] at hv
    rcases hv.2 with h' | h' <;> linarith
  | bead t e => cases t <;> cases e <;> simp [ty, beadType, Pm.Leaf] at hv
  | standard t =>
    change criticalPm.Leaf t at hv
    change PrefixState.standard (criticalPm.nx t s) = .standard t
    rw [Pm.nx, if_pos hv]

theorem state_ends {v : ℕ → PrefixState} {s : ℕ → Side} {α : ℕ → ℝ}
    (h0 : v 0 = .root) (hv : ∀ n, v (n + 1) = PrefixState.next true (v n) (s n))
    (hvalid : ∀ n, criticalPm.Vt (v n).ty) (hα : ∀ n, α n ∈ Ioo (0 : ℝ) 1)
    (hA : ∀ n, s n = .left → α (n + 1) ≤ α n)
    (hB : ∀ n, s n = .right → α n ≤ α (n + 1))
    {u : ℝ} (hu : Tendsto (fun n => criticalPm.uv (v n).ty (α n)) atTop (𝓝 u)) :
    ∃ n, criticalPm.Leaf (v n).ty := by
  obtain ⟨N, t, ht⟩ := enters_standard h0 hv hα hA hB hu
  have hh : ∀ k, ∃ t, v (k + N) = .standard t := by
    intro k
    induction k with
    | zero => exact ⟨t, by simpa using ht⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨criticalPm.nx t (s (k + N)), ?_⟩
      rw [show k + 1 + N = k + N + 1 by omega, hv, ht]
      rfl
  choose τ hτ using hh
  have hn : ∀ n, τ (n + 1) = criticalPm.nx (τ n) (s (n + N)) := by
    intro n
    have hh := hv (n + N)
    rw [← show n + 1 + N = n + N + 1 by omega, hτ (n + 1), hτ n] at hh
    exact PrefixState.standard.inj hh
  have hc : Tendsto (fun n => criticalPm.uv (τ n) (α (n + N))) atTop (𝓝 u) := by
    refine ((tendsto_add_atTop_iff_nat N).2 hu).congr fun n => ?_
    rw [hτ]; rfl
  obtain ⟨n, hn⟩ := Pm.ends (p := criticalPm) (t := τ) (α := fun n => α (n + N))
    (s := fun n => s (n + N)) (fun n => hα (n + N)) (fun n => by
      have h := hvalid (n + N)
      rwa [hτ] at h) hn
    (fun n _ hs => by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hA (n + N) hs)
    (fun n _ hs => by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hB (n + N) hs) hc
  refine ⟨n + N, ?_⟩
  rw [hτ]; exact hn

theorem state_ends_after {v : ℕ → PrefixState} {s : ℕ → Side} {α : ℕ → ℝ}
    (h0 : v 0 = .root) (hv : ∀ n, v (n + 1) = PrefixState.next true (v n) (s n))
    (hvalid : ∀ n, criticalPm.Vt (v n).ty) (hα : ∀ n, α n ∈ Ioo (0 : ℝ) 1)
    (hA : ∀ n, s n = .left → α (n + 1) ≤ α n)
    (hB : ∀ n, s n = .right → α n ≤ α (n + 1))
    {u : ℝ} (hu : Tendsto (fun n => criticalPm.uv (v n).ty (α n)) atTop (𝓝 u)) (N : ℕ) :
    ∃ n, N < n ∧ criticalPm.Leaf (v n).ty := by
  obtain ⟨n, hn⟩ := state_ends h0 hv hvalid hα hA hB hu
  have hh : ∀ k, v (n + k) = v n := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [← Nat.add_assoc, hv, ih, PrefixState.leaf_next hn]
  exact ⟨n + (N + 1), by omega, by rwa [hh]⟩

end CriticalFK.P468

#print axioms CriticalFK.P468.state_ends_after
