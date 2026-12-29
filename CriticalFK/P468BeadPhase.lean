import CriticalFK.P468TreePrefix

/-! A branch cannot stay in the alternating beads forever. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25

def beadPm : Pm := ⟨lm4, lm4, lm4_pos, lm4_pos, by linarith⟩

theorem beadPm_ht : beadPm.ht 0 = 0 := by simp [Pm.ht, beadPm]

def beadPhase : Side → Bool → Ty
  | .left, false => ⟨.B2, 0⟩
  | .left, true => ⟨.B1, 0⟩
  | .right, false => ⟨.A1, 0⟩
  | .right, true => ⟨.A2, 0⟩

theorem beadPhase_valid (s : Side) (e : Bool) : beadPm.Vt (beadPhase s e) := by
  have h := lm4_pos
  cases s <;> cases e <;> simp [beadPhase, Pm.Vt, beadPm, h, h.le]

theorem beadPhase_not_leaf (s : Side) (e : Bool) : ¬ beadPm.Leaf (beadPhase s e) := by
  cases s <;> cases e <;> simp [Pm.Leaf, beadPhase]

theorem beadPhase_next (s : Side) (e : Bool) :
    beadPm.nx (beadPhase s e) s.opp = beadPhase s (!e) := by
  rw [Pm.nx, if_neg (beadPhase_not_leaf s e)]
  cases s <;> cases e <;> rfl

theorem beadPhase_value (s : Side) (e : Bool) (α : ℝ) :
    criticalPm.uv (beadType s e) α = s.sign * lm4 + beadPm.uv (beadPhase s e) α := by
  unfold Pm.uv
  rw [beadType_values]
  cases s <;> cases e <;>
    simp [beadPhase, beadValues, Pm.yl, Pm.v1, Pm.v2, beadPm_ht,
      Side.select, Side.sign] <;> ring

theorem beadPhase_ends (s : Side) (e : ℕ → Bool) (α : ℕ → ℝ)
    (hα : ∀ n, α n ∈ Ioo (0 : ℝ) 1) (he : ∀ n, e (n + 1) = !(e n))
    (hA : s = .right → ∀ n, α (n + 1) ≤ α n)
    (hB : s = .left → ∀ n, α n ≤ α (n + 1))
    {u : ℝ} (hu : Tendsto (fun n => criticalPm.uv (beadType s (e n)) (α n)) atTop (𝓝 u)) : False := by
  have hc : Tendsto (fun n => beadPm.uv (beadPhase s (e n)) (α n)) atTop (𝓝 (u - s.sign * lm4)) := by
    convert hu.sub_const (s.sign * lm4) using 1
    funext n
    rw [beadPhase_value]
    ring
  obtain ⟨n, hn⟩ := Pm.ends (p := beadPm) (t := fun n => beadPhase s (e n))
    (s := fun _ => s.opp) hα (fun n => beadPhase_valid s (e n))
    (fun n => by rw [beadPhase_next, he]) (fun n _ hs => by
      cases s
      · simp [Side.opp] at hs
      · exact hA rfl n) (fun n _ hs => by
      cases s
      · exact hB rfl n
      · simp [Side.opp] at hs) hc
  exact beadPhase_not_leaf s (e n) hn

theorem PrefixState.standard_next_iff (v : PrefixState) (s : Side) (t : Ty)
    (hv : v = .standard t) : PrefixState.next true v s = .standard (criticalPm.nx t s) := by
  rw [hv]; rfl

/-- Convergence of the harmonic means forces a branch of the alternating
tree to enter one of its old-side disks. -/
theorem enters_standard {v : ℕ → PrefixState} {s : ℕ → Side} {α : ℕ → ℝ}
    (h0 : v 0 = .root) (hv : ∀ n, v (n + 1) = PrefixState.next true (v n) (s n))
    (hα : ∀ n, α n ∈ Ioo (0 : ℝ) 1)
    (hA : ∀ n, s n = .left → α (n + 1) ≤ α n)
    (hB : ∀ n, s n = .right → α n ≤ α (n + 1))
    {u : ℝ} (hu : Tendsto (fun n => criticalPm.uv (v n).ty (α n)) atTop (𝓝 u)) :
    ∃ n t, v n = .standard t := by
  by_contra! hn
  have hh : ∀ n, ∃ e, v (n + 1) = .bead (s 0) e := by
    intro n
    induction n with
    | zero => exact ⟨false, by rw [hv, h0]; rfl⟩
    | succ n ih =>
      obtain ⟨e, he⟩ := ih
      rw [hv, he]
      by_cases hs : s (n + 1) = s 0
      · have hbad := hn (n + 1 + 1) (oldType (s 0) e)
        rw [hv, he] at hbad
        simp [PrefixState.next, hs] at hbad
      · exact ⟨!e, by simp [PrefixState.next, hs]⟩
  choose e he using hh
  have hs : ∀ n, s (n + 1) = (s 0).opp ∧ e (n + 1) = !(e n) := by
    intro n
    have h1 := hv (n + 1)
    rw [he n, he (n + 1)] at h1
    have hne : s (n + 1) ≠ s 0 := by
      intro hx
      simp [PrefixState.next, hx] at h1
    have hse : s (n + 1) = (s 0).opp := by
      cases h : s 0 <;> cases h' : s (n + 1) <;> simp_all [Side.opp]
    refine ⟨hse, ?_⟩
    simpa [PrefixState.next, hne] using h1
  apply beadPhase_ends (s 0) e (fun n => α (n + 1)) (fun n => hα (n + 1))
    (fun n => (hs n).2) (fun h n => by
      apply hA (n + 1)
      rw [(hs n).1, h]; rfl) (fun h n => by
      apply hB (n + 1)
      rw [(hs n).1, h]; rfl) (u := u)
  refine ((tendsto_add_atTop_iff_nat 1).2 hu).congr fun n => ?_
  rw [he]; rfl

end CriticalFK.P468

#print axioms CriticalFK.P468.enters_standard
