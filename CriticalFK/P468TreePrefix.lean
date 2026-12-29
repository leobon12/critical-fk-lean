import CriticalFK.P468TreeTypes

/-! Complete any finite number of Q15 cuts by standard two-valued trees. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25

inductive PrefixState
  | root
  | bead (side : Side) (even : Bool)
  | standard (ty : Ty)

namespace PrefixState

def ty : PrefixState → Ty
  | .root => ⟨.P, 0⟩
  | .bead s e => beadType s e
  | .standard t => t

def split (active : Bool) : PrefixState → Spl
  | .root => std (0, 0) 0 1
  | .bead s e => if active then beadSplit s e else criticalPm.St (beadType s e)
  | .standard t => criticalPm.St t

def next (active : Bool) : PrefixState → Side → PrefixState
  | .root, s => .bead s false
  | .bead s e, t => if active then
      if t = s then .standard (oldType s e) else .bead s (!e)
    else .standard (criticalPm.nx (beadType s e) t)
  | .standard t, s => .standard (criticalPm.nx t s)

theorem root_valid : criticalPm.Vt (ty .root) := by
  have h := lm4_pos
  refine ⟨⟨?_, ?_⟩, fun h => False.elim (h rfl)⟩ <;> change _ ≤ _ <;> dsimp [ty, criticalPm] <;> linarith

theorem next_valid (a : Bool) (v : PrefixState) (s : Side) (hv : criticalPm.Vt v.ty) :
    criticalPm.Vt (ty (next a v s)) := by
  cases v with
  | root => exact beadType_valid s false
  | standard t => exact hv.nx s
  | bead t e =>
    cases a
    · exact hv.nx s
    · by_cases h : s = t
      · simpa only [next, ↓reduceIte, h, ty] using oldType_valid t e
      · simpa only [next, ↓reduceIte, h, ty] using beadType_valid t (!e)

theorem split_lr (a : Bool) (v : PrefixState) (i : Ix) :
    (split a v).lr i = criticalPm.yl (ty (next a v i.1)) := by
  cases v with
  | root =>
    rw [show ty (next a .root i.1) = beadType i.1 false from rfl, beadType_values]
    rcases i with ⟨_ | _, k⟩ <;> simp [split, std, beadValues, Side.select, Side.sign]
  | standard t => exact Pm.St_lr t i
  | bead s e =>
    cases a
    · exact Pm.St_lr (beadType s e) i
    · by_cases hi : i.1 = s
      · rcases i with ⟨t, k⟩
        change t = s at hi
        subst t
        simpa [split, next, ty] using beadSplit_old s e k
      · have ho : i.1 = s.opp := by
          rcases i with ⟨t, k⟩
          change t ≠ s at hi
          cases s <;> cases t <;> simp_all [Side.opp]
        rcases i with ⟨t, k⟩
        change t = s.opp at ho
        subst t
        simpa [split, next, ty, hi] using beadSplit_next s e k

theorem split_ok (a : Bool) (v : PrefixState) (hv : criticalPm.Vt v.ty) :
    (split a v).Ok (criticalPm.yl v.ty) (2 * lm4) := by
  cases v with
  | root =>
    have h := Pm.St_ok hv
    have hr := St_root critical_ht_zero
    change (criticalPm.St ⟨.P, 0⟩).Ok _ _ at h
    rw [hr] at h
    simpa [split, ty, criticalPm] using h
  | standard t => simpa [split, ty, criticalPm] using Pm.St_ok hv
  | bead s e =>
    cases a
    · simpa [split, ty, criticalPm] using Pm.St_ok hv
    · exact beadSplit_ok s e

theorem split_ni (a : Bool) (v : PrefixState) (hv : criticalPm.Vt v.ty) :
    ∀ᵐ c ∂(split a v).law, NI H ((split a v).reg c) := by
  cases v with
  | root =>
    have h := Pm.St_ni hv
    have hr := St_root critical_ht_zero
    change ∀ᵐ c ∂(criticalPm.St ⟨.P, 0⟩).law, NI H ((criticalPm.St ⟨.P, 0⟩).reg c) at h
    rw [hr] at h
    exact h
  | standard t => exact Pm.St_ni hv
  | bead s e =>
    cases a
    · exact Pm.St_ni hv
    · exact beadSplit_ni s e

theorem next_not_root (a : Bool) (v : PrefixState) (s : Side) : next a v s ≠ .root := by
  cases v <;> cases a <;> simp only [next, ↓reduceIte]
  all_goals try simp
  split_ifs <;> simp

theorem split_false (v : PrefixState) (hv : v ≠ .root) : split false v = criticalPm.St v.ty := by
  cases v <;> simp_all [split, ty]

theorem next_false (v : PrefixState) (hv : v ≠ .root) (s : Side) :
    ty (next false v s) = criticalPm.nx v.ty s := by
  cases v <;> simp_all [next, ty]

end PrefixState

def prefixState (N : ℕ) : Nd → PrefixState
  | [] => .root
  | i :: ν => PrefixState.next (decide (ν.length ≤ N)) (prefixState N ν) i.1

def prefixTree (N : ℕ) : Tr :=
  ⟨fun ν => (prefixState N ν).split (decide (ν.length ≤ N)), (0, 0)⟩

theorem prefixState_valid (N : ℕ) : ∀ ν, criticalPm.Vt (prefixState N ν).ty
  | [] => PrefixState.root_valid
  | i :: ν => PrefixState.next_valid _ _ i.1 (prefixState_valid N ν)

theorem prefixState_not_root (N : ℕ) {ν : Nd} (hν : ν ≠ []) : prefixState N ν ≠ .root := by
  cases ν with
  | nil => exact (hν rfl).elim
  | cons i ν => exact PrefixState.next_not_root _ _ _

theorem prefixTree_vl (N : ℕ) : ∀ ν, (prefixTree N).vl ν = criticalPm.yl (prefixState N ν).ty
  | [] => rfl
  | i :: ν => PrefixState.split_lr _ _ i

theorem prefixTree_ok (N : ℕ) : (prefixTree N).Ok (2 * lm4) := fun ν => by
  rw [prefixTree_vl]
  exact PrefixState.split_ok _ _ (prefixState_valid N ν)

theorem prefixTree_tail (N : ℕ) :
    TailTyped (prefixTree N) criticalPm (fun ν => (prefixState N ν).ty) N := by
  have he : ∀ ν : Nd, N < ν.length → decide (ν.length ≤ N) = false :=
    fun ν hν => decide_eq_false (not_le.2 hν)
  have hn : ∀ ν : Nd, N < ν.length → prefixState N ν ≠ .root := fun ν hν =>
    prefixState_not_root N (fun h => by simp [h] at hν)
  refine ⟨fun ν hν => ?_, fun ν _ => prefixState_valid N ν, fun ν hν i => ?_, fun ν _ => prefixTree_vl N ν⟩
  · change PrefixState.split _ _ = _
    rw [he ν hν]
    exact PrefixState.split_false _ (hn ν hν)
  · change PrefixState.ty (PrefixState.next _ _ _) = _
    rw [he ν hν]
    exact PrefixState.next_false _ (hn ν hν) _

theorem prefixTree_ni (N : ℕ) (ν : Nd) :
    ∀ᵐ c ∂((prefixTree N).S ν).law, NI H (((prefixTree N).S ν).reg c) :=
  PrefixState.split_ni _ _ (prefixState_valid N ν)

theorem prefixTree_full (N : ℕ) :
    ∀ᵐ ω ∂(prefixTree N).P,
      volume (H \ (prefixTree N).rg (tailInterior criticalPm (fun ν => (prefixState N ν).ty) N) ω) = 0 :=
  (prefixTree_tail N).full (prefixTree_ok N)

end CriticalFK.P468

#print axioms CriticalFK.P468.prefixTree_full
