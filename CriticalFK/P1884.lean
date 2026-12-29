import CriticalFK.P1884Birth
import CriticalFK.P1801Plan

/-! P1884: **`P1801.Gap2`**: two realizations of a stable code walk in step. Outside: induction on the address (`rims_of`: the two roots, then ring children and bridge
children). Inside: from the rim to the start (`start_sm`), from there through all operations (`ops_of`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1884
open I01 P866 P1801 P873

variable {c : FiniteChartCode}

theorem rims_of (hS : Steady c) (hN : P1629.Normal c) (hC : Cover c) : ∀ a, Known c a → ∀ A B : Smp c, RimS A B a := by
  refine P964.name_induction (C := fun a => Known c a → ∀ A B : Smp c, RimS A B a) ?_ ?_ ?_
  · exact fun hK A B => rim_blue hS hN hC hK A B
  · exact fun hK A B => rim_red hS hN hC hK A B
  · intro n b ih hK A B
    obtain ⟨r, h1, h2⟩ := id hK
    have hp : n <+: child n b := by unfold child; split_ifs with h <;> simp [h]
    exact rim_child hS hN hC hK (ih ⟨r, h1, hp.trans h2⟩) A B

/-- `Walk` for one code. -/
theorem walk_of (hN : P1629.Normal c) (hS : Steady c) (hO : ∀ x P m, c.Realized x P m → OnceAll c x P m) (hC : Cover c) : Walk c := by
  have hch := P1629.Normal.chains hN
  have st : ∀ (A B : Smp c) {i r n}, Work c A.x i r n → Sm A B n 0 0 := fun A B {i r n} h =>
    start_sm hS hch hC h (rims_of hS hN hC n (Work.known h) A B) (rims_of hS hN hC n (Work.known h) B A)
  refine ⟨fun x P m x' P' m' hx hx' i r n h => ?_, fun x P m x' P' m' hx hx' n h => ?_, fun x P m x' P' m' hx hx' a hK v v' tv hv => ?_⟩
  · let A : Smp c := ⟨x, P, m, hx, hO _ _ _ hx⟩
    let B : Smp c := ⟨x', P', m', hx', hO _ _ _ hx'⟩
    have h : Work c A.x i r n := h
    exact (ops_of (A := A) (B := B) hS hC (st A B h) (st B A (work_pass hS h B)) h).1
  · let A : Smp c := ⟨x, P, m, hx, hO _ _ _ hx⟩
    let B : Smp c := ⟨x', P', m', hx', hO _ _ _ hx'⟩
    rcases h with ⟨i, r, h⟩ | ⟨b, hK⟩
    · exact st A B h
    · have hoc : P865.Occurs (P865.reqs c) (child n b) := (P1800.known_cases hK).resolve_left (by unfold child; split_ifs <;> simp)
      have hon : P865.Occurs (P865.reqs c) n := hoc.up (Relation.ReflTransGen.single ⟨b, rfl⟩)
      obtain ⟨i, r, h, -⟩ := born_op hS hch hoc hon A
      exact st A B (h.work (x := A.x))
  · let A : Smp c := ⟨x, P, m, hx, hO _ _ _ hx⟩
    let B : Smp c := ⟨x', P', m', hx', hO _ _ _ hx'⟩
    exact rims_of hS hN hC a hK A B v v' tv hv

/-- **Two realizations walk in step.** -/
theorem Gap2_of : CriticalFK.P1801.Gap2 := fun _ _ _ _ _ => .of_forall fun _ => .of_forall fun _ _ _ hN hS hO hC => walk_of hN hS hO hC

end CriticalFK.P1884
#print axioms CriticalFK.P1884.Gap2_of
