import CriticalFK.P2069Plan
import CriticalFK.P2112Reuse
import CriticalFK.P1983Main

/-! P2112: why `P1995.Exact` has the clause `free`. In a mosaic the polygon of a slice of a ring is its NUMBER in the list, the polygon of a terminal is the code of its ADDRESS, and `NoTerminalReuse` forbids that a
later instruction has the polygon of a terminal. The two charts have different addresses, so this clause does not pass from x to y. `Free` is the missing clause: a property of the list h' alone. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2112
open I01 P1995 P2069
open P1752 (isCut)

/-- The list of y is free. -/
def FreeList : Rel := fun _ Y => ∀ᶠ j in atTop, Free (mosaicRequests (Y j).h)

/-- `P2069.Gap3` with `Free` as a premise, for any text of `P1995.Exact`. -/
def Gap3New : Prop := Near ((Clock ⊗ Walk) ⊗ FreeList) Adm

/-! ### `SameForm` does not keep the clause -/

/-- A terminal of a child of the blue root, and n slices of the central ring behind it. -/
def sample (s n : ℕ) : MosaicRequests := .terminal [s+1] .start :: List.replicate n (.central .start .stop)

theorem sample_get {s n i : ℕ} {r : MosaicRequest} (h : (sample s n)[i]? = some r) : (i = 0 ∧ r = .terminal [s+1] .start) ∨ (0 < i ∧ i ≤ n ∧ r = .central .start .stop) := by
  cases i with
  | zero => left; simp only [sample, List.getElem?_cons_zero, Option.some.injEq] at h; exact ⟨rfl,h.symm⟩
  | succ i =>
    right
    simp only [sample, List.getElem?_cons_succ, List.getElem?_replicate] at h
    split_ifs at h with hi
    exact ⟨by omega,by omega,(Option.some.inj h).symm⟩

/-- **Two lists of the same form, one is free and the other is not.** s and s' are any two names of the same colour, with codes in this order. So no property of the list of x which `Exact`, `Clock`, `Walk` carry over gives the clause for y. -/
theorem free_lost (s s' : ℕ) (hc : addressBlue [s+1] = addressBlue [s'+1]) (hlt : Encodable.encode [s+1] < Encodable.encode [s'+1]) :
    SameForm (sample s' (Encodable.encode [s+1])) (sample s (Encodable.encode [s+1])) ∧ Free (sample s' (Encodable.encode [s+1])) ∧ ¬ Free (sample s (Encodable.encode [s+1])) := by
  have h0 : 0 < Encodable.encode [s+1] := by rw [Encodable.encode_list_cons]; exact Nat.succ_pos _
  generalize hn : Encodable.encode [s+1] = n at hlt h0 ⊢
  refine ⟨⟨by simp [sample],?_,?_⟩,?_,?_⟩
  · intro i r r' h h'
    rcases sample_get h with ⟨rfl,rfl⟩ | ⟨h1,-,rfl⟩ <;> rcases sample_get h' with ⟨h2,rfl⟩ | ⟨h2,-,rfl⟩ <;> first | omega | skip
    · exact ⟨trivial,hc,rfl⟩
    · exact ⟨⟨trivial,trivial⟩,rfl,rfl⟩
  · intro i j r t r' t' h1 h2 h3 h4 k hk l hl
    rcases sample_get h1 with ⟨rfl,rfl⟩ | ⟨e1,-,rfl⟩ <;> rcases sample_get h3 with ⟨e3,rfl⟩ | ⟨e3,-,rfl⟩ <;> (first | omega | skip) <;>
      rcases sample_get h2 with ⟨rfl,rfl⟩ | ⟨e2,-,rfl⟩ <;> rcases sample_get h4 with ⟨e4,rfl⟩ | ⟨e4,-,rfl⟩ <;> (first | omega | skip) <;>
      simp only [MosaicRequest.address, List.length_cons, List.length_nil] at hk hl ⊢ <;>
      (rcases k with _ | _ | k <;> rcases l with _ | _ | l <;> first | omega | simp)
  · intro i j a t r h1 h2 hr hij
    rcases sample_get h1 with ⟨rfl,e⟩ | ⟨-,-,e⟩
    · cases e
      rcases sample_get h2 with ⟨rfl,-⟩ | ⟨-,h,-⟩ <;> omega
    · cases e
  · intro H
    refine H 0 n [s+1] .start (.central .start .stop) rfl ?_ rfl h0 hn
    obtain ⟨k,rfl⟩ : ∃ k, n = k + 1 := ⟨n-1,by omega⟩
    simp [sample]

end CriticalFK.P2112
#print axioms CriticalFK.P2112.free_of
#print axioms CriticalFK.P2112.free_lost
