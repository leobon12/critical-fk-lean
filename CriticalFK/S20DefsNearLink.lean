import CriticalFK.S21DefsTests

/-! Signed endpoint rows: the stored coordinates are h and -b, whereas an
endpoint row compares h or b. -/
namespace CriticalFK.S20

def endpointHeight (X : ℤ → Fin 2 → ℤ) (t : ℤ) (a : Fin 2) : ℤ :=
  if a = 0 then X t a else -X t a

/-- A real endpoint-height row and the two outward walls on the intervening
interval. Finite tolerance allows the bounded central oscillation. -/
def EndpointNearLink (X : ℤ → Fin 2 → ℤ) (t q : ℤ) (a b : Fin 2)
    (separation allowance : ℝ) : Prop :=
  separation < |(q : ℝ) - t| ∧
  |(endpointHeight X t a : ℝ) - endpointHeight X q b| ≤ allowance ∧
  ∀ u : ℤ, min t q ≤ u → u ≤ max t q →
    (endpointHeight X t a : ℝ) - allowance ≤ X u 0 ∧
    -(endpointHeight X t a : ℝ) - allowance ≤ X u 1

def crossingExample (t : ℤ) (a : Fin 2) : ℤ := if a = 0 then 10 + t else -t

example (X : ℤ → Fin 2 → ℤ) (t q : ℤ) (a b : Fin 2) (s w : ℝ) :
    S21.NearLink X t q a b s w ↔ EndpointNearLink X t q a b s w := Iff.rfl

example : EndpointNearLink crossingExample 0 10 0 1 5 0 := by
  norm_num [EndpointNearLink, endpointHeight, crossingExample]
  intro u hu hu'
  constructor
  · exact_mod_cast hu
  · have h : (u : ℝ) ≤ 10 := by exact_mod_cast hu'
    simpa using h

end CriticalFK.S20
