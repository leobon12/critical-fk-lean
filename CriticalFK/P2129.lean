import CriticalFK.P2129Ports
import CriticalFK.P2129Touch

/-! P2129: **rims and slots of one scene** (`Gap3R_of`), the text of `P2051.Gap3` with the repaired clause `openSlot`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2129
open I01 P1856 P2051

variable {S : Scene}

theorem facts_of (hF : S.Fit) : Facts S (8 * many S.data.1 + 2) where
  pieces := fun a t h => by have := flag_lt h; omega
  consumers := fun k y n v h => by have := slot_lt h; omega
  portOne := fun k y p v v' h h' => (rim_listed hF k y).one h h'
  portInj := fun k y p p' v h h' => (rim_listed hF k y).inj h h'
  slotOne := slot_one hF
  slotDown := fun k y n m v h hm => slot_down hF k y n m v h hm
  slotBase := slot_base hF
  fibre := fun t => (fibre_le hF t).trans (by exact_mod_cast Nat.le_add_left 2 _)
  meet := by obtain ⟨E, h1, h2⟩ := meet_of hF; exact ⟨E, h1.trans (by exact_mod_cast Nat.le_add_right _ 2), h2⟩
  beyond := beyond hF
  touch := touch_of hF

theorem held_of (hF : S.Fit) : HeldR S where
  apart := held_apart hF
  seen := fun _ hZ _ ht => P2045.seen hF hZ ht
  openSlot := held_open hF
  rim := rim_of hF

/-- **`P2051.Gap3` with the repaired clause `openSlot`.** -/
theorem Gap3R_of : Gap3R := fun _ => ⟨fun n => 8 * many n + 2, fun _ hF _ => ⟨facts_of hF, held_of hF⟩⟩
end CriticalFK.P2129
#print axioms CriticalFK.P2129.Gap3R_of
