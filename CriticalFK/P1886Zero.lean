import CriticalFK.P1886First
import CriticalFK.P1804Start

/-! P1886: whether a consumer begins at the first step does not depend on the realization (`same_zero`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1886
open I01 S08 S03 P799 P873 P872 P1649 P1514
open P865 hiding reqs
open P866 (rim rimPos sgn Steady reqs pairValue AtBirth freshAt sourceAt rightAt moves)
open P1801 (Comm Ports adr mem_comm comm_eq Plain)
open P965 (rimLen sideLen)
open P1793 (sd)

variable {c : FiniteChartCode} {s t : BoundaryPort} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a a0 : S12.Address} {l : List S12.Address} {Z A : Prop}

theorem consumer_moves (hp : Ports s t) (hx : c.Realized x P m) {y} (hy : y ∈ Comm c s t x P m) {r} (hr : (reqs c)[t.1]? = some r) : moves r = true := by
  obtain ⟨_, _, _, _, _, _, _, h2, _⟩ := comm_data hp hx hy
  cases r with
  | central t u => rw [P1647.interface_eq x P hr] at h2; simp [MosaicPiece.inputs, P865.request_eq] at h2
  | fresh a => rw [P1647.interface_eq x P hr] at h2; simp [MosaicPiece.inputs, P865.request_eq] at h2
  | _ => rfl

theorem same_zero (hS : Steady c) {x' P' m'} (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {i r} (hr : (reqs c)[i]? = some r) (hm : moves r = true) :
    firstAt x P m (reqs c) i = 0 ↔ firstAt x' P' m' (reqs c) i = 0 := by
  have key : ∀ {x P m x' P' m'}, c.Realized x P m → c.Realized x' P' m' → firstAt x P m (reqs c) i = 0 → firstAt x' P' m' (reqs c) i = 0 := by
    intro x P m x' P' m' hx hx' h
    by_contra h'
    rw [P1804.first_eq] at h h'
    obtain ⟨i', r', h1, h2, h3, h4, -⟩ := hS.2 x' P' m' hx' i r hr hm 0 (Nat.pos_of_ne_zero h')
    have := (hS.1 _ _ _ _ _ _ hx hx').order i i' r r' hr h1 hm h2 h3.symm
    omega
  exact ⟨key hx hx', key hx' hx⟩

end CriticalFK.P1886
