import CriticalFK.P491TrackTurn

/-! Each outer vertex of a discovered ring is an explicit occurrence of the next frontier. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491.R
open S03 S08 S48 F14 I01

/-- The occurrence after a ring step at outer vertex `t < n`. -/
def outOcc (c : SideLengths) (n t : ℕ) : Side → Occurrence
  | .left => if t = 0 then ⟨.right,c.right⟩ else ⟨.left,c.left + n - 1 - t⟩
  | .right => if t + 1 = n then ⟨.left,c.left⟩ else ⟨.right,c.right + t⟩

lemma outOcc_spec {c c' : SideLengths} {side : Side} {runs : List ℕ} {q m : ℕ}
    (hc : lengthStep c (.face side runs) = some c') (hq : q + 2 = c.perimeter + runs.length)
    (hm : 1 ≤ m) (hm' : m ≤ runs.length) :
    (outOcc c runs.length (m-1) side).height ≤ c'.get (outOcc c runs.length (m-1) side).side ∧
    occSlot c' (outOcc c runs.length (m-1) side) < q ∧
    (occSlot c' (outOcc c runs.length (m-1) side) + newRoot q (.face side runs)) % q = (m-1) % q := by
  obtain ⟨L,R⟩ := c
  simp only [SideLengths.perimeter] at hq
  simp only [lengthStep] at hc
  split_ifs at hc with hlen
  obtain rfl := Option.some.inj hc
  refine ⟨?_,?_,?_⟩
  · cases side <;> simp only [outOcc,SideLengths.get,SideLengths.set] at hlen ⊢ <;>
      split_ifs <;> simp only <;> omega
  · cases side <;> simp only [outOcc,SideLengths.get,SideLengths.set] at hlen ⊢ <;>
      split_ifs <;> simp only [occSlot,SideLengths.perimeter] <;>
      first | omega | exact (Nat.mod_lt _ (by omega)).trans_le (by omega)
  · cases side <;> simp only [outOcc,SideLengths.get,SideLengths.set,newRoot] at hlen ⊢ <;>
      split_ifs with he <;> simp only [occSlot,SideLengths.perimeter]
    · rw [he,show L + runs.length - 2 + 2 + R = L + runs.length - 2 + R + 2 by omega,Nat.mod_self]
    · congr 1; omega
    · rw [Nat.add_mod_mod,show L + 1 - L + (runs.length + q - 2) = m - 1 + q by omega,Nat.add_mod_right]
    · rw [show L + (R + runs.length - 2) + 2 = q by omega,Nat.mod_add_mod,Nat.add_mod_mod,
        show L + 2 + (R + (m-1)) + (runs.length + q - 2) = m-1 + q + q by omega,
        Nat.add_mod_right,Nat.add_mod_right]

lemma outOcc_ge (c : SideLengths) {n k : ℕ} (h : k+1 ≤ n) (side : Side) :
    c.get (outOcc c n k side).side ≤ (outOcc c n k side).height := by
  cases side <;> simp only [outOcc] <;> split_ifs <;> simp only [SideLengths.get] <;> omega

lemma outer_vertex {D C E E₀ : Filling} {side : Side} {runs : List ℕ}
    {c c' : SideLengths} (hD : D.1 = c.perimeter)
    (hc : lengthStep c (.face side runs) = some c')
    (h0 : 0 < runs.length) (hC : C.1 = runs.sum)
    {r : DiskDart E.2 ≃ DiskDart E₀.2}
    (hr : IsReroot E E₀ (newRoot E₀.1 (.face side runs)) r)
    (hq : E₀.1 + 2 = D.1 + runs.length)
    {e : FaceDart C.2 E₀.2 (runWord side runs).length ≃ DiskDart D.2}
    (he : FJoin C.2 E₀.2 (runWord side runs) D e)
    {β : Type*} {s : DiskDart D.2 → β} (hs : Turn D s)
    (i : Fin (runWord side runs).length) :
    ∃ a : DiskDart E.2,
      boundaryDart E.2 (occSlot c' (outOcc c runs.length (ct (runWord side runs) true (i.val+1)-1) side)) = some a ∧
      s (e (.inr (i,true))) = s (e (.inl (.inl (.inr (r a))))) := by
  have hD2 : 2 ≤ D.1 := by rw [hD]; unfold SideLengths.perimeter; omega
  have H := run_RW C.2 E₀.2 side h0 hC (by omega)
  let m := ct (runWord side runs) true (i.val+1)
  have hm : 1 ≤ m := H.ct_pos (Nat.succ_pos i.val)
  have hm' : m ≤ runs.length := (ct_mono _ _ i.isLt).trans_eq (run_true side runs)
  have ho := outOcc_spec hc (hD ▸ hq) hm hm'
  have hp : 0 < E.1 := by have := hr.1; omega
  obtain ⟨a,ha⟩ := bd_exists E.2 hp (occSlot c' (outOcc c runs.length (m-1) side))
  refine ⟨a,ha,link_inv' (s ∘ e) H (face_turn he hs) i ?_⟩
  have hb := hr.2.2.2.2 _ (hr.1 ▸ ho.2.1)
  rw [ha,ho.2.2,P160.boundary_mod] at hb
  exact hb.symm

end CriticalFK.P491.R
