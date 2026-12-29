import CriticalFK.P1939Central
import CriticalFK.P1939Inner
import CriticalFK.P1939Outer

/-! P1939: **`P1885.Gap8`**, from the three kinds of slices: of the central ring, inner side and outer side of a slice of a designated ring. -/
noncomputable section
open Filter
open scoped Classical
namespace CriticalFK.P1939
open I01 S08 P1885

/-- **The eighth piece.** -/
theorem Gap8_of : CriticalFK.P1885.Gap8 := by
  intro Ω _ p ω m c Z F s hs ho hsw
  obtain ⟨i, o, k⟩ := s
  obtain rfl : o = true := ho
  change ∀ᶠ j in atTop, Goal8 p ω m c (i, true, k) j
  have hk : k = 0 ∨ k = 1 := (P1801.port_shape hs).2
  obtain ⟨r, hi⟩ : ∃ r, (P865.reqs c)[i]? = some r := ⟨_, List.getElem?_eq_getElem (P1801.port_shape hs).1⟩
  have ring : P865.isRing r = true → ∀ᶠ j in atTop, Goal8 p ω m c (i, true, k) j := fun hr => by
    rcases hk with rfl | rfl
    · exact outer_case Z F hi hr hs
    · exact inner_case Z hi hr hs
  have none : (∀ j, c.Realized (p.finite j ω) (p.scale j) m → chartInterface (p.finite j ω) (p.scale j) c.key.requests m (i, true, k) = []) → ∀ᶠ j in atTop, Goal8 p ω m c (i, true, k) j :=
    fun h => Z.real.mono fun j hj => by
      have no : ∀ v w, ¬ Suc c (p.finite j ω) (p.scale j) m (i, true, k) v w := fun v w h1 => by
        unfold Suc Nxt at h1
        rw [h j hj] at h1
        split_ifs at h1 <;> obtain ⟨a, b, h2, -⟩ := h1 <;> cases h2
      exact ⟨fun v w h1 => (no v w h1).elim, fun v w h1 => (no v w h1).elim⟩
  cases r with
  | sweep n t u => exact (hsw ⟨n, t, u, hi⟩).elim
  | central a b => exact central_case Z hi hs
  | face a ε => exact ring rfl
  | chunk a ε t u => exact ring rfl
  | bridge a ε => exact none fun j _ => by rw [P1647.interface_eq _ _ hi]; unfold MosaicPiece.outputs; rw [P865.request_eq]; simp
  | fresh a => exact none fun j _ => by rw [P1647.interface_eq _ _ hi]; unfold MosaicPiece.outputs; rw [P865.request_eq]; simp
  | terminal a t => exact none fun j _ => by rw [P1647.interface_eq _ _ hi]; unfold MosaicPiece.outputs; rw [P865.request_eq]; simp

end CriticalFK.P1939
#print axioms CriticalFK.P1939.Gap8_of
