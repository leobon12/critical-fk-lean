import CriticalFK.P1923Defs
import CriticalFK.P1960Read

/-! P1959: two designated jumps at one step are slices of one ring (two bridges are excluded by `P1923.Apart`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1959
open I01 P1923

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- A whole face takes its whole ring. -/
theorem face_all (hx : c.Realized x P m) {i : ℕ} {a : S12.Address} {ε : ℚ} (hi : (P1752.reqs c)[i]? = some (.face a ε))
    {e side runs} (he : (mosaicTrace x a)[(P1752.pieceOf c x P m i (.face a ε)).first]? = some e) (hs : e.step = .face side runs) :
    (P1752.pieceOf c x P m i (.face a ε)).outerStart = 0 ∧ (P1752.pieceOf c x P m i (.face a ε)).outerStop = runs.length := by
  obtain ⟨e', h1, -, h2, -⟩ := P1960.jump_get hx hi rfl
  obtain rfl : e = e' := Option.some.inj (he.symm.trans h2)
  rcases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with _ | ⟨n, e1⟩
  · simp [readMosaicPiece, MosaicRequest.address, hj] at h1
  · simp [readMosaicPiece, MosaicRequest.address, hj] at h1 ⊢
    rw [h1, hs]

/-- Two designated jumps at one step are the same request or slices of one ring. -/
theorem coincide (hx : c.Realized x P m) (hA : Apart c P m x) {i j : ℕ} {r s : MosaicRequest}
    (hi : (P1752.reqs c)[i]? = some r) (hj : (P1752.reqs c)[j]? = some s) (hr : r.isJump = true) (hs : s.isJump = true)
    (ha : r.address = s.address) (hf : (P1752.pieceOf c x P m i r).first = (P1752.pieceOf c x P m j s).first) (hij : i ≠ j) :
    P1752.isCut r = true ∧ P1752.isCut s = true ∧ P1752.ringId c x P m i r = P1752.ringId c x P m j s := by
  have A := (P865.adm_of hx.1).toFine
  obtain ⟨e, -, -, h1, h2⟩ := P1960.jump_get hx hi hr
  obtain ⟨e', -, -, h1', h2'⟩ := P1960.jump_get hx hj hs
  obtain rfl : e = e' := Option.some.inj (h1.symm.trans (by rw [ha, hf]; exact h1'))
  have hu : isUp r = isUp s := by
    cases h : isUp r <;> cases h' : isUp s <;> simp only [h, h', ite_true, Bool.false_eq_true, ite_false] at h2 h2' ⊢ <;>
      obtain ⟨_, _, h2⟩ := h2 <;> obtain ⟨_, _, h2'⟩ := h2' <;> rw [h2] at h2' <;> cases h2'
  by_cases hb : isUp r = true
  · have ring : ∀ q : MosaicRequest, q.isJump = true → isUp q = true → P865.isRing q = true := by
      intro q; cases q <;> simp [MosaicRequest.isJump, isUp, P865.isRing]
    have hr' := ring r hr hb
    have hs' := ring s hs (hu ▸ hb)
    have hd := (P865.compete A hi hr' hj ha.symm (Ne.symm hij)).2.2 hs' hf.symm
    obtain ⟨_, e1, _, side, runs, -, k1, -, -, -, k2, k3, k4, -⟩ := P865.ring_read hr' (A.valid i r hi)
    obtain ⟨_, e2, _, side', runs', -, k1', -, -, -, k2', k3', k4', -⟩ := P865.ring_read hs' (A.valid j s hj)
    obtain rfl : e = e1 := Option.some.inj (h1.symm.trans k1)
    obtain rfl : e = e2 := Option.some.inj (h1'.symm.trans k1')
    rw [k2] at k2'
    cases k2'
    have full : ∀ {A B C D n : ℕ}, A = 0 → B = n → C < D → D ≤ n → ¬ (B ≤ C ∨ D ≤ A) := by omega
    have full' : ∀ {A B C D n : ℕ}, C = 0 → D = n → A < B → B ≤ n → ¬ (B ≤ C ∨ D ≤ A) := by omega
    cases r with
    | face a ε =>
      obtain ⟨f1, f2⟩ := face_all hx hi h1 k2
      exact absurd hd (full f1 f2 k3' k4')
    | chunk a ε t u =>
      cases s with
      | face a' ε' =>
        obtain ⟨f1, f2⟩ := face_all hx hj h1' k2
        exact absurd hd (full' f1 f2 k3 k4)
      | chunk a' ε' t' u' =>
        obtain rfl : a = a' := ha
        exact ⟨rfl, rfl, by simp only [P1752.ringId]; rw [hf]⟩
      | _ => cases hs'
    | _ => cases hr'
  · have hb' : isUp s ≠ true := hu ▸ hb
    cases r with
    | bridge a ε =>
      cases s with
      | bridge a' ε' =>
        obtain rfl : a = a' := ha
        exact absurd hf (hA i j a ε ε' hi hj hij)
      | _ => exact absurd rfl hb'
    | _ => exact absurd rfl hb

end CriticalFK.P1959
