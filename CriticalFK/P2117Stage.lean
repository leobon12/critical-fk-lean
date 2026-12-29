import CriticalFK.P2117Lists
import CriticalFK.P2113Stage
import CriticalFK.P1648Source

/-! P2117: the interfaces of slices at one stage, with the numbers `Stage.slice` of `P2069`: central ring (`central_fin`), outer side (`outer_fin`) and inner side (`inner_fin`) of a designated ring. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2117
open I01 S08 P965 P872 P1514 P1649 P1995
open P2069 (Stage)
open P865 (isRing)
open P2113 (Adms piece_eq des jump_data)

variable {S : Stage} {i : ℕ} {r : MosaicRequest}

/-- The labels which the piece i creates at its interface k. -/
def made (S : Stage) (i k : ℕ) : List (ℕ × ℕ) := chartInterface S.x S.P S.h S.m (i,true,k)
/-- They have the numbers d. -/
def Num (S : Stage) (i k v : ℕ) (d : ℤ) : Prop := ∃ d' : ℕ, (d' : ℤ) = d ∧ (v,d') ∈ made S i k

/-- The ends of a slice of a designated ring. -/
theorem ring_slice (hA : Adms S) (hi : S.req i = some r) (hr : isRing r = true) {z e s runs} (hj : P965.jumpAt S.x S.P S.h S.m r.address i z e) (hs : e.step = .face s runs) (b : Bool) :
    S.slice i b = ⌊(runs.length : ℝ) * (if b then (cuts S.m r).2 else (cuts S.m r).1)⌋₊ := by
  cases r with
  | chunk n ε a c =>
    have := P2113.slice_eq hA hi rfl (fun _ _ => by simp) b
    simp only [P1681.ringNum, P1681.ringLen_chunk hi hj hs, Bool.false_eq_true, ite_false, Nat.cast_inj] at this
    rw [this]; cases b <;> rfl
  | face n ε =>
    rw [P2113.face_slice hA hi hj hs b]; cases b <;> simp [cuts]
  | _ => cases hr

theorem rim_card {x : PalmSample} {n : S12.Address} {c} (hc : mosaicCaller x n = some c) {R : ℕ} (h : (rimLen x n : ℤ) = R) : c.disk.boundary.length = R := by
  have : rimLen x n = c.disk.boundary.length := by simp [rimLen, hc]
  rw [this] at h; exact_mod_cast h

/-- **The central ring.** -/
theorem central_fin {a b : MosaicTime} (hA : Adms S) (hi : S.req i = some (.central a b)) {pair c c'} (hp : embeddedCut (markedLoop S.x) = some pair) (h1 : mosaicCaller S.x [] = some c) (h2 : c.disk = pair.1)
    (h3 : mosaicCaller S.x [0] = some c') (h4 : c'.disk = pair.2) (hb : rimLen S.x [] = palmBlue S.x) (hd : rimLen S.x [0] = palmRed S.x) (ht : innerBefore (centralPanel S.x) (palmBlue S.x) = palmRed S.x) :
    S.slice i true ≤ rimLen S.x [] ∧ innerBefore (centralPanel S.x) (S.slice i true) ≤ rimLen S.x [0] ∧
    (∀ v d, Num S i 0 v d ↔ ∃ p : ℕ, Rim S.x [] p v ∧ (S.slice i false : ℤ) ≤ p ∧ (p : ℤ) < S.slice i true ∧ d = p - S.slice i false) ∧
    (∀ v d, Num S i 1 v d ↔ ∃ p : ℕ, Rim S.x [0] p v ∧ ((1 ≤ p ∧ (rimLen S.x [0] : ℤ) - innerBefore (centralPanel S.x) (S.slice i true) < p ∧ (p : ℤ) ≤ rimLen S.x [0] - innerBefore (centralPanel S.x) (S.slice i false) ∧
      d = rimLen S.x [0] - innerBefore (centralPanel S.x) (S.slice i false) - p) ∨ (p = 0 ∧ (innerBefore (centralPanel S.x) (S.slice i false) : ℤ) = 0 ∧ (0 : ℤ) < innerBefore (centralPanel S.x) (S.slice i true) ∧ d = 0))) ∧
    ∀ k, made S i (k + 2) = [] := by
  have hv := hA.2.1 _ (P1311.piece_mem hi)
  obtain ⟨k1, k2, k3, k4, k5⟩ := P1648.central_read hi hv hp
  have e : ∀ b', S.slice i b' = ⌊(palmBlue S.x : ℝ) * mosaicTime S.m (if b' then b else a)⌋₊ := fun b' => by
    unfold Stage.slice; rw [piece_eq hi]; cases b' <;> rfl
  have e1 := e false; have e2 := e true
  simp only [Bool.false_eq_true, ite_false, ite_true] at e1 e2
  rw [← e1, ← e2] at k3 k4
  rw [← e2] at k2
  have m1 := P1648.inner_mono (centralPanel S.x) k2
  rw [ht] at m1
  have l1 := rim_card h1 hb
  have l2 := rim_card h3 hd
  have b1 : pair.1.boundary = c.disk.boundary := (congrArg EmbeddedDisk.boundary h2).symm
  have b2 : pair.2.boundary = c'.disk.boundary := (congrArg EmbeddedDisk.boundary h4).symm
  rw [hb, hd]
  refine ⟨by exact_mod_cast k2, by exact_mod_cast m1, fun v d => ?_, fun v d => ?_, k5⟩
  · unfold Num made
    rw [k3, b1]
    simp only [straight_rel h1 (l1 ▸ k2)]
    constructor
    · rintro ⟨d', rfl, p, q1, q2, q3, q4⟩; exact ⟨p, q1, by exact_mod_cast q2, by exact_mod_cast q3, q4⟩
    · rintro ⟨p, q1, q2, q3, rfl⟩
      exact ⟨p - S.slice i false, by omega, p, q1, by omega, by omega, by omega⟩
  · unfold Num made
    rw [k4, b2]
    simp only [turned_rel h3 l2 m1]
    constructor
    · rintro ⟨d', rfl, p, q1, q⟩; exact ⟨p, q1, by omega⟩
    · rintro ⟨p, q1, q⟩
      exact ⟨d.toNat, by omega, p, q1, by omega⟩

/-- **The outer side of a designated ring**, l the step after the jump. -/
theorem outer_fin (hA : Adms S) (hi : S.req i = some r) (hr : isRing r = true) {c} (hc : mosaicCaller S.x r.address = some c) (h0 : 0 < (mosaicTrace S.x r.address).length) {z e s runs}
    (hz : P965.jumpAt S.x S.P S.h S.m r.address i z e) (hs : e.step = .face s runs) (h2 : 3 ≤ runs.length) (hpe : IsPeelEvent S.x.2.1 z e) {l : ℕ} (hl : mosaicState S.x r.address l = some e.after) :
    S.slice i false ≤ S.slice i true ∧ S.slice i true ≤ runs.length ∧ sideLen S.x r.address l s + 2 = (z.frame.sideList s).length + runs.length ∧
    (∀ v d, Num S i 0 v d ↔ ∃ y : ℤ, 0 ≤ y ∧ Dep S.x r.address l s y v ∧
      if s = .left then (S.slice i false : ℤ) ≤ y + 1 ∧ y + 1 < S.slice i true ∧ d = y + 1 - S.slice i false else (S.slice i false : ℤ) ≤ y ∧ y < S.slice i true ∧ y + (z.frame.sideList s).length ≤ sideLen S.x r.address l s ∧
        d = S.slice i true - 1 - y) ∧
    ∀ v d, Num S i 0 v d → v ∈ e.after.disk.boundary ∧ v ∉ z.disk.boundary := by
  have hv := hA.2.1 _ (P1311.piece_mem hi)
  have e1 := ring_slice hA hi hr hz hs false
  have e2 := ring_slice hA hi hr hz hs true
  simp only [Bool.false_eq_true, ite_false, ite_true] at e1 e2
  obtain ⟨k1, k2, k3, k4, k5⟩ := outer_rel hi hr hv hc h0 hz hs h2 (P1647.valid_state hc h0 hl) hpe hl e1 e2
  refine ⟨k1, k2, k3, fun v d => ?_, fun v d ⟨d', _, h⟩ => k5 v d' h⟩
  unfold Num made
  simp only [k4]
  constructor
  · rintro ⟨d', rfl, y, q1, q2, q3⟩
    refine ⟨y, q1, q2, ?_⟩
    split_ifs at q3 ⊢ <;> omega
  · rintro ⟨y, q1, q2, q3⟩
    refine ⟨d.toNat, ?_, y, q1, q2, ?_⟩ <;> split_ifs at q3 ⊢ <;> omega

/-- Begin (false) and end (true) of the backwards arc on the rim of the disk inside. -/
def cutIn (S : Stage) (i : ℕ) (z : PeelState (ST1.representative S.x.2.1.1.1)) (e : PeelEvent (ST1.representative S.x.2.1.1.1)) (s : F14.Side) (runs : List ℕ) (b : Bool) : ℤ :=
  if s = .left then innerBefore (facePanel S.x.2.1 z e) (S.slice i b) else runs.sum - innerBefore (facePanel S.x.2.1 z e) (S.slice i !b)

/-- **The inner side of a designated ring.** -/
theorem inner_fin (hA : Adms S) (hi : S.req i = some r) (hr : isRing r = true) {a' : S12.Address} {z e s runs} (hz : P965.BornAt S.x S.P S.h S.m r.address a' i z e) (hs : e.step = .face s runs) (h2 : 3 ≤ runs.length) :
    (rimLen S.x a' : ℤ) = runs.sum ∧ 0 ≤ cutIn S i z e s runs false ∧ cutIn S i z e s runs true ≤ rimLen S.x a' ∧
    (∀ v d, Num S i 1 v d ↔ ∃ p : ℕ, Rim S.x a' p v ∧ ((1 ≤ p ∧ (rimLen S.x a' : ℤ) - cutIn S i z e s runs true < p ∧ (p : ℤ) ≤ rimLen S.x a' - cutIn S i z e s runs false ∧
      d = rimLen S.x a' - cutIn S i z e s runs false - p) ∨ (p = 0 ∧ cutIn S i z e s runs false = 0 ∧ 0 < cutIn S i z e s runs true ∧ d = 0))) ∧
    ∀ k, made S i (k + 2) = [] := by
  have hv := hA.2.1 _ (P1311.piece_mem hi)
  obtain ⟨hz, c, hc, hc'⟩ := hz
  obtain ⟨z', e', s', runs', k1, -, k3, k4, k5, -, k7, k8⟩ := P1648.face_read hi hr hv
  cases hz.1.symm.trans k1.1; cases hz.2.symm.trans k1.2; cases hs.symm.trans k3
  have e1 := ring_slice hA hi hr hz hs false
  have e2 := ring_slice hA hi hr hz hs true
  simp only [Bool.false_eq_true, ite_false, ite_true] at e1 e2
  rw [← e1, ← e2] at k4 k7
  rw [← e2] at k5
  obtain ⟨q1, -, q2⟩ := (P1645.step_lengths hz.1 hz.2).2 s runs hs
  have q3 : (rimLen S.x a' : ℤ) = runs.sum := by rw [P1645.rimLen_eq hc', P505.detachedCaller_disk, q1]
  have q4 : innerBefore (facePanel S.x.2.1 z e) runs.length = runs.sum := P1645.face_total hs q2 (by omega)
  have m1 := P1648.inner_mono (facePanel S.x.2.1 z e) k5
  have m2 := P1648.inner_mono (facePanel S.x.2.1 z e) k4.le
  rw [q4] at m1
  -- the two ends as natural numbers
  obtain ⟨lo, hi', f1, f2, f3, f4⟩ : ∃ lo hi' : ℕ, (lo : ℤ) = cutIn S i z e s runs false ∧ (hi' : ℤ) = cutIn S i z e s runs true ∧ hi' ≤ runs.sum ∧
      made S i 1 = (arc e.child.boundary (fun r => (runs.sum - r) % runs.sum) lo hi').zipIdx := by
    refine ⟨_, _, ?_, ?_, ?_, k7⟩
    · cases s <;> simp [cutIn, -Nat.cast_list_sum] <;> omega
    · cases s <;> simp [cutIn, -Nat.cast_list_sum] <;> omega
    · cases s <;> simp <;> omega
  refine ⟨q3, by omega, by omega, fun v d => ?_, k8⟩
  have hd : (detachedCaller S.x.2.1 c e).disk = e.child := P505.detachedCaller_disk ..
  have l2 := rim_card hc' q3
  unfold Num
  rw [f4, ← hd, ← f1, ← f2, q3]
  simp only [turned_rel hc' l2 f3]
  constructor
  · rintro ⟨d', rfl, p, q1, q⟩; exact ⟨p, q1, by omega⟩
  · rintro ⟨p, q1, q⟩
    exact ⟨d.toNat, by omega, p, q1, by omega⟩

end CriticalFK.P2117
#print axioms CriticalFK.P2117.central_fin
#print axioms CriticalFK.P2117.outer_fin
#print axioms CriticalFK.P2117.inner_fin
