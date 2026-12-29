import CriticalFK.P1815Shown

/-! P1815, part 11: **`moved`**: if two samples are alike, the pool of the shell for the first one IS the pool of the prototype for the second one (`pool_moved`). -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P1815
open P1759 (Spot Base level Apart isPresent)
open K13 (Data)
open S11 S15 P557 P1602

theorem no_src {R : Reader} {a : Spot} {b : Base} {k m : ℕ} (h : ¬∃ n, R.Act a k m b n) : R.cls a b (.inl (k,m)) = .none := ite_eq_right h
theorem no_tgt {R : Reader} {a : Spot} {b : Base} {k m : ℕ} (h : ¬∃ n, R.Act a k m b n) : R.cls a b (.inr (.inl (k,m))) = .none := ite_eq_right h

/-! ### Lists -/

theorem list_code (w : P1868.Full) (n : ℕ) (V : Window) : sub pole (onSphere V) (code ((pts w.2.1.1 (w.2.1.2,w.2.2)).1 n).2) = fun k => P1990.enc pole (P598.localTarget w.2.1 n V k) :=
  funext fun k => sub_code pole _ k

theorem lists_moved {c : GridCode} {x x' : ℕ → Pl} (h : sub pole (onSphere (shellWindow c)) (code x) = push (sph c) (sub pole (onSphere protoWindow) (code x')))
    {D D' : Set Pl} (hD : D ⊆ onSphere (shellWindow c)) (hD' : D' ⊆ onSphere protoWindow) (e : ⇑(sph c) ⁻¹' D = D') :
    sub pole D (code x) = push (sph c) (sub pole D' (code x')) := by
  rw [← sub_sub pole hD, h, sub_push pole (sph c) rfl, e, sub_sub pole hD']

theorem list_moved {c : GridCode} {w w' : P1868.Full} {n m : ℕ} (h : ∀ k, (P598.localTarget w'.2.1 m protoWindow k).map (shellSphere c) = P598.localTarget w.2.1 n (shellWindow c) k) :
    sub pole (onSphere (shellWindow c)) (code ((pts w.2.1.1 (w.2.1.2,w.2.2)).1 n).2) = push (sph c) (sub pole (onSphere protoWindow) (code ((pts w'.2.1.1 (w'.2.1.2,w'.2.2)).1 m).2)) := by
  rw [list_code, list_code]
  funext k
  unfold push
  dsimp only
  rw [← h k]
  cases P598.localTarget w'.2.1 m protoWindow k <;> rfl

theorem lev_win (a : Spot) (k : ℕ) : lev a k ⊆ onSphere a.win := image_mono (level_sub a k)
theorem prev_win (a : Spot) (k : ℕ) : prev (lev a) k ⊆ onSphere a.win := by
  cases k with
  | zero => exact empty_subset _
  | succ k => exact lev_win a k

theorem sph_lev' (c : GridCode) (k : ℕ) : ⇑(sph c) ⁻¹' lev (.shell c) k = lev .proto k := ext fun x => mem_shell c k x
theorem sph_prev' (c : GridCode) (k : ℕ) : ⇑(sph c) ⁻¹' prev (lev (.shell c)) k = prev (lev .proto) k := by
  cases k with
  | zero => rfl
  | succ k => exact sph_lev' c k

/-! ### The comparison -/

section Moved
variable {R : Reader} {N : Spot → ℕ → Base → ℕ → ℕ} {c : GridCode} {i : ℕ} {r : ℝ≥0} {w w' : P1868.Full}
variable (F : Fits R N (.shell c) w.2.1.1) (F' : Fits R N .proto w'.2.1.1) (hr : 0 < r)
variable (hM : P1759.CallersMatch c r (fun n m => ∀ k, N (.shell c) k w.2.1.1 n = N .proto k w'.2.1.1 m) w.2.1.1 w'.2.1.1) (hA : P1868.SliceAlike c i w w')
include F F' hr hM hA

theorem ratio_of {n m : ℕ} (hn : isPresent w.2.1.1 n) (hm : isPresent w'.2.1.1 m) (h : MovedCaller c (P1759.callerOf w.2.1.1 n) (P1759.callerOf w'.2.1.1 m)) (k : ℕ) :
    Ratio c k (len w.2.1.1 n) (len w'.2.1.1 m) := ⟨r,hr,(hM.2.2 n m hn hm h).2 k⟩

theorem act_moved {k m n n' : ℕ} (h : MovedCaller c (P1759.callerOf w.2.1.1 n) (P1759.callerOf w'.2.1.1 n')) (hn : isPresent w.2.1.1 n) (hn' : isPresent w'.2.1.1 n') :
    R.Act (.shell c) k m w.2.1.1 n ↔ R.Act .proto k m w'.2.1.1 n' := by
  rw [F.act_iff, F'.act_iff, (hM.2.2 n n' hn hn' h).1 k, (ratio_zero (ratio_of F F' hr hM hA hn hn' h k)).ne]
  exact ⟨fun h => ⟨hn',h.2⟩,fun h => ⟨hn,h.2⟩⟩

/-- Both sides have a caller for this name, and they correspond; or none of them has one. -/
theorem act_pair (k m : ℕ) : (∃ n n', R.Act (.shell c) k m w.2.1.1 n ∧ R.Act .proto k m w'.2.1.1 n' ∧ isPresent w.2.1.1 n ∧ isPresent w'.2.1.1 n' ∧
      MovedCaller c (P1759.callerOf w.2.1.1 n) (P1759.callerOf w'.2.1.1 n')) ∨
    ((¬∃ n, R.Act (.shell c) k m w.2.1.1 n) ∧ ¬∃ n, R.Act .proto k m w'.2.1.1 n) := by
  by_cases h : ∃ n, R.Act (.shell c) k m w.2.1.1 n
  · obtain ⟨n,hn⟩ := h
    have h1 := (F.act_iff.1 hn).1
    obtain ⟨n',h2,h3⟩ := hM.1 n h1
    exact .inl ⟨n,n',hn,(act_moved F F' hr hM hA h3 h1 h2).1 hn,h1,h2,h3⟩
  · refine .inr ⟨h,?_⟩
    rintro ⟨n',hn'⟩
    have h1 := (F'.act_iff.1 hn').1
    obtain ⟨n,h2,h3⟩ := hM.2.1 n' h1
    exact h ⟨n,(act_moved F F' hr hM hA h3 h2 h1).2 hn'⟩

theorem seed_moved (j : J₀) : R.seed (.shell c) w.2.1.1 (pts w.2.1.1 (w.2.1.2,w.2.2)) j = R.seed .proto w'.2.1.1 (pts w'.2.1.1 (w'.2.1.2,w'.2.2)) j := by
  have A' : P1868.SliceAlike c i w w' := hA
  obtain ⟨⟨⟨-,-,h1⟩,h2⟩,h3⟩ := hA
  unfold Reader.seed
  rcases j with ⟨k,m⟩ | ⟨k,m⟩ | k
  · rcases act_pair F F' hr hM A' k m with ⟨n,n',a1,a2,a3,a4,a5⟩ | ⟨a1,a2⟩
    · rw [F.src a1, F'.src a2]
      refine plaw_moved (ratio_of F F' hr hM A' a3 a4 a5 k) fun h => (h1 n n' a3 a4 a5).1 ?_
      exact h.imp (fun h => lev_win .proto k h) fun h => lev_win (.shell c) k h
    · rw [no_src a1, no_src a2]; rfl
  · rcases act_pair F F' hr hM A' k m with ⟨n,n',a1,a2,a3,a4,a5⟩ | ⟨a1,a2⟩
    · rw [F.tgt a1, F'.tgt a2]
      have hl := list_moved (c := c) (w := w) (w' := w') (h1 n n' a3 a4 a5).2
      exact tlaw_moved (ratio_of F F' hr hM A' a3 a4 a5 k) (lists_moved hl (lev_win (.shell c) k) (lev_win .proto k) (sph_lev' c k))
        (lists_moved hl (prev_win (.shell c) k) (prev_win .proto k) (sph_prev' c k))
    · rw [no_tgt a1, no_tgt a2]; rfl
  · have m : MovedCaller c (P1759.callerOf w.2.1.1 (R.rt w.2.1.1)) (P1759.callerOf w'.2.1.1 (R.rt w'.2.1.1)) := by rw [F.rt, F'.rt]; exact h3
    have q := ratio_of F F' hr hM A' F.root F'.root m k
    unfold Reader.cls
    dsimp only
    by_cases h : len w'.2.1.1 (R.rt w'.2.1.1) (lev .proto k) = 0
    · rw [ite_eq_right (not_not.2 h), ite_eq_right (not_not.2 ((ratio_zero q).2 h))]; rfl
    · rw [ite_eq_left h, ite_eq_left fun h' => h ((ratio_zero q).1 h')]
      exact plaw_moved q fun h => h2 (h.imp (fun h => lev_win .proto k h) fun h => lev_win (.shell c) k h)

/-- **`moved`**: the pools have the same law. -/
theorem pool_moved : R.pool (.shell c) w = R.pool .proto w' := by
  rw [Reader.pool_apply, Reader.pool_apply, Reader.poolK_apply, Reader.poolK_apply]
  congr 1
  have e : (fun j => R.seed (.shell c) (partsOf w).1 (pts (partsOf w).1 (partsOf w).2) j) = fun j => R.seed .proto (partsOf w').1 (pts (partsOf w').1 (partsOf w').2) j :=
    funext (seed_moved F F' hr hM hA)
  simp only [e]
end Moved

end CriticalFK.P1815
#print axioms CriticalFK.P1815.pool_moved
