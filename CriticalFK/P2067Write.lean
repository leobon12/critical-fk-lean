import CriticalFK.P2067Sets

/-! P2067, the new marks. Every neutral mark of the list q cuts one axis at one place (`MarksSeparate`); so its place in y is well defined (`Place.unique`), and it gets a rational band around this place. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2067
open I01 P701 P1621 P1622 P598 P1998 P1995 P1996

/-- All what the transfer uses of the two trees and of the list q with the marks u. H: change of the fractions of the ring at an address. -/
structure Cast (m : ℕ) (v v' : SurfaceInput) (φ : S12.Address → S12.Address) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0) (q : MosaicRequests) (u : MosaicMarks) : Prop where
  fine : TreeFine v
  fine' : TreeFine v'
  partners : Partners m v v' φ θ
  below : Below m v q u
  shape : marksHaveShape q u

variable {m : ℕ} {v v' : SurfaceInput} {φ : S12.Address → S12.Address} {θ : S12.Address → ℝ≥0 ≃o ℝ≥0} {q : MosaicRequests} {u : MosaicMarks}

/-- Place in y of the cut at c on an axis of x. -/
def Place (v : SurfaceInput) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0) (H : S12.Address → ℝ → ℝ) (ax : ℕ × S12.Address × ℚ × ℕ) (c X : ℝ) : Prop :=
  (ax.1 = 0 ∧ ∃ b, ∃ s : ℝ≥0, TreeName v ax.2.1 b ∧ (s : ℝ) = c ∧ X = θ b s) ∨
  (ax.1 = 1 ∧ ∃ b n, TreeName v ax.2.1 b ∧ 0 < ax.2.2.1 ∧ Picks v b true ax.2.2.1 ax.2.2.2 n ∧ X = H (kid b n) c) ∨ (ax.1 = 2 ∧ X = H [] c)

theorem Place.unique (F : TreeFine v) {H ax c X X'} (h : Place v θ H ax c X) (h' : Place v θ H ax c X') : X = X' := by
  rcases h with ⟨e,b,s,h1,h2,rfl⟩ | ⟨e,b,n,h1,h2,h3,rfl⟩ | ⟨e,rfl⟩ <;> rcases h' with ⟨e',b',s',h1',h2',rfl⟩ | ⟨e',b',n',h1',h2',h3',rfl⟩ | ⟨e',rfl⟩ <;>
    first | (exfalso; omega) | skip
  · obtain rfl := name_unique F _ h1 h1'
    obtain rfl : s = s' := NNReal.coe_injective (h2.trans h2'.symm)
    rfl
  · obtain rfl := name_unique F _ h1 h1'
    obtain rfl := picks_unique F (by exact_mod_cast h2) h3 h3'
    rfl
  · rfl

/-- X is the place in y of the mark number k. -/
def MarkAt (v : SurfaceInput) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0) (H : S12.Address → ℝ → ℝ) (q : MosaicRequests) (u : MosaicMarks) (k : ℕ) (X : ℝ) : Prop :=
  ∃ (i : ℕ) (r : MosaicRequest) (lo hi : ℚ), q[i]? = some r ∧ MosaicTime.mark lo hi k ∈ r.times ∧ Place v θ H (markAxis (u.2[i]?.getD 0) r) (mosaicTime u (.mark lo hi k)) X

theorem MarkAt.unique (F : TreeFine v) (hs : marksHaveShape q u) {H k X X'} (h : MarkAt v θ H q u k X) (h' : MarkAt v θ H q u k X') : X = X' := by
  obtain ⟨i,r,lo,hi,h1,h2,h3⟩ := h
  obtain ⟨j,s,lo',hi',g1,g2,g3⟩ := h'
  obtain ⟨rfl,rfl,e⟩ := hs.2.2 i j r s h1 g1 lo hi lo' hi' k h2 g2
  rw [← e] at g3
  exact h3.unique F g3

/-- **Bands and marks** which put every mark at its place. -/
theorem new_marks (F : TreeFine v) (hs : marksHaveShape q u) (H : S12.Address → ℝ → ℝ) : ∃ (lo hi : ℕ → ℚ) (w : Seeds), (∀ key, w key ∈ Ioo (0 : ℝ) 1) ∧
    (∀ k l, (MosaicTime.mark (lo k) (hi k) k).Interior (w,l)) ∧ ∀ k X l, 0 < X → MarkAt v θ H q u k X → mosaicTime (w,l) (.mark (lo k) (hi k) k) = X := by
  have key : ∀ k, ∃ (lo hi : ℚ) (s : ℝ), 0 ≤ lo ∧ lo < hi ∧ s ∈ Ioo (0 : ℝ) 1 ∧ ∀ X, 0 < X → MarkAt v θ H q u k X → (lo : ℝ) + (hi - lo) * s = X := by
    intro k
    by_cases h : ∃ X, 0 < X ∧ MarkAt v θ H q u k X
    · obtain ⟨X,h0,hX⟩ := h
      obtain ⟨lo,l1,l2⟩ := exists_rat_btwn h0
      obtain ⟨hi,l3,-⟩ := exists_rat_btwn (lt_add_one X)
      have hd : (0 : ℝ) < hi - lo := by linarith
      refine ⟨lo,hi,(X - lo) / (hi - lo),by exact_mod_cast l1.le,by exact_mod_cast l2.trans l3,⟨div_pos (by linarith) hd,(div_lt_one hd).2 (by linarith)⟩,fun Y _ hY => ?_⟩
      rw [hY.unique F hs hX, mul_div_cancel₀ _ hd.ne']; ring
    · exact ⟨0,1,1 / 2,le_rfl,one_pos,⟨by norm_num,by norm_num⟩,fun X h0 hX => absurd ⟨X,h0,hX⟩ h⟩
  choose lo hi s h0 h1 h2 h3 using key
  refine ⟨lo,hi,fun key => if key.1 = 4 ∧ key.2.1 = [] then s key.2.2 else 1 / 2,fun key => ?_,fun k l => ?_,fun k X l hX h => ?_⟩
  · dsimp only
    split_ifs
    · exact h2 _
    · exact ⟨by norm_num,by norm_num⟩
  · have e1 : (lo k : ℝ) < hi k := by exact_mod_cast h1 k
    obtain ⟨e2,e3⟩ := h2 k
    refine ⟨by exact_mod_cast h0 k,h1 k,?_,?_⟩ <;> simp only [mosaicTime, and_self, ite_true] <;> nlinarith
  · simp only [mosaicTime, and_self, ite_true]
    exact h3 k X hX h

/-- A mark with new band. -/
def timeOf (lo hi : ℕ → ℚ) : MosaicTime → MosaicTime
  | .mark _ _ k => .mark (lo k) (hi k) k
  | .start => .start
  | .stop => .stop
  | .beforeJump i => .beforeJump i
  | .afterJump i => .afterJump i

/-- The new request: new address, new cutoff, new bands. -/
def requestOf (Ψ : S12.Address → S12.Address) (E : S12.Address → Bool → ℚ → ℕ → ℚ × ℕ) (lo hi : ℕ → ℚ) (rank : ℕ) : MosaicRequest → MosaicRequest
  | .fresh A => .fresh (Ψ A)
  | .sweep A t t' => .sweep (Ψ A) (timeOf lo hi t) (timeOf lo hi t')
  | .bridge A ε => .bridge (Ψ A) (E A false ε rank).1
  | .face A ε => .face (Ψ A) (E A true ε rank).1
  | .chunk A ε t t' => .chunk (Ψ A) (E A true ε rank).1 (timeOf lo hi t) (timeOf lo hi t')
  | .central t t' => .central (timeOf lo hi t) (timeOf lo hi t')
  | .terminal A t => .terminal (Ψ A) (timeOf lo hi t)

/-- The new rank. -/
def rankOf (E : S12.Address → Bool → ℚ → ℕ → ℚ × ℕ) (rank : ℕ) (r : MosaicRequest) : ℕ :=
  match jumpOf r with | some (face,ε) => (E r.address face ε rank).2 | none => 0

variable {Ψ : S12.Address → S12.Address} {E : S12.Address → Bool → ℚ → ℕ → ℚ × ℕ} {lo hi : ℕ → ℚ} {rank : ℕ}

theorem requestOf_address (hΨ : Ψ [] = []) (r : MosaicRequest) : (requestOf Ψ E lo hi rank r).address = Ψ r.address := by
  cases r <;> first | rfl | exact hΨ.symm

theorem requestOf_jump (r : MosaicRequest) : jumpOf (requestOf Ψ E lo hi rank r) = (jumpOf r).map fun p => (p.1,(E r.address p.1 p.2 rank).1) := by cases r <;> rfl

theorem requestOf_times (r : MosaicRequest) : (requestOf Ψ E lo hi rank r).times = r.times.map (timeOf lo hi) := by cases r <;> rfl

theorem sameTime_of (t : MosaicTime) : SameTime t (timeOf lo hi t) := by cases t <;> simp [SameTime, timeOf]

theorem sameRequest_of (r : MosaicRequest) : SameRequest r (requestOf Ψ E lo hi rank r) := by
  cases r <;> simp [SameRequest, requestOf, sameTime_of]

theorem isJump_iff (r : MosaicRequest) : r.isJump = (jumpOf r).isSome := by cases r <;> rfl

/-- The axis of the new request is a function of the old axis. -/
def axisOf (Ψ : S12.Address → S12.Address) (E : S12.Address → Bool → ℚ → ℕ → ℚ × ℕ) (ax : ℕ × S12.Address × ℚ × ℕ) : ℕ × S12.Address × ℚ × ℕ :=
  if ax.1 = 0 then (0,Ψ ax.2.1,0,0) else if ax.1 = 1 then (1,Ψ ax.2.1,E ax.2.1 true ax.2.2.1 ax.2.2.2) else ax

theorem markAxis_of (r : MosaicRequest) : markAxis (rankOf E rank r) (requestOf Ψ E lo hi rank r) = axisOf Ψ E (markAxis rank r) := by
  cases r <;> simp [markAxis, axisOf, requestOf, rankOf, jumpOf, MosaicRequest.address]

theorem mark_of {t : MosaicTime} {a b : ℚ} {k : ℕ} (h : timeOf lo hi t = .mark a b k) : a = lo k ∧ b = hi k ∧ ∃ a' b', t = .mark a' b' k := by
  cases t <;> simp only [timeOf, reduceCtorEq, MosaicTime.mark.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨rfl,rfl,_,_,rfl⟩

end CriticalFK.P2067
