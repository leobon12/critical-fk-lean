import CriticalFK.P209Sides
import CriticalFK.P209Loops
import CriticalFK.P170Loops
import CriticalFK.P1063Walls

/-! P1894: a number for every loop of a wall system inside a window. The number k codes a small closed ball and a size; loop n has the number k if it is the only
loop in the window which meets the ball and has this size, and no smaller number does this. The numbers read the loops in the window only. -/
noncomputable section
open Set MeasureTheory Filter Topology Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P1894
open S10

/-- Code k: the set meets a ball and has a size. -/
def Test (k : ℕ) (A : Set Sph) : Prop :=
  (A ∩ closedBall (TopologicalSpace.denseSeq Sph k.unpair.1) (1 / ((k.unpair.2.unpair.1 : ℝ) + 1))).Nonempty ∧ 1 / ((k.unpair.2.unpair.2 : ℝ) + 1) ≤ diam A

def Fits (V : Window) (k : ℕ) (L : ST3.Loop) : Prop := L.trace ⊆ onSphere V ∧ Test k L.trace

/-- Loop n is the only one which fits k. -/
def Sole (V : Window) (S : WallSystem) (k n : ℕ) : Prop :=
  (∃ W, S n = some W ∧ Fits V k W.loop) ∧ ∀ m, (∃ W, S m = some W ∧ Fits V k W.loop) → m = n

/-- Loop n has the number k. -/
def Has (V : Window) (S : WallSystem) (k n : ℕ) : Prop := Sole V S k n ∧ ∀ l < k, ¬ Sole V S l n

variable {V : Window} {S T : WallSystem} {p q : Bool} {k l n m : ℕ}

theorem Has.loop_unique (h : Has V S k n) (h' : Has V S k m) : n = m := h'.1.2 n h.1.1

theorem Has.number_unique (h : Has V S k n) (h' : Has V S l n) : k = l := by
  rcases lt_trichotomy k l with hl | hl | hl
  · exact absurd h.1 (h'.2 k hl)
  · exact hl
  · exact absurd h'.1 (h.2 l hl)

theorem exists_has (h : ∃ k, Sole V S k n) : ∃ k, Has V S k n := ⟨Nat.find h, Nat.find_spec h, fun _ hl => Nat.find_min h hl⟩

theorem index_unique (hS : ValidSystem p S) {W X : S10.Wall} (hW : S n = some W) (hX : S m = some X) (h : W.loop.trace = X.loop.trace) : n = m :=
  hS.2.1 n m W X hW hX (P209.loop_eq_of_trace_eq (hS.1 W ⟨n, hW⟩).1.1 (hS.1 X ⟨m, hX⟩).1.1 h)

theorem wall_unique (hS : ValidSystem p S) {W X : S10.Wall} (hW : Occurs S W) (hX : Occurs S X) (h : W.loop.trace = X.loop.trace) : W = X := by
  obtain ⟨n, hn⟩ := hW
  obtain ⟨m, hm⟩ := hX
  have e := index_unique hS hn hm h
  subst e
  exact Option.some_injective _ (hn.symm.trans hm)

/-- **Every loop in the window has a number.** -/
theorem has_number (hS : ValidSystem p S) {W : S10.Wall} (hW : S n = some W) (hV : W.loop.trace ⊆ onSphere V) : ∃ k, Has V S k n := by
  apply exists_has
  have hd : 0 < diam W.loop.trace :=
    diam_pos (P209.simple_trace_nontrivial (hS.1 W ⟨n, hW⟩).1.1) (P170.trace_isCompact _).isBounded
  obtain ⟨c, hc⟩ := exists_nat_one_div_lt hd
  let F : Set ℕ := {m | (∃ X, S m = some X ∧ 1 / ((c:ℝ) + 1) ≤ X.loop.diameter) ∧ m ≠ n}
  have hF : F.Finite := (hS.2.2.1 _ (by positivity)).subset fun m hm => hm.1
  let A : Set Sph := ⋃ m ∈ F, ⋃ X ∈ {X | S m = some X}, X.loop.trace
  have hA : IsClosed A := hF.isClosed_biUnion fun m _ => by
    refine Set.Finite.isClosed_biUnion (Set.Subsingleton.finite fun X hX Y hY => Option.some_injective _ (hX.symm.trans hY)) fun X _ => P170.trace_isClosed _
  obtain ⟨x, hx⟩ := P170.trace_nonempty W.loop
  have hxA : x ∈ Aᶜ := fun h => by
    simp only [A, mem_iUnion] at h
    obtain ⟨m, hm, X, hX, hx'⟩ := h
    refine (hS.2.2.2 W X ⟨n, hW⟩ ⟨m, hX⟩ fun e => hm.2 (hS.2.1 m n X W hX hW e.symm)).le_bot ⟨hx, hx'⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hA.isOpen_compl x hxA
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hδ)
  have hj0 : (0:ℝ) < 1 / ((j:ℝ) + 1) := by positivity
  obtain ⟨_, hi, ⟨i, rfl⟩⟩ := Metric.dense_iff.1 (TopologicalSpace.denseRange_denseSeq Sph) x _ hj0
  have hk : ∀ B, Test (Nat.pair i (Nat.pair j c)) B ↔ (B ∩ closedBall (TopologicalSpace.denseSeq Sph i) (1 / ((j:ℝ) + 1))).Nonempty ∧ 1 / ((c:ℝ) + 1) ≤ diam B :=
    fun B => by simp [Test, Nat.unpair_pair]
  refine ⟨Nat.pair i (Nat.pair j c), ⟨W, hW, hV, (hk _).2 ⟨⟨x, hx, ?_⟩, hc.le⟩⟩, ?_⟩
  · rw [mem_closedBall, dist_comm]; exact (mem_ball.1 hi).le
  · rintro m ⟨X, hX, -, ht⟩
    obtain ⟨⟨y, hy, hyb⟩, hs⟩ := (hk _).1 ht
    by_contra hn
    refine hb (mem_ball.2 ?_) (mem_iUnion₂.2 ⟨m, ⟨⟨X, hX, hs⟩, hn⟩, mem_iUnion₂.2 ⟨X, hX, hy⟩⟩)
    have h1 := mem_closedBall.1 hyb
    have h2 := mem_ball.1 hi
    linarith [dist_triangle y (TopologicalSpace.denseSeq Sph i) x]

/-- Same loops in the window. -/
def Match (V : Window) (S T : WallSystem) : Prop :=
  (∀ W, Occurs S W → W.loop.trace ⊆ onSphere V → ∃ X, Occurs T X ∧ X.loop.trace = W.loop.trace) ∧
    ∀ X, Occurs T X → X.loop.trace ⊆ onSphere V → ∃ W, Occurs S W ∧ W.loop.trace = X.loop.trace

theorem Match.symm (h : Match V S T) : Match V T S := ⟨h.2, h.1⟩

theorem fits_congr {L M : ST3.Loop} (h : L.trace = M.trace) : Fits V k L ↔ Fits V k M := by unfold Fits; rw [h]

theorem sole_move (hS : ValidSystem p S) (hT : ValidSystem q T) (h : Match V S T) {W X : S10.Wall} (hW : S n = some W) (hX : T m = some X)
    (e : W.loop.trace = X.loop.trace) (hs : Sole V S k n) : Sole V T k m := by
  obtain ⟨⟨W', hW', hf⟩, hu⟩ := hs
  obtain rfl : W' = W := Option.some_injective _ (hW'.symm.trans hW)
  refine ⟨⟨X, hX, (fits_congr e).1 hf⟩, ?_⟩
  rintro m' ⟨X', hX', hf'⟩
  obtain ⟨Y, ⟨n', hY⟩, e'⟩ := h.2 X' ⟨m', hX'⟩ hf'.1
  have hn := hu n' ⟨Y, hY, (fits_congr e').2 hf'⟩
  subst hn
  obtain rfl : Y = W' := Option.some_injective _ (hY.symm.trans hW)
  exact index_unique hT hX' hX (e'.symm.trans e)

/-- **The number is read from the loops in the window.** -/
theorem has_move (hS : ValidSystem p S) (hT : ValidSystem q T) (h : Match V S T) {W X : S10.Wall} (hW : S n = some W) (hX : T m = some X)
    (e : W.loop.trace = X.loop.trace) (hs : Has V S k n) : Has V T k m :=
  ⟨sole_move hS hT h hW hX e hs.1, fun l hl h' => hs.2 l hl (sole_move hT hS h.symm hX hW e.symm h')⟩

/-- The wall with number k has infinity on its left; on its right. -/
def Up (V : Window) (S : WallSystem) (k : ℕ) : Prop := ∃ n, Has V S k n ∧ ∃ W, S n = some W ∧ pole ∈ W.left
def Dn (V : Window) (S : WallSystem) (k : ℕ) : Prop := ∃ n, Has V S k n ∧ ∃ W, S n = some W ∧ pole ∉ W.left

theorem up_dn (h : Up V S k) (h' : Dn V S k) : False := by
  obtain ⟨n, h1, W, hW, hp⟩ := h
  obtain ⟨m, h2, X, hX, hq⟩ := h'
  obtain rfl := h1.loop_unique h2
  exact hq (Option.some_injective _ (hW.symm.trans hX) ▸ hp)

/-- Same loops in the window with the same direction. -/
def Directed (V : Window) (S T : WallSystem) : Prop := Match V S T ∧
  ∀ W X, Occurs S W → Occurs T X → W.loop.trace = X.loop.trace → W.loop.trace ⊆ onSphere V → (pole ∈ W.left ↔ pole ∈ X.left)

theorem Directed.symm (h : Directed V S T) : Directed V T S :=
  ⟨h.1.symm, fun W X hW hX e hV => (h.2 X W hX hW e.symm (e ▸ hV)).symm⟩

theorem Directed.up (hS : ValidSystem p S) (hT : ValidSystem q T) (h : Directed V S T) (hu : Up V S k) : Up V T k := by
  obtain ⟨n, h1, W, hW, hp⟩ := hu
  obtain ⟨W', hW', hf⟩ := h1.1.1
  obtain rfl : W' = W := Option.some_injective _ (hW'.symm.trans hW)
  obtain ⟨X, ⟨m, hX⟩, e⟩ := h.1.1 W' ⟨n, hW⟩ hf.1
  exact ⟨m, has_move hS hT h.1 hW hX e.symm h1, X, hX, (h.2 _ _ ⟨n, hW⟩ ⟨m, hX⟩ e.symm hf.1).1 hp⟩

theorem Directed.dn (hS : ValidSystem p S) (hT : ValidSystem q T) (h : Directed V S T) (hu : Dn V S k) : Dn V T k := by
  obtain ⟨n, h1, W, hW, hp⟩ := hu
  obtain ⟨W', hW', hf⟩ := h1.1.1
  obtain rfl : W' = W := Option.some_injective _ (hW'.symm.trans hW)
  obtain ⟨X, ⟨m, hX⟩, e⟩ := h.1.1 W' ⟨n, hW⟩ hf.1
  exact ⟨m, has_move hS hT h.1 hW hX e.symm h1, X, hX, fun h' => hp ((h.2 _ _ ⟨n, hW⟩ ⟨m, hX⟩ e.symm hf.1).2 h')⟩

/-- Two walls on one loop: the left sides are equal if infinity decides so. -/
theorem left_iff {W X : S10.Wall} (hW : W.Valid) (hX : X.Valid) (e : W.loop.trace = X.loop.trace) (hp : pole ∉ W.loop.trace) :
    W.left = X.left ↔ (pole ∈ W.left ↔ pole ∈ X.left) := by
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  have sW := P209.sides hW .left
  have sX := P209.sides hX .left
  by_cases h1 : pole ∈ W.left
  · have h2 := h.1 h1
    unfold S10.Wall.left at h1 h2 ⊢
    rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2, e]
  · have h2 : pole ∉ X.left := fun h' => h1 (h.2 h')
    have r1 : pole ∈ W.right := ⟨hp, h1⟩
    have r2 : pole ∈ X.right := ⟨e ▸ hp, h2⟩
    have key : ∀ {A B : S10.Wall}, A.Valid → B.Valid → A.loop.trace = B.loop.trace → pole ∈ A.right → pole ∈ B.right → A.right ⊆ B.right := by
      intro A B hA hB he a b
      have sA := P209.sides hA .left
      refine fun x hx => ⟨he ▸ hx.1, fun hxB => ?_⟩
      have hc : IsPreconnected A.right := sA.connB.isPreconnected
      have h3 : A.right ⊆ connectedComponentIn B.loop.traceᶜ x := hc.subset_connectedComponentIn hx fun y hy => he ▸ hy.1
      have h4 : connectedComponentIn B.loop.traceᶜ x = B.left := (connectedComponentIn_eq hxB).symm
      exact b.2 (h4 ▸ h3 a)
    have er : W.right = X.right := (key hW hX e r1 r2).antisymm (key hX hW e.symm r2 r1)
    have hl : ∀ A : S10.Wall, A.left = A.loop.traceᶜ \ A.right := fun A => by
      rw [S10.Wall.right, sdiff_sdiff_right_self]; exact (inter_eq_right.2 (connectedComponentIn_subset _ _)).symm
    rw [hl W, hl X, er, e]

end CriticalFK.P1894
