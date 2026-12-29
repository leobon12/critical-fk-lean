import CriticalFK.P909Contracts
import CriticalFK.P910Regular

/-! P1232: limit side. The rims, sizes, signs and numbers of a fan at the addresses `i :: b`, read from the sample below the child `i`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1232
open S48 S07 P658 P909

/-- The same rim: born below the child `i`. -/
def Same (i : ℕ) (R S : Rim) : Prop :=
  R.birth = i :: S.birth ∧ S.lo = R.lo ∧ S.hi = R.hi ∧ S.origin = R.origin ∧ S.rate = R.rate

/-- The root rim, in the coordinate `(· - o) * r`. -/
def Moved (o r : ℝ) (R S : Rim) : Prop :=
  R.birth = [] ∧ S.birth = [] ∧ S.lo = (R.lo - o) * r ∧ S.hi = (R.hi - o) * r ∧ S.origin = (R.origin - o) * r ∧ S.rate = R.rate / r

theorem same_child {i : ℕ} {R S : Rim} (h : Same i R S) (v : CornerPath) (j : ℕ) (b : List ℕ) :
    Same i (R.child v j (i :: b)) (S.child v j b) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hw : Same i (Rim.whole (i :: b)) (Rim.whole b) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hb : ∀ q, S.back q = R.back q := fun q => by unfold Rim.back; rw [h4, h5]
  unfold Rim.child
  split
  · exact hw
  · split_ifs
    · exact hw
    · unfold Rim.pass
      simp only [h2, h3, h5, hb]
      split_ifs
      · exact ⟨h1, rfl, rfl, rfl, rfl⟩
      · exact hw

theorem moved_child {i : ℕ} {o r : ℝ} (hr : 0 < r) {R S : Rim} (h : Moved o r R S) (v : CornerPath) (j : ℕ) {b : List ℕ} (hb0 : b ≠ []) :
    Moved o r (R.child v j (i :: b)) (S.child v j b) ∨ (Same i (R.child v j (i :: b)) (S.child v j b) ∧ (S.child v j b).birth ≠ []) := by
  obtain ⟨h1, h0, h2, h3, h4, h5⟩ := h
  have hw : Same i (Rim.whole (i :: b)) (Rim.whole b) ∧ (Rim.whole b).birth ≠ [] := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, hb0⟩
  have hb : ∀ q, S.back q = (R.back q - o) * r := fun q => by
    unfold Rim.back; rw [h4, h5, div_div_eq_mul_div]; ring
  unfold Rim.child
  split
  · exact .inr hw
  · split_ifs
    · exact .inr hw
    · have hmax : ∀ x y : ℝ, max ((x - o) * r) ((y - o) * r) = (max x y - o) * r := fun x y => by
        rw [← max_mul_of_nonneg _ _ hr.le, max_sub_sub_right]
      have hmin : ∀ x y : ℝ, min ((x - o) * r) ((y - o) * r) = (min x y - o) * r := fun x y => by
        rw [← min_mul_of_nonneg _ _ hr.le, min_sub_sub_right]
      have hlt : ∀ x y : ℝ, (x - o) * r < (y - o) * r ↔ x < y := fun x y => by rw [mul_lt_mul_iff_left₀ hr]; simp
      unfold Rim.pass
      simp only [h2, h3, h5, hb, hmax, hmin, hlt]
      split_ifs
      · exact .inl ⟨h1, h0, rfl, rfl, rfl, by dsimp only; rw [div_right_comm]⟩
      · exact .inr hw

theorem same_from {i : ℕ} (p : List ℕ → CornerPath) : ∀ (a b : List ℕ) {R S : Rim}, Same i R S →
    Same i (rimFrom p (i :: b) R a) (rimFrom (fun c => p (i :: c)) b S a)
  | [], _, _, _, h => h
  | j :: a, b, _, _, h => same_from p a (b ++ [j]) (same_child h (p (i :: b)) j (b ++ [j]))

theorem moved_from {i : ℕ} {o r : ℝ} (hr : 0 < r) (p : List ℕ → CornerPath) : ∀ (a b : List ℕ) {R S : Rim}, Moved o r R S →
    Moved o r (rimFrom p (i :: b) R a) (rimFrom (fun c => p (i :: c)) b S a) ∨
      (Same i (rimFrom p (i :: b) R a) (rimFrom (fun c => p (i :: c)) b S a) ∧ (rimFrom (fun c => p (i :: c)) b S a).birth ≠ [])
  | [], _, _, _, h => .inl h
  | j :: a, b, R, S, h => by
    rcases moved_child (i := i) hr h (p (i :: b)) j (b := b ++ [j]) (by simp) with h1 | ⟨h1, h2⟩
    · exact moved_from hr p a (b ++ [j]) h1
    · refine .inr ⟨same_from p a (b ++ [j]) h1, ?_⟩
      have key : ∀ (a b : List ℕ) (S : Rim), b ≠ [] → S.birth ≠ [] → (rimFrom (fun c => p (i :: c)) b S a).birth ≠ [] := by
        intro a
        induction a with
        | nil => exact fun _ _ _ h => h
        | cons k a ih =>
          intro b S hb hS
          refine ih (b ++ [k]) _ (by simp) ?_
          unfold Rim.child
          split
          · simp [Rim.whole]
          · split_ifs
            · simp [Rim.whole]
            · unfold Rim.pass; dsimp only; split_ifs
              · exact hS
              · simp [Rim.whole]
      exact key a (b ++ [j]) _ (by simp) h2

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The rim of the child `i` of the root. -/
abbrev kidRim (Φ : FanSpace T Z) (z : Z) (i : ℕ) : Rim := Φ.rim z [i]

theorem kid_eq {Φ : FanSpace T Z} {z : Z} (hp : P908.Plain (Φ.path z [])) (i : ℕ) :
    kid Φ.start (Φ.path z []) i = P908.toCoord (kidRim Φ z i) :=
  (P908.child_eq hp.1 hp.2 (startRim Φ.start) i [i]).symm

theorem inherits_iff {Φ : FanSpace T Z} {z : Z} (hp : P908.Plain (Φ.path z [])) (i : ℕ) :
    Inherits Φ.start (Φ.path z []) i ↔ (kidRim Φ z i).birth = [] := by
  unfold Inherits; rw [kid_eq hp]; rfl

/-- The fan below the child `i`. -/
abbrev Below (Φ : FanSpace T Z) (M : Master T) (z : Z) (i : ℕ) : FanSpace T M.N := M.fan (kidStart Φ.start (Φ.path z []) i)

variable {Φ : FanSpace T Z} {M : Master T} {z : Z} {i : ℕ} {ν : M.N}

theorem below_start (hp : P908.Plain (Φ.path z [])) : (Below Φ M z i).start =
    if (kidRim Φ z i).birth = [] then some ((kidRim Φ z i).own (kidRim Φ z i).lo, (kidRim Φ z i).own (kidRim Φ z i).hi) else none := by
  change toStart (kidStart Φ.start (Φ.path z []) i) = _
  unfold toStart kidStart
  simp only [inherits_iff hp, kid_eq hp, decide_eq_true_eq]
  rfl

/-- Either nothing of the root list is left (then the rim is the same), or the rim is the moved one. -/
theorem whole_of_birth (hb : (kidRim Φ z i).birth ≠ []) : kidRim Φ z i = Rim.whole [i] := by
  have h0 : (startRim Φ.start).birth = [] := by unfold startRim; split <;> rfl
  change (startRim Φ.start).child (Φ.path z []) i [i] = _
  change ((startRim Φ.start).child (Φ.path z []) i [i]).birth ≠ [] at hb
  revert hb
  unfold Rim.child
  split
  · exact fun _ => rfl
  · split_ifs
    · exact fun _ => rfl
    · unfold Rim.pass; dsimp only; split_ifs
      · exact fun h => absurd h0 h
      · exact fun _ => rfl

theorem path_below (hs : Sub Φ z i (M.node (kidStart Φ.start (Φ.path z []) i) ν, M.marks ν)) (b : List ℕ) :
    (Below Φ M z i).path ν b = Φ.path z (i :: b) := by
  change T.path _ = T.path _
  rw [hs.1 b]; rfl

theorem rim_below (hp : P908.Plain (Φ.path z [])) (hr : 0 < (kidRim Φ z i).rate)
    (hs : Sub Φ z i (M.node (kidStart Φ.start (Φ.path z []) i) ν, M.marks ν)) (b : List ℕ) :
    ((kidRim Φ z i).birth ≠ [] ∧ Same i (Φ.rim z (i :: b)) ((Below Φ M z i).rim ν b)) ∨
    ((kidRim Φ z i).birth = [] ∧
      (Moved (kidRim Φ z i).origin (kidRim Φ z i).rate (Φ.rim z (i :: b)) ((Below Φ M z i).rim ν b) ∨
        (Same i (Φ.rim z (i :: b)) ((Below Φ M z i).rim ν b) ∧ ((Below Φ M z i).rim ν b).birth ≠ []))) := by
  have e1 : Φ.rim z (i :: b) = rimFrom (Φ.path z) [i] (kidRim Φ z i) b := rfl
  have e2 : (Below Φ M z i).rim ν b = rimFrom (fun c => Φ.path z (i :: c)) [] (startRim (Below Φ M z i).start) b := by
    unfold FanSpace.rim
    congr 1
    exact funext (path_below hs)
  rw [e1, e2, below_start hp]
  by_cases hb : (kidRim Φ z i).birth = []
  · refine .inr ⟨hb, ?_⟩
    rw [ite_eq_left hb]
    exact moved_from hr (Φ.path z) b [] ⟨hb, rfl, rfl, rfl, by simp [startRim], (div_self hr.ne').symm⟩
  · refine .inl ⟨hb, ?_⟩
    rw [ite_eq_right hb]
    refine same_from (Φ.path z) b [] ?_
    rw [whole_of_birth hb]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem fresh_below (hp : P908.Plain (Φ.path z [])) (hr : 0 < (kidRim Φ z i).rate)
    (hs : Sub Φ z i (M.node (kidStart Φ.start (Φ.path z []) i) ν, M.marks ν)) (b : List ℕ) :
    Φ.Fresh z (i :: b) ↔ (Below Φ M z i).Fresh ν b := by
  unfold FanSpace.Fresh
  rw [below_start hp]
  rcases rim_below hp hr hs b with ⟨h1, h2⟩ | ⟨h1, h2 | ⟨h2, h3⟩⟩
  · simp [h1, h2.1]
  · simp only [h2.1, h2.2.1, h1, ite_true]
    constructor
    · exact fun h => absurd h.1.symm (by simp)
    · exact fun h => absurd (h.2 h.1.symm) (by simp)
  · simp only [h2.1, List.cons.injEq, true_and, reduceCtorEq, false_implies, and_true, h1, ite_true]
    exact ⟨fun h => ⟨h, fun h' => absurd (h.trans h') h3⟩, fun h => h.1⟩

theorem size_below (hs : Sub Φ z i (M.node (kidStart Φ.start (Φ.path z []) i) ν, M.marks ν)) (b : List ℕ) :
    Φ.size z (i :: b) = jumpSize (Φ.path z []) (bySize (Φ.path z []) i) * (Below Φ M z i).size ν b := by
  have key : ∀ a b, Φ.sizeFrom z (i :: b) a = (Below Φ M z i).sizeFrom ν b a := by
    intro a
    induction a with
    | nil => exact fun _ => rfl
    | cons j a ih =>
      intro b
      change _ * Φ.sizeFrom z (i :: (b ++ [j])) a = _ * _
      rw [ih, path_below hs]
  change _ * Φ.sizeFrom z [i] b = _
  rw [key]

theorem last_cons {b : List ℕ} (hb : b ≠ []) : (i :: b).getLast? = b.getLast? ∧ (i :: b).dropLast = i :: b.dropLast := by
  obtain ⟨b, j, rfl⟩ := (List.eq_nil_or_concat b).resolve_left hb
  simp only [List.concat_eq_append, List.getLast?_concat, List.dropLast_concat, ← List.cons_append, and_self]

theorem positive_below (hs : Sub Φ z i (M.node (kidStart Φ.start (Φ.path z []) i) ν, M.marks ν)) {b : List ℕ} (hb : b ≠ []) :
    Φ.positive z (i :: b) = (Below Φ M z i).positive ν b ∧ Φ.rightward z (i :: b) = (Below Φ M z i).rightward ν b := by
  unfold FanSpace.positive FanSpace.rightward
  rw [(last_cons (i := i) hb).1, (last_cons (i := i) hb).2, path_below hs]
  obtain ⟨b, j, rfl⟩ := (List.eq_nil_or_concat b).resolve_left hb
  simp only [List.concat_eq_append, List.getLast?_concat, and_self]

theorem source_below (hs : Sub Φ z i (M.node (kidStart Φ.start (Φ.path z []) i) ν, M.marks ν)) (b : List ℕ) :
    Φ.marks z (i :: b) 0 = (Below Φ M z i).marks ν b 0 := by
  by_cases hb : b = []
  · subst hb; exact hs.2.2.1
  · exact hs.2.1 b hb 0

/-- A list which was born below the root is the same list. -/
theorem list_below (hp : P908.Plain (Φ.path z [])) (hr : 0 < (kidRim Φ z i).rate)
    (hs : Sub Φ z i (M.node (kidStart Φ.start (Φ.path z []) i) ν, M.marks ν)) {b : List ℕ} (hb : (Φ.rim z (i :: b)).birth ≠ []) :
    Same i (Φ.rim z (i :: b)) ((Below Φ M z i).rim ν b) ∧
      ∀ k, Φ.marks z (Φ.rim z (i :: b)).birth k = (Below Φ M z i).marks ν ((Below Φ M z i).rim ν b).birth k := by
  rcases rim_below hp hr hs b with ⟨h1, h2⟩ | ⟨h1, h2 | ⟨h2, h3⟩⟩
  · refine ⟨h2, fun k => ?_⟩
    rw [h2.1]
    by_cases hn : ((Below Φ M z i).rim ν b).birth = []
    · rw [hn]; exact hs.2.2.2.1 (fun h => h1 ((inherits_iff hp i).1 h)) k
    · exact hs.2.1 _ hn k
  · exact absurd h2.1 hb
  · refine ⟨h2, fun k => ?_⟩
    rw [h2.1]; exact hs.2.1 _ h3 k

/-- The next rim keeps its birth, or it is a birth. -/
theorem birth_snoc (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (j : ℕ) :
    (Φ.rim z (a ++ [j])).birth = a ++ [j] ∨ (Φ.rim z (a ++ [j])).birth = (Φ.rim z a).birth := by
  rw [P660.rim_snoc]
  unfold Rim.child
  split
  · exact .inl rfl
  · split_ifs
    · exact .inl rfl
    · unfold Rim.pass; dsimp only; split_ifs
      · exact .inr rfl
      · exact .inl rfl

end CriticalFK.P1232
