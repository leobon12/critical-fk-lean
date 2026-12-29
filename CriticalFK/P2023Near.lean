import CriticalFK.P2023Fan
import CriticalFK.P2023Names
import CriticalFK.P1771Level

/-! P2023: one node of a fan. The children near the target, as the names show them (`Near`), are those which the path cuts off near the target (`near_eq`);
there are infinitely many of them, and each of them which has a label has infinitely many. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P2023
open S48 S07 P660 P1691 P1230

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

/-- One sample, with dense marks. -/
structure Site (Φ : FanSpace T Z) (z : Z) : Prop where
  tame : Tame Φ z
  start : Φ.start = none
  nice : P661.Nice Φ z
  dense : ∀ b u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, Φ.marks z b (n + 1) ∈ Ioo u v

theorem site_ae {Φ : FanSpace T Z} (h : IsFan Φ) (h0 : Φ.start = none) : ∀ᵐ z ∂Φ.law, Site Φ z := by
  filter_upwards [tame_ae h, P661.nice_ae h, P661.marks_dense h] with z h1 h2 h3 using ⟨h1, h0, h2, h3⟩

/-- An interval with one mark has infinitely many. -/
theorem Site.many (S : Site Φ z) {b : List ℕ} {u v : ℝ} {n : ℕ} (hn : Φ.marks z b n ∈ Ioo u v) : {j | Φ.marks z b (j + 1) ∈ Ioo u v}.Infinite := by
  have h1 := S.tame.marks.1 b n
  set u' := max u 0
  set v' := min v 1
  have h2 : u' < v' := (max_lt hn.1 h1.1).trans (lt_min hn.2 h1.2)
  set d := v' - u'
  have hd : 0 < d := sub_pos.2 h2
  have key : ∀ k : ℕ, ∃ j, Φ.marks z b (j + 1) ∈ Ioo (u' + d / (k + 2)) (u' + d / (k + 1)) := fun k => by
    have a1 : (0 : ℝ) < k + 1 := by positivity
    refine S.dense b _ _ (by have : 0 ≤ u' := le_max_right _ _; positivity) ?_ ?_
    · have : d / ((k : ℝ) + 2) < d / (k + 1) := div_lt_div_of_pos_left hd a1 (by linarith)
      linarith
    · have : d / ((k : ℝ) + 1) ≤ d := div_le_self hd.le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
      have : v' ≤ 1 := min_le_right _ _
      linarith
  choose J hJ using key
  have mono : ∀ {k l : ℕ}, k < l → Φ.marks z b (J l + 1) < Φ.marks z b (J k + 1) := fun {k l} hkl => by
    have h3 : d / ((l : ℝ) + 1) ≤ d / (k + 2) := div_le_div_of_nonneg_left hd.le (by positivity) (by
      have : ((k + 1 : ℕ) : ℝ) ≤ l := by exact_mod_cast hkl
      push_cast at this; linarith)
    linarith [(hJ k).1, (hJ l).2]
  have inj : Function.Injective J := fun k l e => by
    rcases lt_trichotomy k l with h | h | h
    · have := mono h; rw [e] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := mono h; rw [e] at this; exact absurd this (lt_irrefl _)
  refine (infinite_range_of_injective inj).mono ?_
  rintro _ ⟨k, rfl⟩
  have a1 : (0 : ℝ) < k + 1 := by positivity
  have h4 : 0 < d / ((k : ℝ) + 2) := by positivity
  have h5 : d / ((k : ℝ) + 1) ≤ d := div_le_self hd.le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  exact ⟨by linarith [(hJ k).1, le_max_left u 0], by linarith [(hJ k).2, min_le_left v 1]⟩

section
variable {r : ℝ} {a : List ℕ}

/-- Place of the entry j on the rim of the disk at a. -/
def own (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (j : ℕ) : ℝ := (Φ.rim z a).own (S48.entryAt Φ z a j)
def Lft (Φ : FanSpace T Z) (z : Z) (a : List ℕ) : ℝ := sidePath (Φ.path z a) .left 0

theorem Site.own_mem (S : Site Φ z) {j : ℕ} (hj : Here (fanSide Φ r z) a j) : own Φ z a j ∈ Ioo (0 : ℝ) 1 :=
  (place_own' S hj).2
where
  place_own' (S : Site Φ z) {j : ℕ} (hj : Here (fanSide Φ r z) a j) :
      Int.fract (S48.placeAt Φ z a j - if Φ.Fresh z a then Φ.marks z a 0 else 0) = own Φ z a j ∧ own Φ z a j ∈ Ioo (0 : ℝ) 1 :=
    P1771.place_own S.tame S.start S.nice ((S.tame.here S.start a j).1 hj)

/-- Differences of places. -/
theorem Site.diff (S : Site Φ z) {i j : ℕ} (hi : Here (fanSide Φ r z) a i) (hj : Here (fanSide Φ r z) a j) :
    ∃ n : ℤ, lab (fanSide Φ r z) a j - lab (fanSide Φ r z) a i = own Φ z a j - own Φ z a i + n := by
  have e1 := (P1771.place_own S.tame S.start S.nice ((S.tame.here S.start a i).1 hi)).1
  have e2 := (P1771.place_own S.tame S.start S.nice ((S.tame.here S.start a j).1 hj)).1
  rw [lab_fan, lab_fan, ite_eq_left ((S.tame.here S.start a i).1 hi), ite_eq_left ((S.tame.here S.start a j).1 hj)]
  unfold own
  rw [← e1, ← e2]
  refine ⟨⌊S48.placeAt Φ z a j - if Φ.Fresh z a then Φ.marks z a 0 else 0⌋ - ⌊S48.placeAt Φ z a i - if Φ.Fresh z a then Φ.marks z a 0 else 0⌋, ?_⟩
  push_cast
  linarith [Int.floor_add_fract (S48.placeAt Φ z a j - if Φ.Fresh z a then Φ.marks z a 0 else 0),
    Int.floor_add_fract (S48.placeAt Φ z a i - if Φ.Fresh z a then Φ.marks z a 0 else 0)]

/-- The first label is the target. -/
theorem Site.aim (S : Site Φ z) (a : List ℕ) : ∃ i, first (fanSide Φ r z a) i ∧ own Φ z a i = Lft Φ z a ∧
    i = firstIndex (Φ.rim z a) (fun k => S48.entryAt Φ z a k) := by
  obtain ⟨u, ⟨i, h1, h2, h3⟩, h4⟩ := S.tame.aims a
  have h12 : S48.entryAt Φ z a i ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi := by rw [← h1] at h2; exact h2
  refine ⟨i, ⟨(S.tame.here S.start a i).2 h12, fun j hj hc => h3 j hj ((S.tame.here S.start a j).1 hc)⟩, ?_, (P908.firstIndex_eq h12 h3).symm⟩
  unfold own Lft; rw [h4, ← h1]; rfl

theorem Site.sum (S : Site Φ z) (a : List ℕ) : Lft Φ z a + sidePath (Φ.path z a) .right 0 = 1 := (S.tame.good a).1.2.2.2.2.2.2.2.1

/-- Place behind the target. -/
theorem Site.behind (S : Site Φ z) {i j : ℕ} (hi : first (fanSide Φ r z a) i) (hj : Here (fanSide Φ r z) a j) :
    (Lft Φ z a ≤ own Φ z a j → Int.fract (lab (fanSide Φ r z) a j - lab (fanSide Φ r z) a i) = own Φ z a j - Lft Φ z a) ∧
    (own Φ z a j < Lft Φ z a → sidePath (Φ.path z a) .right 0 < Int.fract (lab (fanSide Φ r z) a j - lab (fanSide Φ r z) a i)) := by
  obtain ⟨i', h1, h2, -⟩ := S.aim (r := r) a
  obtain rfl := hi.unique h1
  obtain ⟨n, hn⟩ := S.diff hi.1 hj
  have hs := S.sum a
  have hj' := S.own_mem hj
  have hi' := S.own_mem (r := r) (a := a) hi.1
  rw [h2] at hn hi'
  rw [hn, Int.fract_add_intCast]
  refine ⟨fun h => Int.fract_eq_self.2 ⟨by linarith, by linarith [hj'.2, hi'.1]⟩, fun h => ?_⟩
  have : Int.fract (own Φ z a j - Lft Φ z a) = own Φ z a j - Lft Φ z a + 1 := by
    rw [← Int.fract_add_one, Int.fract_eq_self]; constructor <;> linarith [hj'.1, hi'.2]
  rw [this]; linarith [hj'.1]

/-- A label of a child, and the jump which cuts off the child. -/
theorem Site.kid (S : Site Φ z) {k j : ℕ} (hg : Goes (fanSide Φ r z) (a ++ [k])) (hj : Here (fanSide Φ r z) (a ++ [k]) j) :
    ∃ q, jumpEnumeration (Φ.path z a) (bySize (Φ.path z a) k) = some q ∧ own Φ z a j ∈ P1232.arc (Φ.path z a) q ∧ Here (fanSide Φ r z) a j := by
  obtain ⟨hr, -, -⟩ := S.tame.state S.start a
  have h1 := (S.tame.goes S.start _).1 hg
  have h2 := (S.tame.here S.start _ j).1 hj
  have h3 : (Φ.rim z (a ++ [k])).birth = (Φ.rim z a).birth := by
    rcases P1232.child_window (Φ.rim z a) (Φ.path z a) k (a ++ [k]) with h3 | ⟨h3, -⟩
    · rw [rim_snoc, h3] at h1; exact absurd rfl h1
    · rw [← rim_snoc] at h3; exact h3
  have e : S48.entryAt Φ z (a ++ [k]) j = S48.entryAt Φ z a j := by unfold S48.entryAt; rw [h3]
  rw [e, rim_snoc] at h2
  rw [rim_snoc] at h1
  obtain ⟨q, q1, q2⟩ := child_arc hr h1 h2
  exact ⟨q, q1, q2, (S.tame.labels S.start).up a k j hg hj⟩

/-- A label in an arc goes to the child of the arc. -/
theorem Site.goes_to (S : Site Φ z) {k j : ℕ} {q} (hq : jumpEnumeration (Φ.path z a) (bySize (Φ.path z a) k) = some q)
    (hj : Here (fanSide Φ r z) a j) (ha : own Φ z a j ∈ P1232.arc (Φ.path z a) q) :
    Goes (fanSide Φ r z) (a ++ [k]) ∧ Here (fanSide Φ r z) (a ++ [k]) j := by
  obtain ⟨hr, hb, -⟩ := S.tame.state S.start a
  have hv : PathGood (Φ.path z a) := (S.tame.good a).2.1
  have ht : 0 < q.1 := (((P142.isJumpEnumeration.2 _).1 q).2 ⟨_, hq⟩).1
  have hneg : sideJump (Φ.path z a) q.2 q.1 < 0 := by
    have h1 := hv.2 _ _ hq q.2
    obtain ⟨t, s⟩ := q
    unfold sideJump
    dsimp only at h1 ⊢
    cases s <;> unfold P1232.arc at ha <;> dsimp only at ha <;> linarith [ha.1, ha.2]
  obtain ⟨g1, g2⟩ := arc_child (b := a ++ [k]) hr hq hneg ((S.tame.here S.start a j).1 hj) ha
  rw [← rim_snoc] at g1 g2
  refine ⟨(S.tame.goes S.start _).2 fun he => ?_, (S.tame.here S.start _ j).2 (by unfold S48.entryAt; rw [g1]; exact g2)⟩
  rw [g1] at he; rw [he] at hb; simp at hb

/-- **A child with a label has infinitely many.** -/
theorem Site.labels (S : Site Φ z) (hj : ∃ j, Here (fanSide Φ r z) a j) : {j | Here (fanSide Φ r z) a j}.Infinite := by
  obtain ⟨j, hj⟩ := hj
  have h1 := (S.tame.here S.start a j).1 hj
  refine (S.many (n := j + 1) (b := (Φ.rim z a).birth) h1).mono fun i hi => (S.tame.here S.start a i).2 hi

/-- Labels in each interval behind the target. -/
theorem Site.dense_own (S : Site Φ z) (a : List ℕ) : ∃ δ > 0, δ < sidePath (Φ.path z a) .right 0 ∧ ∀ u v, 0 ≤ u → u < v → v ≤ δ →
    ∃ j, Here (fanSide Φ r z) a j ∧ own Φ z a j ∈ Ioo (Lft Φ z a + u) (Lft Φ z a + v) := by
  obtain ⟨hr, -, -⟩ := S.tame.state S.start a
  obtain ⟨i, h1, h2, -⟩ := S.aim (r := r) a
  set R := Φ.rim z a with hR
  have h3 : S48.entryAt Φ z a i ∈ Ioo R.lo R.hi := (S.tame.here S.start a i).1 h1.1
  have h4 : S48.entryAt Φ z a i ∈ Ioo (0 : ℝ) 1 := S.tame.marks.1 _ _
  have hi1 := S.own_mem (r := r) (a := a) h1.1
  have hs := S.sum a
  rw [h2] at hi1
  set w := min R.hi 1 with hw
  have h5 : Lft Φ z a < R.own w := by rw [← h2]; exact (own_mono hr).2 (lt_min h3.2 h4.2)
  set δ := min (R.own w - Lft Φ z a) (sidePath (Φ.path z a) .right 0 / 2) with hδ
  have hs0 : 0 < sidePath (Φ.path z a) .right 0 := by linarith [hi1.2]
  refine ⟨δ, lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith), fun u v hu huv hv => ?_⟩
  have b1 : S48.entryAt Φ z a i ≤ R.back (Lft Φ z a + u) := by
    rw [← P908.back_own hr.ne' (S48.entryAt Φ z a i)]
    exact P908.back_mono hr (by change own Φ z a i ≤ _; linarith)
  have b2 : R.back (Lft Φ z a + v) ≤ w := by
    rw [← P908.back_own hr.ne' w]
    exact P908.back_mono hr (by linarith [min_le_left (R.own w - Lft Φ z a) (sidePath (Φ.path z a) .right 0 / 2)])
  have b3 : R.back (Lft Φ z a + u) < R.back (Lft Φ z a + v) := by
    rw [← own_mono hr, own_back hr.ne', own_back hr.ne']; linarith
  obtain ⟨n, n1, n2⟩ := S.dense R.birth _ _ (h4.1.le.trans b1) b3 (b2.trans (min_le_right _ _))
  refine ⟨n, (S.tame.here S.start a n).2 ⟨h3.1.trans (b1.trans_lt n1), n2.trans_le (b2.trans (min_le_left _ _))⟩, ?_, ?_⟩
  · have := (own_mono hr).2 n1; rwa [own_back hr.ne'] at this
  · have := (own_mono hr).2 n2; rwa [own_back hr.ne'] at this

/-- The rate of a child which goes on with the list. -/
theorem child_rate {R : Rim} {v : CornerPath} {i : ℕ} {b : List ℕ} (hb : (R.child v i b).birth ≠ b) :
    (R.child v i b).rate = R.rate / jumpSize v (bySize v i) := by
  unfold Rim.child at hb ⊢
  unfold jumpSize
  cases hj : jumpEnumeration v (bySize v i) with
  | none => rw [hj] at hb; exact absurd rfl hb
  | some j =>
    rw [hj] at hb
    dsimp only at hb ⊢
    split_ifs at hb ⊢ with hs
    · exact absurd rfl hb
    · unfold Rim.pass at hb ⊢
      dsimp only at hb ⊢
      split_ifs at hb ⊢ with hw
      · rfl
      · exact absurd rfl hb

/-- **Lengths between two labels**, on the rim of the child and on the rim of the parent. -/
theorem Site.rel (S : Site Φ z) {k i j : ℕ} (hg : Goes (fanSide Φ r z) (a ++ [k])) (hi : Here (fanSide Φ r z) (a ++ [k]) i)
    (hj : Here (fanSide Φ r z) (a ++ [k]) j) :
    ∃ n : ℤ, (lab (fanSide Φ r z) (a ++ [k]) i - lab (fanSide Φ r z) (a ++ [k]) j) * per (fanSide Φ r z) (a ++ [k]) -
      (lab (fanSide Φ r z) a i - lab (fanSide Φ r z) a j) * per (fanSide Φ r z) a = n * per (fanSide Φ r z) a := by
  obtain ⟨-, -, -, hi'⟩ := S.kid hg hi
  obtain ⟨-, -, -, hj'⟩ := S.kid hg hj
  obtain ⟨n, hn⟩ := S.diff hj' hi'
  have h1 := (S.tame.goes S.start _).1 hg
  have hf : ¬ Φ.Fresh z (a ++ [k]) := fun h => h1 ((fresh_iff S.start _).1 h)
  have hb : (Φ.rim z (a ++ [k])).birth = (Φ.rim z a).birth := by
    rcases P1232.child_window (Φ.rim z a) (Φ.path z a) k (a ++ [k]) with h3 | ⟨h3, -⟩
    · rw [rim_snoc, h3] at h1; exact absurd rfl h1
    · rw [← rim_snoc] at h3; exact h3
  have hrate : (Φ.rim z (a ++ [k])).rate = (Φ.rim z a).rate / jumpSize (Φ.path z a) (bySize (Φ.path z a) k) := by
    rw [rim_snoc] at h1 ⊢; exact child_rate h1
  have hJ : 0 < jumpSize (Φ.path z a) (bySize (Φ.path z a) k) := jump_pos ((S.tame.good a).2.2 k)
  have e : ∀ {l}, Here (fanSide Φ r z) (a ++ [k]) l → lab (fanSide Φ r z) (a ++ [k]) l = (Φ.rim z (a ++ [k])).own (S48.entryAt Φ z a l) := fun {l} hl => by
    rw [lab_fan, ite_eq_left ((S.tame.here S.start _ l).1 hl)]
    unfold S48.placeAt
    rw [ite_eq_right hf]
    unfold S48.entryAt; rw [hb]
  have hs : per (fanSide Φ r z) (a ++ [k]) = per (fanSide Φ r z) a * jumpSize (Φ.path z a) (bySize (Φ.path z a) k) := by
    have p1 : S07.perimeter (Φ.path z (a ++ [k])) 0 = 1 := (S.tame.good _).1.2.2.2.2.2.2.2.1
    have p2 : S07.perimeter (Φ.path z a) 0 = 1 := (S.tame.good _).1.2.2.2.2.2.2.2.1
    have p3 := P1456.size_snoc Φ z k a []
    simp only [List.nil_append] at p3
    change r * Φ.size z (a ++ [k]) * S07.perimeter (Φ.path z (a ++ [k])) 0 = r * Φ.size z a * S07.perimeter (Φ.path z a) 0 * _
    rw [p1, p2, show Φ.size z (a ++ [k]) = _ from p3]; ring
  refine ⟨-n, ?_⟩
  rw [e hi, e hj, hn, hs]
  unfold own Rim.own
  rw [hrate]
  push_cast
  field_simp
  ring

end
end CriticalFK.P2023
