import CriticalFK.P1691Swallow
import CriticalFK.P1691Free
import CriticalFK.P1232Kid
import CriticalFK.P910Regular

/-! P1691: the labels of a fan: at each node the first eligible entry is the target, each other one goes to exactly one child. -/
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1691
open S48 S07 P660 P1230

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- What is needed of one sample. -/
structure Tame (Φ : FanSpace T Z) (z : Z) : Prop where
  aims : Aims Φ z
  good : ∀ a, GoodStep T (Φ.node z a)
  marks : P661.GoodMarks Φ z
  shift : ∀ b k, Φ.marks z b (k + 1) + Φ.marks z b 0 ≠ 1
  rank : ∀ a, Φ.path z a ∈ RankSet
  gives : Gives Φ z
  swallow : ∀ a k, Left Φ z a k → ∀ s, height (Φ.path z a) s ((Φ.rim z a).own (entryAt Φ z a k)) ≠ 0 ∧
    (0 < height (Φ.path z a) s ((Φ.rim z a).own (entryAt Φ z a k)) →
      height (Φ.path z a) s ((Φ.rim z a).own (entryAt Φ z a k)) < sidePath (Φ.path z a) s 0 →
      Swallow (Φ.path z a) s (height (Φ.path z a) s ((Φ.rim z a).own (entryAt Φ z a k))))

theorem tame_ae {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, Tame Φ z := by
  filter_upwards [h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, fan_good h, P661.marks_good h, shift_ne h, P910.ranks_ae h, ae_all_iff.2 (swallow_at h)]
    with z h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h3, h4, h5, h6, h2, h7⟩

variable {Φ : FanSpace T Z} {z : Z}

theorem Tame.state (h : Tame Φ z) (h0 : Φ.start = none) (a : List ℕ) : 0 < (Φ.rim z a).rate ∧ (Φ.rim z a).birth.length ≤ a.length ∧
    ∀ u ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi, (Φ.rim z a).own u ∈ Ioo (0 : ℝ) 1 := by
  have := P660.state (Φ := Φ) (z := z) (a := a) (d := a.length) (by rw [h0]; simp) le_rfl (fun j _ => h.good _) h.aims a.length le_rfl
  have h1 := this.rate
  have h2 := this.birth
  have h3 := this.inside
  rw [List.take_length] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem fresh_iff (h0 : Φ.start = none) (a : List ℕ) : Φ.Fresh z a ↔ (Φ.rim z a).birth = a :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ => h0⟩⟩

theorem Tame.place (h : Tame Φ z) (h0 : Φ.start = none) (a : List ℕ) (j : ℕ) (hj : entryAt Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi) :
    placeAt Φ z a j ∈ Ioo (0 : ℝ) 1 := by
  unfold placeAt
  split_ifs with hf
  · refine ⟨lt_of_le_of_ne (Int.fract_nonneg _) fun he => ?_, Int.fract_lt_one _⟩
    obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.1 he.symm
    have e : entryAt Φ z a j = Φ.marks z a (j + 1) := by unfold entryAt; rw [(fresh_iff h0 a).1 hf]
    rw [e] at hn
    have h1 := h.marks.1 a (j + 1)
    have h2 := h.marks.1 a 0
    have h3 : (0 : ℝ) < n := by rw [hn]; linarith [h1.1, h2.1]
    have h4 : (n : ℝ) < 2 := by rw [hn]; linarith [h1.2, h2.2]
    have h5 : n = 1 := by
      have : 0 < n := by exact_mod_cast h3
      have : n < 2 := by exact_mod_cast h4
      omega
    rw [h5] at hn
    exact h.shift a j (by rw [← hn]; simp)
  · exact (h.state h0 a).2.2 _ hj

variable {r : ℝ}

theorem lab_fan (a : List ℕ) (j : ℕ) : lab (fanSide Φ r z) a j =
    if entryAt Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi then placeAt Φ z a j else 1 := by
  change (if entryAt Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi then some (placeAt Φ z a j) else none).getD 1 = _
  split_ifs <;> rfl

theorem Tame.here (h : Tame Φ z) (h0 : Φ.start = none) (a : List ℕ) (j : ℕ) :
    Here (fanSide Φ r z) a j ↔ entryAt Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi := by
  unfold Here
  rw [lab_fan]
  split_ifs with hj
  · exact ⟨fun _ => hj, fun _ => (h.place h0 a j hj).2⟩
  · simp [hj]

theorem Tame.goes (h : Tame Φ z) (h0 : Φ.start = none) (a : List ℕ) : Goes (fanSide Φ r z) a ↔ (Φ.rim z a).birth ≠ a := by
  unfold Goes fanSide
  dsimp only
  rw [ne_eq, ← fresh_iff h0]
  split_ifs with hf
  · simp [hf, (h.marks.1 a 0).1.ne']
  · simp [hf]

/-- What a child which goes on with the list shows. -/
theorem child_arc {R : Rim} (h : 0 < R.rate) {v : CornerPath} {i : ℕ} {b : List ℕ} (hb : (R.child v i b).birth ≠ b) {m : ℝ}
    (hm : m ∈ Ioo (R.child v i b).lo (R.child v i b).hi) : ∃ j, jumpEnumeration v (bySize v i) = some j ∧ R.own m ∈ P1232.arc v j := by
  have ho : ∀ x y : ℝ, R.back x < y ↔ x < R.own y := fun x y => by rw [← own_mono h, own_back h.ne']
  have ho' : ∀ x y : ℝ, y < R.back x ↔ R.own y < x := fun x y => by rw [← own_mono h, own_back h.ne']
  unfold Rim.child at hb hm
  cases hj : jumpEnumeration v (bySize v i) with
  | none => rw [hj] at hb; exact absurd rfl hb
  | some j =>
    rw [hj] at hb hm
    dsimp only at hb hm
    refine ⟨j, rfl, ?_⟩
    split_ifs at hb hm with hs
    · exact absurd rfl hb
    · obtain ⟨t, a⟩ := j
      unfold Rim.pass at hb hm
      cases a
      all_goals
        dsimp only at hb hm
        split_ifs at hb hm with hw
        · exact ⟨(ho _ _).1 ((le_max_right _ _).trans_lt hm.1), (ho' _ _).1 (hm.2.trans_le (min_le_right _ _))⟩
        · exact absurd rfl hb

/-- A jump which passes the place of m gives a child with m in its window. -/
theorem arc_child {R : Rim} (h : 0 < R.rate) {v : CornerPath} {i : ℕ} {b : List ℕ} {j} (hj : jumpEnumeration v (bySize v i) = some j)
    (hs : sideJump v j.2 j.1 < 0) {m : ℝ} (hm : m ∈ Ioo R.lo R.hi) (ha : R.own m ∈ P1232.arc v j) :
    (R.child v i b).birth = R.birth ∧ m ∈ Ioo (R.child v i b).lo (R.child v i b).hi := by
  have ho : ∀ x y : ℝ, R.back x < y ↔ x < R.own y := fun x y => by rw [← own_mono h, own_back h.ne']
  have ho' : ∀ x y : ℝ, y < R.back x ↔ R.own y < x := fun x y => by rw [← own_mono h, own_back h.ne']
  unfold Rim.child
  rw [hj]
  dsimp only
  rw [ite_eq_right (not_lt.2 hs.le)]
  obtain ⟨t, a⟩ := j
  unfold Rim.pass
  cases a
  all_goals
    dsimp only
    have h1 := max_lt hm.1 ((ho _ _).2 ha.1)
    have h2 := lt_min hm.2 ((ho' _ _).2 ha.2)
    rw [ite_eq_left (h1.trans h2)]
    exact ⟨rfl, h1, h2⟩

theorem Tame.spec (h : Tame Φ z) (a : List ℕ) : Function.Injective (bySize (Φ.path z a)) ∧ (∀ i, (jumpEnumeration (Φ.path z a) (bySize (Φ.path z a) i)).isSome) ∧
    ∀ j, (jumpEnumeration (Φ.path z a) j).isSome → ∃ i, bySize (Φ.path z a) i = j :=
  P910.bySize_spec (h.good a).1.2.2.1.1.2.1 (h.rank a)

/-- The entry j, eligible at a and not the target, goes to a child. -/
theorem Tame.next (h : Tame Φ z) (h0 : Φ.start = none) {a : List ℕ} {j : ℕ} (hj : Left Φ z a j) :
    ∃ k, (Φ.rim z (a ++ [k])).birth ≠ a ++ [k] ∧ entryAt Φ z (a ++ [k]) j ∈ Ioo (Φ.rim z (a ++ [k])).lo (Φ.rim z (a ++ [k])).hi := by
  obtain ⟨hr, hb, hin⟩ := h.state h0 a
  have hx := hin _ hj.1
  have hv : PathGood (Φ.path z a) := (h.good a).2.1
  have hone : sidePath (Φ.path z a) .left 0 + sidePath (Φ.path z a) .right 0 = 1 := (h.good a).1.2.2.2.2.2.2.2.1
  have hs := h.swallow a j hj
  have key : ∃ s : Side, 0 < height (Φ.path z a) s ((Φ.rim z a).own (entryAt Φ z a j)) ∧
      height (Φ.path z a) s ((Φ.rim z a).own (entryAt Φ z a j)) < sidePath (Φ.path z a) s 0 := by
    rcases lt_trichotomy ((Φ.rim z a).own (entryAt Φ z a j)) (sidePath (Φ.path z a) .left 0) with h1 | h1 | h1
    · exact ⟨.left, by unfold height; linarith, by unfold height; linarith [hx.1]⟩
    · exact absurd (by unfold height; linarith) (hs .left).1
    · exact ⟨.right, by unfold height; linarith, by unfold height; linarith [hx.2]⟩
  obtain ⟨s, h1, h2⟩ := key
  obtain ⟨n, hn, hn1, hn2, hn3⟩ := (hs s).2 h1 h2
  obtain ⟨⟨t, s'⟩, hq⟩ := Option.isSome_iff_exists.1 hn
  have ej : jumpAt (Φ.path z a) n = (t, s') := by simp [jumpAt, hq]
  rw [ej] at hn1 hn2 hn3
  dsimp only at hn1 hn2 hn3
  subst hn1
  have ht : 0 < t := (((P142.isJumpEnumeration.2 _).1 (t, s')).2 ⟨_, hq⟩).1
  rw [← P908.lowest_eq hv.1 _ ht] at hn3
  obtain ⟨k, hk⟩ := (h.spec a).2.2 n hn
  rw [← hk] at hq
  have hneg : sideJump (Φ.path z a) s' t < 0 := by
    have := hv.2 _ _ hq s'
    unfold sideJump
    dsimp only at this
    linarith
  have harc : (Φ.rim z a).own (entryAt Φ z a j) ∈ P1232.arc (Φ.path z a) (t, s') := by
    cases s' <;> unfold height at hn2 hn3 <;> unfold P1232.arc <;> constructor <;> linarith
  obtain ⟨g1, g2⟩ := arc_child (b := a ++ [k]) hr hq hneg hj.1 harc
  rw [← rim_snoc] at g1 g2
  refine ⟨k, fun he => ?_, ?_⟩
  · rw [g1] at he
    rw [he] at hb
    simp at hb
  · unfold entryAt; rw [g1]; exact g2

/-- **The labels of a fan.** -/
theorem Tame.labels (h : Tame Φ z) (h0 : Φ.start = none) : SideLabels (fanSide Φ r z) := by
  have up : ∀ a k j, (Φ.rim z (a ++ [k])).birth ≠ a ++ [k] → entryAt Φ z (a ++ [k]) j ∈ Ioo (Φ.rim z (a ++ [k])).lo (Φ.rim z (a ++ [k])).hi →
      (Φ.rim z (a ++ [k])).birth = (Φ.rim z a).birth ∧ entryAt Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi := by
    intro a k j h1 h2
    rcases P1232.child_window (Φ.rim z a) (Φ.path z a) k (a ++ [k]) with h3 | ⟨h3, h4⟩
    · rw [rim_snoc, h3] at h1; exact absurd rfl h1
    · rw [← rim_snoc] at h3 h4
      refine ⟨h3, ?_⟩
      have := h4 h2
      unfold entryAt at this ⊢
      rwa [h3] at this
  refine ⟨fun a j hj => ?_, fun a i j hi he => ?_, fun a k j hg hj => ?_, fun a => ?_⟩
  · have h1 := (h.here h0 a j).1 hj
    rw [lab_fan, ite_eq_left h1]; exact (h.place h0 a j h1).1
  · have h1 := (h.here h0 a i).1 hi
    have h2 : Here (fanSide Φ r z) a j := by unfold Here at hi ⊢; rwa [← he]
    have h2 := (h.here h0 a j).1 h2
    rw [lab_fan, lab_fan, ite_eq_left h1, ite_eq_left h2] at he
    exact P661.place_injective h0 h.marks he
  · exact (h.here h0 a j).2 (up a k j ((h.goes h0 _).1 hg) ((h.here h0 _ j).1 hj)).2
  · obtain ⟨u, ⟨i, h1, h2, h3⟩, h4⟩ := h.aims a
    obtain ⟨hr, hb, hin⟩ := h.state h0 a
    have h12 : entryAt Φ z a i ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi := by rw [← h1] at h2; exact h2
    have hi : i = firstIndex (Φ.rim z a) fun k => entryAt Φ z a k := (P908.firstIndex_eq h12 h3).symm
    refine ⟨i, (h.here h0 a i).2 h12, fun j hj hc => h3 j hj ((h.here h0 a j).1 hc), fun k hg hc => ?_, fun j hne hj => ?_⟩
    · have g1 := (h.goes h0 _).1 hg
      have g2 := (h.here h0 _ i).1 hc
      obtain ⟨g3, -⟩ := up a k i g1 g2
      rcases child_step (v := Φ.path z a) (b := a ++ [k]) hr (h.good a).2.1 ((h.good a).2.2 k) h4 with h5 | ⟨q, -, -, -, -, -, -, h6, -⟩
      · rw [rim_snoc, h5] at g1; exact absurd rfl g1
      · rw [← rim_snoc] at h6
        refine h6 ?_
        rw [← h1]
        unfold entryAt at g2
        rwa [g3] at g2
    · have hl : Left Φ z a j := ⟨(h.here h0 a j).1 hj, by rw [← hi]; exact hne⟩
      obtain ⟨k, g1, g2⟩ := h.next h0 hl
      refine ⟨k, ⟨(h.goes h0 _).2 g1, (h.here h0 _ j).2 g2⟩, fun k' ⟨g3, g4⟩ => ?_⟩
      have g3 := (h.goes h0 _).1 g3
      have g4 := (h.here h0 _ j).1 g4
      obtain ⟨e1, -⟩ := up a k j g1 g2
      obtain ⟨e2, -⟩ := up a k' j g3 g4
      have e : entryAt Φ z (a ++ [k]) j = entryAt Φ z (a ++ [k']) j := by unfold entryAt; rw [e1, e2]
      rw [rim_snoc] at g1 g3
      rw [e, rim_snoc Φ z a k] at g2
      rw [rim_snoc Φ z a k'] at g4
      obtain ⟨q, q1, q2⟩ := child_arc hr g1 g2
      obtain ⟨q', q3, q4⟩ := child_arc hr g3 g4
      by_contra hkk
      refine P1232.arc_disjoint (h.good a).2.1.1 (fun e => hkk ((h.spec a).1 ?_)) q2 q4
      subst e
      exact (P142.isJumpEnumeration.2 (Φ.path z a)).2 _ _ q q3 q1

end CriticalFK.P1691
