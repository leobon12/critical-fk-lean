import CriticalFK.P660Law

/-! P908: the windows and the first eligible entries of a fan are stable under a small change of the start window, sample by sample. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P908
open S48 S07 P660

/-- The rims `Rs n` have finally the coordinates of `R`, and converging windows. -/
structure Near (R : Rim) (Rs : ℕ → Rim) : Prop where
  same : ∀ᶠ n in atTop, (Rs n).birth = R.birth ∧ (Rs n).origin = R.origin ∧ (Rs n).rate = R.rate
  lo : Tendsto (fun n => (Rs n).lo) atTop (𝓝 R.lo)
  hi : Tendsto (fun n => (Rs n).hi) atTop (𝓝 R.hi)

theorem Near.congr {R : Rim} {Rs Rs' : ℕ → Rim} (h : Near R Rs) (he : ∀ᶠ n in atTop, Rs n = Rs' n) : Near R Rs' :=
  ⟨by filter_upwards [h.same, he] with n h1 h2; rwa [← h2], h.lo.congr' (he.mono fun n h => by rw [h]),
    h.hi.congr' (he.mono fun n h => by rw [h])⟩

theorem near_const (R : Rim) : Near R fun _ => R := ⟨Eventually.of_forall fun _ => ⟨rfl, rfl, rfl⟩, tendsto_const_nhds, tendsto_const_nhds⟩

/-- One cut of a window, with its test. -/
def cut (β : List ℕ) (b1 b2 o r : ℝ) (b : List ℕ) (lo hi : ℝ) : Rim :=
  if max lo b1 < min hi b2 then ⟨β, max lo b1, min hi b2, o, r⟩ else Rim.whole b

theorem cut_near {β b : List ℕ} {b1 b2 o r lo hi : ℝ} {l h : ℕ → ℝ} (hl : Tendsto l atTop (𝓝 lo)) (hh : Tendsto h atTop (𝓝 hi))
    (hlt : lo < hi) (h1 : lo ≠ b2) (h2 : b1 ≠ hi) :
    Near (cut β b1 b2 o r b lo hi) fun n => cut β b1 b2 o r b (l n) (h n) := by
  have t1 : Tendsto (fun n => max (l n) b1) atTop (𝓝 (max lo b1)) := hl.max tendsto_const_nhds
  have t2 : Tendsto (fun n => min (h n) b2) atTop (𝓝 (min hi b2)) := hh.min tendsto_const_nhds
  rcases lt_trichotomy (max lo b1) (min hi b2) with hc | hc | hc
  · have e : cut β b1 b2 o r b lo hi = ⟨β, max lo b1, min hi b2, o, r⟩ := ite_eq_left hc
    rw [e]
    refine Near.congr (Rs := fun n => ⟨β, max (l n) b1, min (h n) b2, o, r⟩)
      ⟨Eventually.of_forall fun _ => ⟨rfl, rfl, rfl⟩, t1, t2⟩ ?_
    filter_upwards [t1.eventually_lt t2 hc] with n hn
    exact (ite_eq_left hn).symm
  · have hb : b2 ≤ b1 := by
      by_contra hb
      rw [not_le] at hb
      rcases max_choice lo b1 with e1 | e1 <;> rcases min_choice hi b2 with e2 | e2 <;> rw [e1, e2] at hc
      · exact hlt.ne hc
      · exact h1 hc
      · exact h2 hc
      · exact hb.ne hc
    have e : ∀ x y, cut β b1 b2 o r b x y = Rim.whole b := fun x y =>
      ite_eq_right (not_lt.2 ((min_le_right _ _).trans (hb.trans (le_max_right _ _))))
    simp only [e]
    exact near_const _
  · have e : cut β b1 b2 o r b lo hi = Rim.whole b := ite_eq_right (not_lt.2 hc.le)
    rw [e]
    refine Near.congr (near_const _) ?_
    filter_upwards [t2.eventually_lt t1 hc] with n hn
    exact (ite_eq_right (not_lt.2 hn.le)).symm

/-- No jump lands exactly at an end of the window. -/
def Free (R : Rim) (v : CornerPath) : Prop :=
  ∀ n j, jumpEnumeration v n = some j →
    (j.2 = .left → R.own R.lo ≠ sidePath v .left 0 - sidePath v .left j.1) ∧
    (j.2 = .right → R.own R.hi ≠ sidePath v .left 0 + sidePath v .right j.1)

theorem back_own {R : Rim} (h : R.rate ≠ 0) (p : ℝ) : R.back (R.own p) = p := by unfold Rim.own Rim.back; field_simp; ring
theorem back_mono {R : Rim} (h : 0 < R.rate) {p q : ℝ} (hp : p ≤ q) : R.back p ≤ R.back q := by
  unfold Rim.back; have := div_le_div_of_nonneg_right hp h.le; linarith

theorem lowest_nonneg {v : CornerPath} (hv : ∀ a t, 0 ≤ sidePath v a t) (a : Side) (t : ℝ≥0) : 0 ≤ lowest v a t :=
  Real.sInf_nonneg (by rintro _ ⟨s, -, rfl⟩; exact hv a s)

theorem child_near {R : Rim} {Rs : ℕ → Rim} (h : Near R Rs) (hr : 0 < R.rate) {v : CornerPath} (hv : PathGood v) (hf : Free R v)
    {u : ℝ} (hu : u ∈ Ioo R.lo R.hi) (ht : sidePath v .left 0 = R.own u) (i : ℕ) (b : List ℕ) :
    Near (R.child v i b) fun n => (Rs n).child v i b := by
  unfold Rim.child
  cases hj : jumpEnumeration v (bySize v i) with
  | none => exact near_const _
  | some j =>
    obtain ⟨t, a⟩ := j
    dsimp only
    split_ifs with hp
    · exact near_const _
    · have hF := hf _ _ hj
      have hlt := hu.1.trans hu.2
      have hub : R.back (sidePath v .left 0) = u := by rw [ht, back_own hr.ne']
      cases a
      · have e : ∀ᶠ n in atTop, cut R.birth (R.back (sidePath v .left 0 - lowest v .left t)) (R.back (sidePath v .left 0 - sidePath v .left t))
            (R.back (sidePath v .left 0 - sideLeft v .left t)) (R.rate / |sideJump v .left t|) b (Rs n).lo (Rs n).hi = (Rs n).pass v t .left b := by
          filter_upwards [h.same] with n ⟨e1, e2, e3⟩
          unfold Rim.pass cut Rim.back
          dsimp only
          rw [e1, e2, e3]
        refine Near.congr ?_ e
        refine cut_near h.lo h.hi hlt ?_ ?_
        · intro he; exact hF.1 rfl (by rw [he, own_back hr.ne'])
        · refine ne_of_lt (lt_of_le_of_lt ?_ hu.2)
          rw [← hub]; exact back_mono hr (by linarith [lowest_nonneg hv.1 .left t])
      · have e : ∀ᶠ n in atTop, cut R.birth (R.back (sidePath v .left 0 + sidePath v .right t)) (R.back (sidePath v .left 0 + lowest v .right t))
            (R.back (sidePath v .left 0 + sidePath v .right t)) (R.rate / |sideJump v .right t|) b (Rs n).lo (Rs n).hi = (Rs n).pass v t .right b := by
          filter_upwards [h.same] with n ⟨e1, e2, e3⟩
          unfold Rim.pass cut Rim.back
          dsimp only
          rw [e1, e2, e3]
        refine Near.congr ?_ e
        refine cut_near h.lo h.hi hlt ?_ ?_
        · refine ne_of_lt (lt_of_lt_of_le hu.1 ?_)
          rw [← hub]; exact back_mono hr (by linarith [lowest_nonneg hv.1 .right t])
        · intro he; exact hF.2 rfl (by rw [← he, own_back hr.ne'])

/-- The list which is read at a rim. -/
def list (m : Marks) (R : Rim) (k : ℕ) : ℝ := m R.birth (k + 1)

theorem firstIndex_eq {R : Rim} {l : ℕ → ℝ} {k : ℕ} (h : l k ∈ Ioo R.lo R.hi) (h' : ∀ i < k, l i ∉ Ioo R.lo R.hi) : firstIndex R l = k := by
  have he : ∃ j, l j ∈ Ioo R.lo R.hi := ⟨k, h⟩
  unfold firstIndex
  rw [dite_eq_left he]
  exact (Nat.find_eq_iff he).2 ⟨h, h'⟩

theorem firstIndex_min {R : Rim} {l : ℕ → ℝ} (h : ∃ j, l j ∈ Ioo R.lo R.hi) {i : ℕ} (hi : i < firstIndex R l) : l i ∉ Ioo R.lo R.hi := by
  unfold firstIndex at hi
  rw [dite_eq_left h] at hi
  exact Nat.find_min h hi

/-- What is needed of one sample: `v` the paths, `m` the numbers, `R0` the rim at the start. -/
structure Typical (v : List ℕ → CornerPath) (m : Marks) (R0 : Rim) : Prop where
  path : ∀ a, PathGood (v a)
  ranks : ∀ a, AllRanks (v a)
  aim : ∀ a, list m (rimFrom v [] R0 a) (firstIndex (rimFrom v [] R0 a) (list m (rimFrom v [] R0 a))) ∈
      Ioo (rimFrom v [] R0 a).lo (rimFrom v [] R0 a).hi ∧
    sidePath (v a) .left 0 = (rimFrom v [] R0 a).own (list m (rimFrom v [] R0 a) (firstIndex (rimFrom v [] R0 a) (list m (rimFrom v [] R0 a))))
  free : ∀ a, Free (rimFrom v [] R0 a) (v a)
  ends : ∀ a k, (∀ c, c <+: a → c ≠ a → (rimFrom v [] R0 c).birth = (rimFrom v [] R0 a).birth →
      firstIndex (rimFrom v [] R0 c) (list m (rimFrom v [] R0 c)) ≠ k) →
    list m (rimFrom v [] R0 a) k ≠ (rimFrom v [] R0 a).lo ∧ list m (rimFrom v [] R0 a) k ≠ (rimFrom v [] R0 a).hi

theorem birth_le (v : List ℕ → CornerPath) {R0 : Rim} (h0 : R0.birth = []) (a : List ℕ) : (rimFrom v [] R0 a).birth.length ≤ a.length := by
  induction a using List.reverseRecOn with
  | nil => change R0.birth.length ≤ 0; rw [h0]; exact le_rfl
  | append_singleton a i ih =>
    have e : rimFrom v [] R0 (a ++ [i]) = (rimFrom v [] R0 a).child (v a) i (a ++ [i]) := by simpa using rimFrom_snoc v a [] R0 i
    rw [e]
    unfold Rim.child
    split
    · exact le_rfl
    · split_ifs
      · exact le_rfl
      · unfold Rim.pass; dsimp only; split_ifs
        · exact ih.trans (by simp)
        · exact le_rfl

theorem stable {v : List ℕ → CornerPath} {m : Marks} {R0 : Rim} {Rs : ℕ → Rim} (h : Typical v m R0) (h0 : R0.birth = []) (hr : 0 < R0.rate)
    (hn : Near R0 Rs) (a : List ℕ) :
    0 < (rimFrom v [] R0 a).rate ∧ Near (rimFrom v [] R0 a) (fun n => rimFrom v [] (Rs n) a) ∧
      ∀ c, c <+: a → c ≠ a → (rimFrom v [] R0 c).birth = (rimFrom v [] R0 a).birth →
        ∀ᶠ n in atTop, list m (rimFrom v [] R0 a) (firstIndex (rimFrom v [] R0 c) (list m (rimFrom v [] R0 c))) ∉
          Ioo (rimFrom v [] (Rs n) a).lo (rimFrom v [] (Rs n) a).hi := by
  induction a using List.reverseRecOn with
  | nil =>
    refine ⟨hr, hn, fun c hc hc' => absurd (List.prefix_nil.1 hc) hc'⟩
  | append_singleton a i ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : ∀ R, rimFrom v [] R (a ++ [i]) = (rimFrom v [] R a).child (v a) i (a ++ [i]) := fun R => by simpa using rimFrom_snoc v a [] R i
    obtain ⟨t1, t2⟩ := h.aim a
    have hnear := child_near i2 i1 (h.path a) (h.free a) t1 t2 i (a ++ [i])
    have hstep := child_step i1 (h.path a) (h.ranks a i) (b := a ++ [i]) t2
    have hbl := birth_le v h0
    have hne : ∀ c, c <+: a → (rimFrom v [] R0 c).birth ≠ a ++ [i] := fun c hc he => by
      have h1 := hbl c
      rw [he, List.length_append] at h1
      have := hc.length_le
      simp at h1; omega
    refine ⟨?_, ?_, fun c hc hc' hb => ?_⟩
    · rw [e]
      rcases hstep with h1 | ⟨j, -, -, -, -, h1, -⟩
      · rw [h1]; exact one_pos
      · exact h1
    · simp only [e]; exact hnear
    · have hca : c <+: a := by
        rcases List.prefix_concat_iff.1 hc with h1 | h1
        · exact absurd h1 hc'
        · exact h1
      have hb' : (rimFrom v [] R0 (a ++ [i])).birth = (rimFrom v [] R0 a).birth := by
        rw [e] at hb ⊢
        rcases hstep with h1 | ⟨j, -, h1, -⟩
        · rw [h1] at hb; exact absurd hb (hne c hca)
        · exact h1
      have hchild : ∀ᶠ n in atTop, Ioo (rimFrom v [] (Rs n) (a ++ [i])).lo (rimFrom v [] (Rs n) (a ++ [i])).hi ⊆
            Ioo (rimFrom v [] (Rs n) a).lo (rimFrom v [] (Rs n) a).hi ∧
          list m (rimFrom v [] R0 a) (firstIndex (rimFrom v [] R0 a) (list m (rimFrom v [] R0 a))) ∉
            Ioo (rimFrom v [] (Rs n) (a ++ [i])).lo (rimFrom v [] (Rs n) (a ++ [i])).hi := by
        filter_upwards [i2.same, hnear.same] with n ⟨s1, s2, s3⟩ s4'
        have s4 := s4'.1
        have hu : sidePath (v a) .left 0 = (rimFrom v [] (Rs n) a).own
            (list m (rimFrom v [] R0 a) (firstIndex (rimFrom v [] R0 a) (list m (rimFrom v [] R0 a)))) := by
          rw [t2]; unfold Rim.own; rw [s2, s3]
        rw [e]
        rcases child_step (by rw [s3]; exact i1) (h.path a) (h.ranks a i) (b := a ++ [i]) hu with h1 | ⟨j, -, -, -, -, -, h2, h3, -⟩
        · rw [h1, ← e, hb'] at s4
          exact absurd s4.symm (hne a List.prefix_rfl)
        · exact ⟨h2, h3⟩
      have hl : ∀ k, list m (rimFrom v [] R0 (a ++ [i])) k = list m (rimFrom v [] R0 a) k := fun k => by unfold list; rw [hb']
      by_cases hc2 : c = a
      · subst hc2
        filter_upwards [hchild] with n hn
        rw [hl]; exact hn.2
      · filter_upwards [hchild, i3 c hca hc2 (hb.trans hb')] with n hn h1
        rw [hl]; exact fun h2 => h1 (hn.1 h2)

/-- Finally the first entry has the right number. -/
theorem stable_index {v : List ℕ → CornerPath} {m : Marks} {R0 : Rim} {Rs : ℕ → Rim} (h : Typical v m R0) (h0 : R0.birth = []) (hr : 0 < R0.rate)
    (hn : Near R0 Rs) (a : List ℕ) :
    ∀ᶠ n in atTop, ((rimFrom v [] (Rs n) a).birth = (rimFrom v [] R0 a).birth ∧ (rimFrom v [] (Rs n) a).origin = (rimFrom v [] R0 a).origin ∧
      (rimFrom v [] (Rs n) a).rate = (rimFrom v [] R0 a).rate) ∧
      firstIndex (rimFrom v [] (Rs n) a) (list m (rimFrom v [] (Rs n) a)) = firstIndex (rimFrom v [] R0 a) (list m (rimFrom v [] R0 a)) := by
  obtain ⟨-, h2, h3⟩ := stable h h0 hr hn a
  obtain ⟨t1, -⟩ := h.aim a
  set k := firstIndex (rimFrom v [] R0 a) (list m (rimFrom v [] R0 a)) with hk
  have e1 : ∀ᶠ n in atTop, ∀ i ∈ Finset.range k, list m (rimFrom v [] R0 a) i ∉ Ioo (rimFrom v [] (Rs n) a).lo (rimFrom v [] (Rs n) a).hi := by
    refine (Filter.eventually_all_finset _).2 fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    by_cases hc : ∃ c, c <+: a ∧ c ≠ a ∧ (rimFrom v [] R0 c).birth = (rimFrom v [] R0 a).birth ∧
        firstIndex (rimFrom v [] R0 c) (list m (rimFrom v [] R0 c)) = i
    · obtain ⟨c, c1, c2, c3, c4⟩ := hc
      have := h3 c c1 c2 c3
      rwa [c4] at this
    · have hE := h.ends a i fun c c1 c2 c3 c4 => hc ⟨c, c1, c2, c3, c4⟩
      have hm := firstIndex_min ⟨_, t1⟩ hi
      rcases lt_or_ge (rimFrom v [] R0 a).lo (list m (rimFrom v [] R0 a) i) with h4 | h4
      · have h5 : (rimFrom v [] R0 a).hi < list m (rimFrom v [] R0 a) i := lt_of_le_of_ne (not_lt.1 fun h5 => hm ⟨h4, h5⟩) hE.2.symm
        filter_upwards [h2.hi.eventually_lt_const h5] with n hn hh using lt_asymm hn hh.2
      · filter_upwards [h2.lo.eventually_const_lt (lt_of_le_of_ne h4 hE.1)] with n hn hh using lt_asymm hn hh.1
  filter_upwards [e1, h2.same, h2.lo.eventually_lt_const t1.1, h2.hi.eventually_const_lt t1.2] with n g1 g2 g3 g4
  refine ⟨g2, ?_⟩
  have hl : list m (rimFrom v [] (Rs n) a) = list m (rimFrom v [] R0 a) := by funext i; unfold list; rw [g2.1]
  rw [hl]
  exact firstIndex_eq ⟨g3, g4⟩ fun i hi => g1 i (Finset.mem_range.2 hi)

end CriticalFK.P908
#print axioms CriticalFK.P908.stable_index
