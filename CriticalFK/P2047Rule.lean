import CriticalFK.P2047Sound
import CriticalFK.P2046Goals

/-! P2047: what the rule gives in one scene: every ball is right, and every place gets one which is not in or around a disk that was taken away. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2047
open I01 P1856
open P2046 (Holds grow)

variable {S : Scene}

theorem CutBy.data {S S' : Scene} (h : S.data = S'.data) {k e m : ℕ} (H : CutBy S k e m) : CutBy S' k e m := by
  unfold CutBy at H ⊢; rwa [← h]

theorem Ruled.data (hT : Twins) {S S' : Scene} (hS : Good S) (hS' : Good S') (h : S.data = S'.data) {H : Hint} {a : ℕ × ℕ} {B : RationalBall}
    (hR : Ruled S H a B) : Ruled S' H a B := by
  obtain ⟨l, t, q, h1, h2, h3, h4⟩ := hR
  obtain ⟨hc, ha⟩ := hT S S' hS hS' h a.1
  refine ⟨l, t, q, h1, ha _ _ h2, hc ▸ h3, ?_⟩
  unfold Gives at h4 ⊢
  rcases q with ⟨B₁, _ | ⟨w, e, B₂⟩⟩
  · exact h4
  · obtain ⟨m, h5, h6⟩ := h4; exact ⟨m, h5.data h, h6⟩

theorem mem_rule (hT : Twins) (hS : Good S) {h : Hint} {q : Entry} (hq : q ∈ ruleOf h S.data) :
    ∃ B, q = (q.1,grow B) ∧ Ruled S h q.1 B := by
  have H : ∃ S', Good S' ∧ S'.data = S.data := ⟨S, hS, rfl⟩
  unfold ruleOf at hq
  rw [dite_eq_left H] at hq
  obtain ⟨a, -, h2⟩ := List.mem_flatMap.1 hq
  obtain ⟨B, -, h4⟩ := List.mem_filterMap.1 h2
  split_ifs at h4 with h5
  obtain rfl := Option.some.inj h4
  exact ⟨B, rfl, h5.data hT H.choose_spec.1 hS H.choose_spec.2⟩

theorem gives_ball {S : Scene} {k l : ℕ} {q : Mark} {B : RationalBall} (h : Gives S k l q B) : B ∈ q.balls := by
  rcases q with ⟨B₁, _ | ⟨w, e, B₂⟩⟩
  · obtain rfl : B = B₁ := h; simp [Mark.balls]
  · obtain ⟨m, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := h <;> simp [Mark.balls]

theorem to_rule (hT : Twins) (hH : Held) (hS : Good S) {h : Hint} {a : ℕ × ℕ} {B : RationalBall} (hR : Ruled S h a B) :
    (a,grow B) ∈ ruleOf h S.data := by
  have H : ∃ S', Good S' ∧ S'.data = S.data := ⟨S, hS, rfl⟩
  unfold ruleOf
  rw [dite_eq_left H]
  have h1 := hR.data hT hS H.choose_spec.1 H.choose_spec.2.symm
  obtain ⟨l, t, q, h2, h3, -, h5⟩ := id h1
  refine List.mem_flatMap.2 ⟨a, (hH _ H.choose_spec.1.1 _ _ _ h3).1, List.mem_filterMap.2 ⟨B, List.mem_flatMap.2 ⟨_, h2, gives_ball h5⟩, ?_⟩⟩
  rw [ite_eq_left h1]

/-- **The balls of the rule are right**, if the marks are right and tiles are small. -/
theorem rule_right (hT : Twins) (hH : Held) (hS : Good S) {h : Hint} (hpos : ∀ a ∈ h.2.2, ∀ B ∈ a.2.balls, 0 < B.2.2)
    (hs : ∀ a ∈ h.2.2, ∀ l B, InPart h.2.1 a.1.2 (count S a.1.1) l → Gives S a.1.1 l a.2 B → drawn S a.1.1 l (l + 1) ⊆ Metric.closedBall (rationalCenter B) (3 / 2 * B.2.2))
    (hf : ∀ a ∈ h.2.2, ∀ B ∈ a.2.balls, ∀ t, ∀ p ∈ S.tile (S03.seam S.map t), ∃ p' ∈ S.tile t, dist p p' ≤ (B.2.2 : ℝ) / 2) :
    ∀ q ∈ ruleOf h S.data, Holds S q := by
  intro q hq
  obtain ⟨B, h1, l, t, mk, h2, h3, h4, h5⟩ := mem_rule hT hS hq
  have hb := gives_ball h5
  have hB := hpos _ h2 B hb
  have hr : (q.2.2.2 : ℝ) / 2 = 2 * B.2.2 := by rw [h1]; simp only [grow]; push_cast; ring
  have hc : rationalCenter q.2 = rationalCenter B := by rw [h1]; rfl
  have hB' : (0:ℝ) < B.2.2 := by exact_mod_cast hB
  refine ⟨by rw [h1]; change (0:ℚ) < 4 * B.2.2; linarith, fun b => ?_⟩
  rw [hr, hc]
  unfold Scene.spot
  cases hv : S.flag (q.1.1,q.1.2,b) with
  | none => simp
  | some u =>
    rw [P2046.flag_half] at hv
    obtain ⟨t', ht, hu⟩ := Option.map_eq_some_iff.1 hv
    have h6 := ((hH S hS.1 _ _ _ h3).2 t' ht).1.trans (hs _ h2 l B h4 h5)
    rw [Option.map_some, Option.getD_some]
    cases b
    · simp only [Bool.false_eq_true, ite_false] at hu
      subst hu
      exact h6.trans (Metric.closedBall_subset_closedBall (by linarith))
    · simp only [ite_true] at hu
      subst hu
      intro p hp
      obtain ⟨p', h7, h8⟩ := hf _ h2 B hb t' p hp
      have h9 := Metric.mem_closedBall.1 (h6 h7)
      rw [Metric.mem_closedBall]
      linarith [dist_triangle p p' (rationalCenter B)]

/-- Every cell is in a part. -/
theorem part_of {M L l : ℕ} (hM : 0 < M) (hl : l < L) : ∃ t < M, InPart M t L l := by
  have hM' : (M : ℝ) ≠ 0 := by positivity
  have h : ∃ t : ℕ, l < ⌊((((t : ℚ)+1)/M : ℚ) : ℝ) * L⌋₊ := ⟨M - 1, by
    have : ((((M - 1 : ℕ) : ℚ)+1)/M : ℚ) = 1 := by
      rw [Nat.cast_sub hM, Nat.cast_one, sub_add_cancel, div_self (by exact_mod_cast hM.ne')]
    rw [this]; simpa using hl⟩
  refine ⟨Nat.find h, ?_, ?_, Nat.find_spec h⟩
  · have : Nat.find h ≤ M - 1 := Nat.find_min' h (by
      have : ((((M - 1 : ℕ) : ℚ)+1)/M : ℚ) = 1 := by
        rw [Nat.cast_sub hM, Nat.cast_one, sub_add_cancel, div_self (by exact_mod_cast hM.ne')]
      rw [this]; simpa using hl)
    omega
  · by_contra hc
    rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
    · rw [h0] at hc; simp at hc
    · refine Nat.find_min h (Nat.sub_lt h0 one_pos) ?_
      have : (((Nat.find h - 1 : ℕ) : ℚ) + 1) = (Nat.find h : ℚ) := by rw [Nat.cast_sub h0]; simp
      rw [this]; exact not_le.1 hc

theorem le_sum {h : Hint} {a : (ℕ × ℕ) × Mark} (ha : a ∈ h.2.2) : a.2.next ≤ bound h :=
  (List.single_le_sum (l := h.2.2.map fun q => q.2.next) (by simp) _ (List.mem_map_of_mem (f := fun q => q.2.next) ha)).trans (Nat.le_add_left _ _)

/-- **The places found by the rule.** -/
theorem located (hP : Placed) (hT : Twins) (hH : Held) (hS : Good S) {n : ℕ} {h : Hint} {v : View} (hv : v.1 = S.data.1) (H : Fits n h v)
    (hc : ∀ a ∈ h.2.2, ∀ r ∈ a.2.2, ∃ m, CutBy S a.1.1 r.2.1 m) (hr : ∀ q ∈ ruleOf h S.data, Holds S q) (Z : Set ℂ) :
    S.Located (1 / (n + 1)) Z (fun i n => ∀ e < bound h, ¬ InDisk e S i n ∧ ¬ OnRing e S i n) (ruleOf h S.data) := by
  refine ⟨fun q hq b => ((hr q hq).2 b).trans (Metric.closedBall_subset_ball ?_), fun k n hQ hN => ?_⟩
  · have : (0 : ℝ) < q.2.2.2 := by exact_mod_cast (hr q hq).1
    linarith
  obtain ⟨b, hN⟩ := hN
  have hs : ∃ u, S.flag (k,n,b) = some u := by
    cases hf : S.flag (k,n,b) with
    | some u => exact ⟨u, rfl⟩
    | none => simp [Scene.Near, Scene.spot, hf] at hN
  obtain ⟨u, hu⟩ := hs
  rw [P2046.flag_half] at hu
  obtain ⟨t', ht, -⟩ := Option.map_eq_some_iff.1 hu
  rcases hP S hS.1 k n t' ht with ⟨r, h1, h2⟩ | ⟨l, κ, h1, h2, ⟨d, h3⟩, h4⟩
  · refine absurd h2 (hQ r ?_).1
    have := H.ends r (by rw [hv, h1]; simp)
    exact this.trans_le (Nat.le_add_right _ _)
  obtain ⟨t, ht1, ht2⟩ := part_of H.parts h2
  obtain ⟨q, hq⟩ := H.full k κ d (by rw [hv]; exact h3) h4 t ht1
  have hball := (H.good _ hq).2
  obtain ⟨B, hB⟩ : ∃ B, Gives S k l q B := by
    rcases q with ⟨B₁, _ | ⟨w, e, B₂⟩⟩
    · exact ⟨B₁, rfl⟩
    · obtain ⟨m, hm⟩ := hc _ hq _ rfl
      rcases Nat.lt_trichotomy l m with h5 | rfl | h5
      · exact ⟨B₁, m, hm, .inl ⟨h5, rfl⟩⟩
      · have he : e < bound h := Nat.lt_of_lt_of_le (by simp [Mark.next]) (le_sum hq)
        rcases ((hH S hS.1 _ _ _ h1).2 t' ht).2 e hm with h6 | h6
        · exact absurd h6 (hQ e he).1
        · exact absurd h6 (hQ e he).2
      · exact ⟨B₂, m, hm, .inr ⟨h5, rfl⟩⟩
  refine ⟨_, to_rule hT hH hS (a := (k,n)) (B := B) ⟨l, t, q, hq, h1, ht2, hB⟩, rfl, ?_⟩
  have := (hball B (gives_ball hB)).2
  simp only [grow]; push_cast; exact this

end CriticalFK.P2047
