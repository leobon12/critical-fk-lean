import CriticalFK.P909Calm
import CriticalFK.P907End
import CriticalFK.P488Level

/-! P1233: one sample. Words which are near to a limit path in the sense of `PathNearLate` and have no unbalanced macroscopic ring have
matched steps for all jumps, and all their other pieces are small (`P488.Good`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P1233
open F14 hiding Word
open S08 P488

variable {k : ℕ → ℕ} {q : ℕ → Word} {v : S07.CornerPath}

/-- Finally no unbalanced macroscopic ring. -/
def CalmWords (k : ℕ → ℕ) (q : ℕ → Word) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (s : Side) (runs : List ℕ), Step.face s runs ∈ (q n).2 →
    (δ * k n ≤ runs.length ∨ δ * k n ≤ runs.sum) → ¬ RingDiscrepancy runs ε

def NearWords (k : ℕ → ℕ) (q : ℕ → Word) (v : S07.CornerPath) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, S48.PathNearLate ε (k n) (q n).1 (q n).2 v

theorem preterminal (hN : NearWords k q v) (hv : Ends v) :
    PreterminalJ1 (fun n => sequencePath (k n) (q n).1 (S48.asSequence (q n).2)) v := by
  intro h hh ε hε
  have h1 : (h : ℝ) < v.1.toReal := by
    rw [← ENNReal.coe_toReal]; exact (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hv.2.1.ne).2 hh
  filter_upwards [hN _ (lt_min hε (sub_pos.2 h1))] with n ⟨⟨t, _, h2, _, l, h3, _⟩, _⟩
  have h4 : h ≤ t := by
    have := h2.trans_le (min_le_right _ _)
    exact_mod_cast (by linarith : (h : ℝ) ≤ t)
  exact ⟨l, fun s hs => (h3 s (hs.trans h4)).1.trans_le (min_le_left _ _),
    fun s hs => (h3 s (hs.trans h4)).2.trans_le (min_le_left _ _)⟩

theorem full_discrepancy {r : List ℕ} {ε : ℝ} (h : ¬ RingDiscrepancy r ε) (hr : 0 < r.length) :
    |(r.sum : ℝ) - r.length| ≤ ε * r.length := by
  have h1 : ¬ |((r.take r.length).sum : ℝ) / r.length - (r.length : ℝ) / r.length| > ε := fun h2 => h ⟨_, le_rfl, h2⟩
  have h0 : (0 : ℝ) < r.length := by exact_mod_cast hr
  rw [List.take_length, not_lt, ← sub_div, abs_div, abs_of_pos h0, div_le_iff₀ h0] at h1
  exact h1

/-- No thick rings at all. -/
theorem thin (hC : CalmWords k q) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, 0 < k n → ∀ x ∈ (q n).2, ¬ BadRing ⌈δ * k n⌉₊ x := by
  filter_upwards [hC δ hδ (1 / 8) (by norm_num)] with n hn hk x hx hb
  cases x with
  | bridge => exact hb
  | face s r =>
    obtain ⟨h1, h2⟩ := hb
    have h3 : δ * k n ≤ r.sum := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hr : 0 < r.length := by
      rcases r with _ | ⟨a, r⟩
      · have : 0 < δ * k n := by positivity
        simp only [List.sum_nil, Nat.cast_zero] at h3
        linarith
      · simp
    have h4 := (abs_le.1 (full_discrepancy (hn s r hx (.inr h3)) hr)).2
    have h5 : (8 * r.length : ℝ) ≤ 7 * r.sum := by exact_mod_cast h2
    have h6 : (0 : ℝ) < r.length := by exact_mod_cast hr
    linarith

/-- Every jump has near steps. -/
theorem exists_near (hk : Tendsto k atTop atTop) (hq : ∀ n, (runLengths (q n).1 (q n).2).isSome) (hv : Ends v) (hN : NearWords k q v)
    (hC : CalmWords k q) {t : ℝ≥0} {a : S07.Side} (hj : S07.IsJump v (t, a)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ i, S48.JumpNear ε (k n) (q n).1 (q n).2 i v t a := by
  obtain ⟨side, rfl⟩ := exists_side a
  set J := S07.sideJump v (continuumSide side) t with hJd
  have hJ : 0 < |J| := abs_pos.2 hj.2.2
  obtain ⟨η, hη, e1, e2, e3⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ε / 8 ∧ η ≤ |J| / 8 ∧ η ≤ 1 / 8 :=
    ⟨min (ε / 8) (min (|J| / 8) (1 / 8)), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hρ : 0 < min ε (ε / (4 * (|J| + 1))) := by positivity
  have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  filter_upwards [preterminal hN hv t hj.2.1 η hη, hC (|J| / 2) (half_pos hJ) _ hρ, hk.eventually_gt_atTop 1,
    (hkR.const_div_atTop 2).eventually (gt_mem_nhds hη)] with n ⟨l, hl, hd⟩ hc h1 h2k
  have hP : (1 : ℝ) < k n := by exact_mod_cast h1
  have hP0 : (0 : ℝ) < k n := by linarith
  obtain ⟨i, s, c, g1, g2, g3, g4, g5, g6⟩ := P163.approximate_length_jump hP (q n).1 (S48.asSequence (q n).2) v side hj.1
    (fun i hi => by
      obtain ⟨c, hc⟩ := take_some (hq n) i
      have hi' : i ≤ (q n).2.length := by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hi
        exact (List.getElem?_eq_some_iff.1 hx).1.le
      exact ⟨c, by rw [before_word _ _ hi']; exact hc⟩)
    l (hl t le_rfl).le (fun s hs => (hd s hs).le) (by linarith)
  have g1' : (q n).2[i]? = some s := g1
  have hsgn : SignType.sign (s.increment : ℝ) = SignType.sign J := by
    have h3 := abs_le.1 g5
    rcases lt_or_gt_of_ne hj.2.2 with hneg | hpos
    · have hneg' : J < 0 := hneg
      rw [abs_of_neg hneg'] at e2
      have h4 : (s.increment : ℝ) / k n < 0 := by linarith [h3.2]
      rw [sign_neg hneg', sign_neg]
      by_contra h5
      exact absurd (div_nonneg (not_lt.1 h5) hP0.le) (not_le.2 h4)
    · have hpos' : 0 < J := hpos
      rw [abs_of_pos hpos'] at e2
      have h4 : 0 < (s.increment : ℝ) / k n := by linarith [h3.1]
      rw [sign_pos hpos', sign_pos]
      by_contra h5
      exact absurd (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h5) hP0.le) (not_le.2 h4)
  have g5' : |(s.increment : ℝ) / k n - J| ≤ 2 * η := g5
  -- the ring is balanced, therefore the perimeter of the piece is right
  have hring : abs ((s.child : ℝ) / k n - |J|) < ε ∧
      match (generalizing := false) s with | .bridge _ _ => True | .face _ runs => ¬ RingDiscrepancy runs ε := by
    cases s with
    | bridge b j =>
      refine ⟨?_, trivial⟩
      have h3 : ((Step.bridge b j).increment : ℝ) / k n = -((j : ℝ) / k n) - 2 / k n := by
        simp only [Step.increment]; push_cast; ring
      rw [h3] at g5'
      have h4 : (0 : ℝ) ≤ (j : ℝ) / k n := by positivity
      have h5 := abs_le.1 g5'
      have hJn : J < 0 := by
        by_contra hn
        rw [abs_of_nonneg (not_lt.1 hn)] at e2 hJ
        have : 0 < 2 / (k n : ℝ) := by positivity
        linarith [h5.1]
      simp only [Step.child]
      rw [abs_of_neg hJn, abs_lt]
      have : 0 < 2 / (k n : ℝ) := by positivity
      constructor <;> linarith [h5.1, h5.2]
    | face b r =>
      have h3 : ((Step.face b r).increment : ℝ) / k n = (r.length : ℝ) / k n - 2 / k n := by
        simp only [Step.increment]; push_cast; ring
      rw [h3] at g5'
      have h4 : (0 : ℝ) ≤ (r.length : ℝ) / k n := by positivity
      have h5 := abs_le.1 g5'
      have hJp : 0 < J := by
        by_contra hn
        rw [abs_of_nonpos (not_lt.1 hn)] at e2 hJ
        linarith [h5.2]
      rw [abs_of_pos hJp] at e2 hJ hc ⊢
      have h6 : J / 2 * k n ≤ r.length := by
        rw [← le_div_iff₀ hP0]
        have : 0 < 2 / (k n : ℝ) := by positivity
        linarith [h5.1]
      have h7 := hc b r (List.mem_of_getElem? g1') (.inl h6)
      have h8 : 0 < r.length := by
        have : (0 : ℝ) < r.length := lt_of_lt_of_le (by positivity) h6
        exact_mod_cast this
      refine ⟨?_, fun h9 => h7 (P909.discrepancy_mono (min_le_left _ _) h9)⟩
      have h9 := full_discrepancy h7 h8
      have h10 : |(r.sum : ℝ) / k n - (r.length : ℝ) / k n| ≤ ε / 4 := by
        rw [← sub_div, abs_div, abs_of_pos hP0, div_le_iff₀ hP0]
        refine h9.trans ?_
        have h11 : (r.length : ℝ) ≤ (J + 1) * k n := by
          rw [← div_le_iff₀ hP0]; linarith [h5.2]
        calc _ ≤ ε / (4 * (J + 1)) * ((J + 1) * k n) := mul_le_mul (min_le_right _ _) h11 (by positivity) (by positivity)
          _ = ε / 4 * k n := by field_simp
      have h12 := abs_le.1 h10
      simp only [Step.child]
      rw [abs_lt]
      have : 0 < 2 / (k n : ℝ) := by positivity
      constructor <;> linarith [h5.1, h5.2, h12.1, h12.2]
  exact ⟨i, s, c, g1', g2, by rw [g3], hsgn, lt_of_le_of_lt g4 (by linarith), lt_of_le_of_lt g5' (by linarith), hring.1,
    by rw [g3]; exact lt_of_le_of_lt g6 (by linarith), hring.2⟩

/-- One sequence of steps which is near at all scales. -/
theorem diagonal {A : ℕ → ℕ → ℕ → Prop} (h : ∀ m n i, A (m + 1) n i → A m n i) (h' : ∀ m, ∀ᶠ n in atTop, ∃ i, A m n i) :
    ∃ s : ℕ → ℕ, ∀ m, ∀ᶠ n in atTop, A m n (s n) := by
  obtain ⟨σ, -, hσ⟩ := exists_choice (Z := Unit) (A := fun m n i => {_u | A m n i}) fun _ _ _ => .of_discrete
  exact ⟨fun n => σ n (), hσ (fun _ => ()) h h'⟩

theorem exists_steps_near (hk : Tendsto k atTop atTop) (hq : ∀ n, (runLengths (q n).1 (q n).2).isSome) (hv : Ends v)
    (hN : NearWords k q v) (hC : CalmWords k q) {t : ℝ≥0} {a : S07.Side} (hj : S07.IsJump v (t, a)) :
    ∃ s : ℕ → ℕ, ∀ ε > 0, ∀ᶠ n in atTop, S48.JumpNear ε (k n) (q n).1 (q n).2 (s n) v t a := by
  obtain ⟨s, hs⟩ := diagonal (A := fun m n i => S48.JumpNear (ep m) (k n) (q n).1 (q n).2 i v t a)
    (fun m n i h => JumpNear.mono (by unfold ep; push_cast; gcongr; linarith) h) fun m => exists_near hk hq hv hN hC hj (ep_pos m)
  refine ⟨s, fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact (hs m).mono fun n hn => JumpNear.mono hm.le hn

theorem marked_of (hk : Tendsto k atTop atTop) (hq : ∀ n, (runLengths (q n).1 (q n).2).isSome) (hv : Ends v)
    (hN : NearWords k q v) (hC : CalmWords k q) :
    MarkedPreterminal (fun n => (k n : ℝ)) (fun n => (q n).1) (fun n => S48.asSequence (q n).2) v := by
  refine ⟨preterminal hN hv, fun t side hj => ?_⟩
  obtain ⟨s, hs⟩ := exists_steps_near hk hq hv hN hC hj
  have h (n : ℕ) : ∃ (x : Step) (c : SideLengths), ∀ ε, S48.JumpNear ε (k n) (q n).1 (q n).2 (s n) v t (continuumSide side) →
      (q n).2[s n]? = some x ∧ beforeLengths (q n).1 (S48.asSequence (q n).2) (s n) = some c := by
    by_cases h : ∃ ε, S48.JumpNear ε (k n) (q n).1 (q n).2 (s n) v t (continuumSide side)
    · obtain ⟨ε, x, c, h1, h2, -⟩ := h
      exact ⟨x, c, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨.bridge .left 0, ⟨0, 0⟩, fun ε h' => absurd ⟨ε, h'⟩ h⟩
  choose x c hxc using h
  have key : ∀ ε > 0, ∀ᶠ n in atTop, (q n).2[s n]? = some (x n) ∧ beforeLengths (q n).1 (S48.asSequence (q n).2) (s n) = some (c n) ∧
      continuumSide (x n).side = continuumSide side ∧
      SignType.sign ((x n).increment : ℝ) = SignType.sign (S07.sideJump v (continuumSide side) t) ∧
      |stepTime (k n) (s n) - t| < ε ∧ |((x n).increment : ℝ) / k n - S07.sideJump v (continuumSide side) t| < ε ∧
      abs (((x n).child : ℝ) / k n - abs (S07.sideJump v (continuumSide side) t)) < ε ∧
      |((c n).get (x n).side : ℝ) / k n - S07.sideLeft v (continuumSide side) t| < ε ∧
      match x n with | .bridge _ _ => True | .face _ runs => ¬ RingDiscrepancy runs ε := by
    intro ε hε
    filter_upwards [hs ε hε] with n hn
    obtain ⟨a1, a2⟩ := hxc n ε hn
    obtain ⟨y, d, b1, b2, b3⟩ := hn
    obtain rfl := Option.some.inj (a1.symm.trans b1)
    obtain rfl := Option.some.inj (a2.symm.trans b2)
    exact ⟨b1, b2, b3⟩
  have hside : ∀ {a b : Side}, continuumSide a = continuumSide b → a = b := by
    intro a b h; cases a <;> cases b <;> simp_all [continuumSide]
  refine ⟨s, x, c, (key 1 one_pos).mono fun n h => ⟨h.1, h.2.1, hside h.2.2.1, h.2.2.2.1⟩, ?_, ?_, ?_, ?_,
    fun ε hε => (key ε hε).mono fun n h => h.2.2.2.2.2.2.2.2⟩
  · exact Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun n h => h.2.2.2.2.1
  · exact Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun n h => h.2.2.2.2.2.1
  · exact Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun n h => h.2.2.2.2.2.2.1
  · exact Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun n h => by
      have h1 := h.2.2.2.2.2.2.2.1
      rwa [hside h.2.2.1] at h1

/-- From the time `tm (a+1) b` on the side sums stay small. -/
theorem sums_small (hk : Tendsto k atTop atTop) (hN : NearWords k q v) {l a b : ℕ} (hQ : Quiet l a b v) :
    ∀ᶠ n in atTop, ∀ i c, (tm (a + 1) b : ℝ) < stepTime (k n) i → ∀ j ≥ i, runLengths (q n).1 ((q n).2.take j) = some c →
      (c.perimeter : ℝ) < ep l * k n := by
  have h01 : (0 : ℝ) < tm (a + 1) b - tm a b := sub_pos.2 (by exact_mod_cast tm_lt a b)
  have hp := ep_pos l
  obtain ⟨η, hη, e1, e2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ep l / 16 ∧ η ≤ (tm (a + 1) b - tm a b) / 4 :=
    ⟨min (ep l / 16) ((tm (a + 1) b - tm a b) / 4), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  filter_upwards [hN η hη, (mesh_tendsto hk).eventually (gt_mem_nhds hη), (hkR.const_div_atTop 2).eventually (gt_mem_nhds hη),
    hk.eventually_gt_atTop 1] with n ⟨⟨h, h1, _, _, L, h2, h3⟩, _⟩ hm h2k hk1 i c hi j hij hc
  have hP : (1 : ℝ) < k n := by exact_mod_cast hk1
  have hP0 : (0 : ℝ) < k n := by linarith
  have ha := P163.clock_pos hP
  have hτ := P163.clockMesh_pos hP
  have hτ' : (P163.clockMesh (k n) : ℝ) = 1 / F05.peelingTime (k n) := Real.coe_toNNReal _ (by positivity)
  rcases le_total ((L h : ℝ) * F05.peelingTime (k n)) j with hj | hj
  · refine (h3 j c hj hc).trans_le ?_
    gcongr; linarith
  · let s : ℝ≥0 := j * P163.clockMesh (k n)
    have hs : (s : ℝ) = stepTime (k n) j - 1 / F05.peelingTime (k n) := by
      simp only [s, NNReal.coe_mul, NNReal.coe_natCast, hτ', stepTime]; ring
    have hs2 : s ≤ L h := by
      rw [← NNReal.coe_le_coe]
      simp only [s, NNReal.coe_mul, NNReal.coe_natCast, hτ']
      rw [mul_one_div, div_le_iff₀ ha]; exact hj
    have hfl : ⌊s / P163.clockMesh (k n)⌋₊ = j := by rw [mul_div_cancel_right₀ _ hτ.ne']; exact Nat.floor_natCast _
    have hu : L.symm s ≤ h := by rw [← L.le_iff_le, L.apply_symm_apply]; exact hs2
    obtain ⟨g1, g2⟩ := h2 _ hu
    rw [L.apply_symm_apply] at g1 g2
    have h5 := stepTime_mono hP hij
    have h6 : tm a b ≤ L.symm s := by
      rw [← NNReal.coe_le_coe]
      linarith [(abs_lt.1 g1).2]
    have h7 := (abs_le.1 (hQ.2.all h6 ((ENNReal.coe_le_coe.2 hu).trans_lt h1))).2
    have h8 := (abs_le.1 (sum_word hP (c := c) (by rw [hfl]; exact hc) g2)).2
    rw [← div_lt_iff₀ hP0]
    linarith

theorem not_lates (hk : Tendsto k atTop atTop) (hq : ∀ n, (runLengths (q n).1 (q n).2).isSome) (hN : NearWords k q v)
    (hC : CalmWords k q) {l a b : ℕ} (hQ : Quiet l a b v) : ∀ᶠ n in atTop, ¬ Lates l a b (k n) (q n) := by
  have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  filter_upwards [sums_small hk hN hQ, thin hC (ep_pos l), hk.eventually_gt_atTop 0,
    (hkR.const_mul_atTop (ep_pos l)).eventually_ge_atTop 1] with n h1 h2 h3 h4 ⟨i, p, hp, hi, hbig⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hq n)
  rcases children_cases hc hp with ⟨x, hx, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨d, e, g1, g2, g3⟩ := word_split hc hx
    refine absurd (child_lt g2 (h1 i d hi i le_rfl g1) (h1 i e hi (i + 1) (Nat.le_succ i) g3) ?_ (h2 h3 x (List.mem_of_getElem? hx)))
      (not_lt.2 hbig)
    have := (Nat.ceil_lt_add_one (a := ep l * k n) (by linarith)).le
    linarith
  · have := h1 _ c hi _ le_rfl (by rw [List.take_length]; exact hc)
    linarith

/-- **All about one sequence of words.** -/
theorem good_of (hk : Tendsto k atTop atTop) (hq : ∀ n, (runLengths (q n).1 (q n).2).isSome) (hv : Ends v) (hN : NearWords k q v)
    (hC : CalmWords k q) : ∃ σ : ℕ → ℕ → Word × S07.CornerPath → ℕ, P488.Good k σ (q, v) := by
  have hM := marked_of hk hq hv hN hC
  obtain ⟨σ, -, hσ⟩ := exists_steps k
  have hs := hσ q v hM
  refine ⟨σ, hq, hM, fun ε hε => (hN ε hε).mono fun n h => h.near, hs, fun ε hε => ?_⟩
  refine late_clause hk hq hv hM.1 (σ := fun n m => σ n m (q n, v)) hs (fun l => ?_) (fun l a b hQ => not_lates hk hq hN hC hQ) hε
  filter_upwards [thin hC (ep_pos l), hk.eventually_gt_atTop 0] with n h1 h2 ⟨i, _, x, hx, hb⟩
  exact h1 h2 x (List.mem_of_getElem? hx) hb

end CriticalFK.P1233
#print axioms CriticalFK.P1233.good_of
