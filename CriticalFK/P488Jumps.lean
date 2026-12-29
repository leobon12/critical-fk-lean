import CriticalFK.P488Children
import CriticalFK.P163LengthJumps
import CriticalFK.P156Jumps
import CriticalFK.S48DefsNear

/-! P488: one path. Every jump of the limit path has near steps, near steps of different jumps are different, and every
early step with a large increment is the near step of a large jump. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P488
open F14 S08

lemma exists_side (a : S07.Side) : ∃ s : Side, continuumSide s = a := by
  cases a
  · exact ⟨.left, rfl⟩
  · exact ⟨.right, rfl⟩

lemma JumpNear.mono {ε ε' : ℝ} (h : ε ≤ ε') {k : ℕ} {b : SideLengths} {w : List Step} {i : ℕ}
    {v : S07.CornerPath} {t : ℝ≥0} {a : S07.Side} (hn : S48.JumpNear ε k b w i v t a) :
    S48.JumpNear ε' k b w i v t a := by
  obtain ⟨s, c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hn
  refine ⟨s, c, h1, h2, h3, h4, h5.trans_le h, h6.trans_le h, h7.trans_le h, h8.trans_le h, ?_⟩
  cases s with
  | bridge => trivial
  | face a r => exact fun ⟨i, hi, h10⟩ => h9 ⟨i, hi, h.trans_lt h10⟩

/-- Every jump has near steps. -/
theorem match_near {k : ℕ → ℕ} {q : ℕ → Word} {v : S07.CornerPath}
    (hM : MarkedPreterminal (fun n => (k n : ℝ)) (fun n => (q n).1) (fun n => S48.asSequence (q n).2) v)
    {t : ℝ≥0} {a : S07.Side} (hj : S07.IsJump v (t, a)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ i, S48.JumpNear ε (k n) (q n).1 (q n).2 i v t a := by
  obtain ⟨s, rfl⟩ := exists_side a
  obtain ⟨i, x, c, h1, h2, h3, h4, h5, h6⟩ := hM.2 t s hj
  have near : ∀ {f : ℕ → ℝ} {l : ℝ}, Tendsto f atTop (𝓝 l) → ∀ᶠ n in atTop, |f n - l| < ε := fun h =>
    (h.eventually (Metric.ball_mem_nhds _ hε)).mono fun n hn => hn
  filter_upwards [h1, near h2, near h3, near h4, near h5, h6 ε hε] with n ⟨e1, e2, e3, e4⟩ e5 e6 e7 e8 e9
  refine ⟨i n, x n, c n, e1, e2, by rw [e3], e4, e5, e6, e7, by rw [e3]; exact e8, e9⟩

lemma floor_path_left' {E : Type*} [TopologicalSpace E] [T2Space E] {τ : ℝ≥0} (hτ : 0 < τ) (x : ℕ → E) (i : ℕ) :
    Function.leftLim (fun s : ℝ≥0 => x ⌊s / τ⌋₊) (((i : ℝ≥0) + 1) * τ) = x i := by
  obtain ⟨j, h1, h2, h3⟩ := P163.floor_path_left hτ (t := ((i : ℝ≥0) + 1) * τ) (by positivity) x
  have h4 : (j : ℝ≥0) < i + 1 := lt_of_mul_lt_mul_right h1 zero_le
  have h5 : (i : ℝ≥0) + 1 ≤ j + 1 := le_of_mul_le_mul_right h2 hτ
  have h6 : j < i + 1 := by exact_mod_cast h4
  have h7 : i + 1 ≤ j + 1 := by exact_mod_cast h5
  rw [h3, show j = i by omega]

/-- A step before the time `l h` is a jump of the limit path up to `2 η`. -/
theorem step_jump {P : ℝ} (hP : 1 < P) {b : SideLengths} {w : List Step} {v : S07.CornerPath} {l : ℝ≥0 ≃o ℝ≥0}
    {h : ℝ≥0} {η : ℝ} (hl : ∀ t ≤ h, |(l t : ℝ) - t| < η)
    (hd : ∀ t ≤ h, dist (vectorEval (sequencePath P b (S48.asSequence w)) (l t)) (v.2.val t) < η)
    {i : ℕ} {x : Step} (hx : w[i]? = some x) (hi : stepTime P i ≤ l h) :
    ∃ t : ℝ≥0, 0 < t ∧ t ≤ h ∧ (l t : ℝ) = stepTime P i ∧ |stepTime P i - t| < η ∧
      |(x.increment : ℝ) / P - S07.sideJump v (continuumSide x.side) t| ≤ 2 * η := by
  have hτ := P163.clockMesh_pos hP
  have ha := P163.clock_pos hP
  have hτ' : (P163.clockMesh P : ℝ) = 1 / F05.peelingTime P := Real.coe_toNNReal _ (by positivity)
  let T : ℝ≥0 := ((i : ℝ≥0) + 1) * P163.clockMesh P
  have hT : (T : ℝ) = stepTime P i := by
    simp only [T, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, hτ', stepTime]; ring
  have hT0 : 0 < T := by positivity
  obtain ⟨t, ht⟩ := l.surjective T
  have h1 : 0 < t := by
    rw [← l.lt_iff_lt, ht]
    refine lt_of_le_of_lt (le_of_eq ?_) hT0
    exact l.map_bot
  have h2 : t ≤ h := by rw [← l.le_iff_le, ht, ← NNReal.coe_le_coe, hT]; exact hi
  refine ⟨t, h1, h2, by rw [ht, hT], by rw [← hT, ← ht]; exact hl t h2, ?_⟩
  let f := P163.pathSide (sequencePath P b (S48.asSequence w)) x.side
  let g := S07.sidePath v (continuumSide x.side)
  have hfg : ∀ s ≤ t, |f (l s) - g s| ≤ η := fun s hs => (P165.side_le_dist _ _ _).trans (hd s (hs.trans h2)).le
  have h3 := P163.timeChange_left_close (P163.pathSide_cadlag _ _) (P165.side_cadlag v _) l h1 hfg
  have h4 := hfg t le_rfl
  have ef : f = fun s => P163.sideValues P b (S48.asSequence w) x.side ⌊s / P163.clockMesh P⌋₊ := P163.pathSide_floor hP _ _ _
  have e1 : f (l t) = P163.sideValues P b (S48.asSequence w) x.side (i + 1) := by
    rw [ef, ht]; dsimp only
    rw [mul_div_cancel_right₀ _ hτ.ne']
    congr 1
    exact_mod_cast Nat.floor_natCast (R := ℝ≥0) (i + 1)
  have e2 : Function.leftLim f (l t) = P163.sideValues P b (S48.asSequence w) x.side i := by
    rw [ef, ht]; exact floor_path_left' hτ _ i
  have e3 := P163.sideValues_succ P b (S48.asSequence w) x.side i
  have e4 : sequenceMove (S48.asSequence w) i = forgetStep x := by simp [sequenceMove, S48.asSequence, hx]
  rw [e4, ite_eq_left (show (forgetStep x).1 = x.side from rfl)] at e3
  change _ = (x.increment : ℝ) / P at e3
  change |Function.leftLim f (l t) - Function.leftLim g t| ≤ η at h3
  have e5 : S07.sideJump v (continuumSide x.side) t = g t - Function.leftLim g t := rfl
  rw [← e3, ← e1, ← e2, e5]
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

lemma big_finite (v : S07.CornerPath) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    {j : ℝ≥0 × S07.Side | 0 < j.1 ∧ j.1 ≤ T ∧ ε ≤ |S07.sideJump v j.2 j.1|}.Finite := by
  have : Finite S07.Side := Finite.of_injective S07.toBool (by intro a b h; cases a <;> cases b <;> simp_all [S07.toBool])
  refine ((P156.bigTimes_finite v.2 T hε).prod (Set.finite_univ (α := S07.Side))).subset ?_
  rintro ⟨t, a⟩ ⟨h1, h2, h3⟩
  refine ⟨⟨h1, h2, h3.trans ?_⟩, mem_univ _⟩
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h1⟩
  have h4 := v.2.2.tendsto_nhdsLT_leftLim t
  have h5 : S07.sideLeft v a t = S07.coordinate a (Function.leftLim v.2.val t) := by
    refine leftLim_eq_of_tendsto (((?_ : Continuous (S07.coordinate a)).tendsto _).comp h4)
    cases a
    · exact continuous_fst
    · exact continuous_snd
  rw [S07.sideJump, h5, dist_comm]
  exact P165.side_le_dist a _ _

/-- **Large early steps belong to large jumps.** `s` gives for every jump near steps. -/
theorem early_large {k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 1 < k n) {q : ℕ → Word} {v : S07.CornerPath}
    (hJ : PreterminalJ1 (fun n => sequencePath (k n) (q n).1 (S48.asSequence (q n).2)) v)
    {s : ℝ≥0 × S07.Side → ℕ → ℕ} (hs : ∀ j, S07.IsJump v j → ∀ ε > 0, ∀ᶠ n in atTop,
      S48.JumpNear ε (k n) (q n).1 (q n).2 (s j n) v j.1 j.2)
    {h H : ℝ≥0} (hhH : h < H) (hH : (H : ℝ≥0∞) < v.1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i x, (q n).2[i]? = some x → stepTime (k n) i ≤ h → 3 / 2 * (ε * k n) ≤ |(x.increment : ℝ)| →
      ∃ j, S07.IsJump v j ∧ ε ≤ |S07.sideJump v j.2 j.1| ∧ s j n = i := by
  set S := {j : ℝ≥0 × S07.Side | 0 < j.1 ∧ j.1 ≤ H ∧ ε / 2 ≤ |S07.sideJump v j.2 j.1|} with hS
  have hSf : S.Finite := big_finite v H (half_pos hε)
  have hhH' : (0 : ℝ) < H - h := sub_pos.2 (by exact_mod_cast hhH)
  have hgap : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ j ∈ S, ∀ j' ∈ S, j.1 ≠ j'.1 → 3 * η < |(j.1 : ℝ) - j'.1| := by
    refine (eventually_all_finite hSf).2 fun j _ => (eventually_all_finite hSf).2 fun j' _ => ?_
    by_cases hj : j.1 = j'.1
    · exact .of_forall fun _ h => absurd hj h
    · have h1 : 0 < |(j.1 : ℝ) - j'.1| := abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hj))
      have h2 : Tendsto (fun η : ℝ => 3 * η) (𝓝[>] 0) (𝓝 (3 * 0)) :=
        ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
      rw [mul_zero] at h2
      exact (h2.eventually (gt_mem_nhds h1)).mono fun η h _ => h
  have hη1 : ∀ᶠ η : ℝ in 𝓝[>] 0, η < min (ε / 8) ((H - h) / 3) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min (by positivity) (by positivity)))
  obtain ⟨η, hgap, hη1, hη⟩ := (hgap.and (hη1.and self_mem_nhdsWithin)).exists
  obtain ⟨hη1, hη2⟩ := lt_min_iff.1 hη1
  have hall : ∀ᶠ n in atTop, ∀ j ∈ S, S48.JumpNear η (k n) (q n).1 (q n).2 (s j n) v j.1 j.2 := by
    refine (eventually_all_finite hSf).2 fun j hj => hs j ⟨hj.1, (ENNReal.coe_le_coe.2 hj.2.1).trans_lt hH, ?_⟩ η hη
    intro h0
    have := hj.2.2
    rw [h0, abs_zero] at this; linarith
  filter_upwards [hJ H hH η hη, hall, hk] with n ⟨l, hl, hd⟩ hall hk i x hx hi hbig
  have hP : (1 : ℝ) < k n := by exact_mod_cast hk
  have hP0 : (0 : ℝ) < k n := by linarith
  have hlH := (abs_lt.1 (hl H le_rfl)).1
  obtain ⟨t, h1, h2, h3, h4, h5⟩ := step_jump hP hl hd hx (by linarith)
  have hb : 3 / 2 * ε ≤ |(x.increment : ℝ) / k n| := by
    rw [abs_div, abs_of_pos hP0, le_div_iff₀ hP0]; linarith
  have h6 : ε ≤ |S07.sideJump v (continuumSide x.side) t| := by
    have := abs_sub_abs_le_abs_sub ((x.increment : ℝ) / k n) (S07.sideJump v (continuumSide x.side) t)
    linarith
  have hmem : ((t, continuumSide x.side) : ℝ≥0 × S07.Side) ∈ S := ⟨h1, h2, by dsimp only; linarith⟩
  refine ⟨(t, continuumSide x.side), ⟨h1, (ENNReal.coe_le_coe.2 h2).trans_lt hH, ?_⟩, h6, ?_⟩
  · intro h0; dsimp only at h0; rw [h0, abs_zero] at h6; linarith
  obtain ⟨y, c, g1, -, g3, -, g5, g6, -⟩ := hall _ hmem
  dsimp only at g3 g5 g6
  set i' := s (t, continuumSide x.side) n
  -- the near step is early too
  have h7 : stepTime (k n) i' ≤ l H := by
    have a1 := (abs_lt.1 g5).2
    have a2 := (abs_lt.1 h4).1
    linarith
  obtain ⟨t', m1, m2, m3, m4, m5⟩ := step_jump hP hl hd g1 h7
  rw [g3] at m5
  have h8 : ε / 2 ≤ |S07.sideJump v (continuumSide x.side) t'| := by
    have a1 := abs_sub_abs_le_abs_sub (S07.sideJump v (continuumSide x.side) t) (S07.sideJump v (continuumSide x.side) t')
    have a2 := abs_sub_le (S07.sideJump v (continuumSide x.side) t) ((y.increment : ℝ) / k n) (S07.sideJump v (continuumSide x.side) t')
    rw [abs_sub_comm (S07.sideJump v (continuumSide x.side) t) ((y.increment : ℝ) / k n)] at a2
    linarith
  have htt : t = t' := by
    by_contra hne
    have a1 := hgap _ hmem (t', continuumSide x.side) ⟨m1, m2, h8⟩ hne
    dsimp only at a1
    have a2 := abs_sub_le (t : ℝ) (stepTime (k n) i') t'
    rw [abs_sub_comm] at g5
    linarith
  rw [← htt, h3] at m3
  have ha := P163.clock_pos hP
  unfold stepTime at m3
  rw [div_left_inj' ha.ne'] at m3
  have : (i : ℝ) = i' := by linarith
  exact (by exact_mod_cast this.symm)

/-- Near steps of different jumps are different. -/
theorem near_distinct {k : ℕ → ℕ} {q : ℕ → Word} {v : S07.CornerPath} {t t' : ℝ≥0} {a a' : S07.Side}
    (hne : (t, a) ≠ (t', a')) {s s' : ℕ → ℕ}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, S48.JumpNear ε (k n) (q n).1 (q n).2 (s n) v t a)
    (h' : ∀ ε > 0, ∀ᶠ n in atTop, S48.JumpNear ε (k n) (q n).1 (q n).2 (s' n) v t' a') :
    ∀ᶠ n in atTop, s n ≠ s' n := by
  by_cases ht : t = t'
  · subst ht
    have ha : a ≠ a' := fun h => hne (by rw [h])
    filter_upwards [h 1 one_pos, h' 1 one_pos] with n ⟨x, _, h1, _, h2, _⟩ ⟨y, _, h3, _, h4, _⟩ he
    rw [he, h3] at h1
    obtain rfl := Option.some.inj h1
    exact ha (h2.symm.trans h4)
  · have h0 : 0 < |(t : ℝ) - t'| := abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast ht))
    filter_upwards [h _ (half_pos h0), h' _ (half_pos h0)] with n ⟨_, _, _, _, _, _, h1, _⟩ ⟨_, _, _, _, _, _, h2, _⟩ he
    rw [he] at h1
    have a2 := abs_sub_le (t : ℝ) (stepTime (k n) (s' n)) t'
    rw [abs_sub_comm] at h1
    linarith

end CriticalFK.P488
#print axioms CriticalFK.P488.early_large
