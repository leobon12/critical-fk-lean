import CriticalFK.P488Small
import CriticalFK.P488Choice
import CriticalFK.S48StatementsStep
import CriticalFK.P192Push
import CriticalFK.F04StandardBorel

/-! P488: **the coupling of the words with the limit path**, along one subsequence: matched steps for all jumps, all
other pieces small, and summable errors for the pieces of each jump. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P488
open F14 S08

/-- The perimeter of the piece number `i`, 0 if there is none. -/
def childAt (q : Word) (i : ℕ) : ℕ := (childPerimeters q.1 q.2)[i]?.getD 0

structure Good (k : ℕ → ℕ) (σ : ℕ → ℕ → Word × S07.CornerPath → ℕ) (z : (ℕ → Word) × S07.CornerPath) : Prop where
  valid : ∀ n, (runLengths (z.1 n).1 (z.1 n).2).isSome
  marked : MarkedPreterminal (fun n => (k n : ℝ)) (fun n => (z.1 n).1) (fun n => S48.asSequence (z.1 n).2) z.2
  path : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, S48.PathNear ε (k n) (z.1 n).1 (z.1 n).2 z.2
  near : ∀ m j, S07.jumpEnumeration z.2 m = some j → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    S48.JumpNear ε (k n) (z.1 n).1 (z.1 n).2 (σ n m (z.1 n, z.2)) z.2 j.1 j.2
  late : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i p : ℕ, (childPerimeters (z.1 n).1 (z.1 n).2)[i]? = some p → 2 * (ε * k n) ≤ p →
    ∃ m j, S07.jumpEnumeration z.2 m = some j ∧ ε ≤ |S07.sideJump z.2 j.2 j.1| ∧ σ n m (z.1 n, z.2) = i

lemma marked_sub {k : ℕ → ℕ} {q : ℕ → Word} {v : S07.CornerPath} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (h : MarkedPreterminal (fun n => (k n : ℝ)) (fun n => (q n).1) (fun n => S48.asSequence (q n).2) v) :
    MarkedPreterminal (fun n => (k (s n) : ℝ)) (fun n => (q (s n)).1) (fun n => S48.asSequence (q (s n)).2) v := by
  refine ⟨fun h' h1 ε hε => hs.eventually (h.1 h' h1 ε hε), fun t a hj => ?_⟩
  obtain ⟨i, x, c, h1, h2, h3, h4, h5, h6⟩ := h.2 t a hj
  exact ⟨i ∘ s, x ∘ s, c ∘ s, hs.eventually h1, h2.comp hs, h3.comp hs, h4.comp hs, h5.comp hs,
    fun ε hε => hs.eventually (h6 ε hε)⟩

lemma near_child {ε : ℝ} {k : ℕ} {q : Word} (hq : (runLengths q.1 q.2).isSome) {i : ℕ} {v : S07.CornerPath} {t : ℝ≥0}
    {a : S07.Side} (h : S48.JumpNear ε k q.1 q.2 i v t a) : abs ((childAt q i : ℝ) / k - abs (S07.sideJump v a t)) < ε := by
  obtain ⟨x, c, h1, -, -, -, -, -, h2, -⟩ := h
  obtain ⟨c', hc⟩ := Option.isSome_iff_exists.1 hq
  rwa [childAt, children_step hc h1, Option.getD_some]

/-- The pieces of a jump have large perimeters. -/
lemma child_tendsto {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {q : ℕ → Word} (hq : ∀ n, (runLengths (q n).1 (q n).2).isSome)
    {v : S07.CornerPath} {j : ℝ≥0 × S07.Side} (hj : S07.IsJump v j) {s : ℕ → ℕ}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, S48.JumpNear ε (k n) (q n).1 (q n).2 (s n) v j.1 j.2) :
    Tendsto (fun n => childAt (q n) (s n)) atTop atTop := by
  have hJ : 0 < |S07.sideJump v j.2 j.1| := abs_pos.2 hj.2.2
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine tendsto_atTop_mono' _ ?_ ((tendsto_natCast_atTop_atTop.comp hk).const_mul_atTop (half_pos hJ))
  filter_upwards [h _ (half_pos hJ), hk.eventually_gt_atTop 0] with n hn hk0
  have h1 := (abs_lt.1 (near_child (hq n) hn)).1
  have h2 : (0 : ℝ) < k n := by exact_mod_cast hk0
  have h3 : |S07.sideJump v j.2 j.1| / 2 < (childAt (q n) (s n) : ℝ) / k n := by linarith
  rw [lt_div_iff₀ h2] at h3
  exact h3.le

lemma word_ae {k : ℕ → ℕ} {Q : Measure ((ℕ → Word) × S07.CornerPath)}
    (hQ : ∀ n, Q.map (fun z => z.1 n) = S48.wordLaw (k n)) : ∀ᵐ z ∂Q, ∀ n, (runLengths (z.1 n).1 (z.1 n).2).isSome := by
  refine ae_all_iff.2 fun n => ?_
  have h := word_valid (k n)
  rw [← hQ n] at h
  exact ae_of_ae_map (by fun_prop) h

/-- A step near to every jump, chosen measurably. -/
lemma exists_steps (k : ℕ → ℕ) : ∃ σ : ℕ → ℕ → Word × S07.CornerPath → ℕ, (∀ n m, Measurable (σ n m)) ∧
    ∀ (q : ℕ → Word) (v : S07.CornerPath),
      MarkedPreterminal (fun n => (k n : ℝ)) (fun n => (q n).1) (fun n => S48.asSequence (q n).2) v →
      ∀ m j, S07.jumpEnumeration v m = some j → ∀ ε > 0, ∀ᶠ n in atTop,
        S48.JumpNear ε (k n) (q n).1 (q n).2 (σ n m (q n, v)) v j.1 j.2 := by
  have := P163.countable_step
  have := P163.countable_lengths
  have hA : ∀ m l n i, MeasurableSet {y : Word × S07.CornerPath | NearJump (ep l) (k n) y.1.1 y.1.2 i m y.2} := by
    intro m l n i
    have e : {y : Word × S07.CornerPath | NearJump (ep l) (k n) y.1.1 y.1.2 i m y.2} =
        ⋃ q : Word, {q} ×ˢ {v | NearJump (ep l) (k n) q.1 q.2 i m v} := by
      ext ⟨q, v⟩; simp
    rw [e]
    exact .iUnion fun q => (MeasurableSet.of_discrete).prod (measurableSet_nearJump _ _ _ _ _ _)
  choose σ h1 h2 using fun m => exists_choice (hA m)
  refine ⟨fun n m => σ m n, fun n m => h1 m n, fun q v hM m j hj ε hε => ?_⟩
  have hJ := ((P142.isJumpEnumeration.2 v).1 j).2 ⟨m, hj⟩
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt hε
  have h3 := h2 m (fun n => (q n, v)) (fun l n i ⟨j', h4, h5⟩ => ⟨j', h4, JumpNear.mono (by
    unfold ep; push_cast; gcongr; linarith) h5⟩)
    (fun l => (match_near hM (t := j.1) (a := j.2) hJ (ep_pos l)).mono fun n ⟨i, hi⟩ => ⟨i, j, hj, hi⟩) l
  refine h3.mono fun n ⟨j', h4, h5⟩ => ?_
  obtain rfl : j = j' := Option.some.inj (hj.symm.trans h4)
  exact JumpNear.mono hl.le h5

/-- The error at the piece of the jump `m`. -/
def errAt (e : ℕ → ℝ≥0∞) (σ : ℕ → ℕ → Word × S07.CornerPath → ℕ) (n m : ℕ) (z : (ℕ → Word) × S07.CornerPath) : ℝ≥0∞ :=
  if (S07.jumpEnumeration z.2 m).isSome then e (childAt (z.1 n) (σ n m (z.1 n, z.2))) else 0

lemma measurable_errAt {e : ℕ → ℝ≥0∞} {σ : ℕ → ℕ → Word × S07.CornerPath → ℕ} (hσ : ∀ n m, Measurable (σ n m)) (n m : ℕ) :
    Measurable (errAt e σ n m) := by
  have := P163.countable_step
  have := P163.countable_lengths
  have h1 : Measurable fun z : (ℕ → Word) × S07.CornerPath => (z.1 n, σ n m (z.1 n, z.2)) := by
    have : Measurable fun z : (ℕ → Word) × S07.CornerPath => (z.1 n, z.2) := by fun_prop
    exact (by fun_prop : Measurable fun z : (ℕ → Word) × S07.CornerPath => z.1 n).prodMk ((hσ n m).comp this)
  have h2 : Measurable fun y : Word × ℕ => e (childAt y.1 y.2) := .of_discrete
  exact Measurable.ite (measurable_snd (measurable_code_get m).2) (h2.comp h1) measurable_const

theorem errAt_tendsto {e : ℕ → ℝ≥0∞} (he : ∀ p, e p ≤ 1) (he0 : Tendsto e atTop (𝓝 0)) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) {σ : ℕ → ℕ → Word × S07.CornerPath → ℕ} (hσ : ∀ n m, Measurable (σ n m))
    {Q : Measure ((ℕ → Word) × S07.CornerPath)} [IsProbabilityMeasure Q] (m : ℕ)
    (ha : ∀ᵐ z ∂Q, (∀ n, (runLengths (z.1 n).1 (z.1 n).2).isSome) ∧ ∀ j, S07.jumpEnumeration z.2 m = some j →
      ∀ ε > 0, ∀ᶠ n in atTop, S48.JumpNear ε (k n) (z.1 n).1 (z.1 n).2 (σ n m (z.1 n, z.2)) z.2 j.1 j.2) :
    Tendsto (fun n => ∫⁻ z, errAt e σ n m z ∂Q) atTop (𝓝 0) := by
  have h := tendsto_lintegral_of_dominated_convergence (μ := Q) (F := fun n => errAt e σ n m) (f := fun _ => 0)
    (fun _ => 1) (fun n => measurable_errAt hσ n m)
    (fun n => .of_forall fun z => by unfold errAt; split_ifs <;> simp [he]) (by simp) ?_
  · simpa using h
  filter_upwards [ha] with z ⟨h1, h2⟩
  cases hj : S07.jumpEnumeration z.2 m with
  | none => simp [errAt, hj]
  | some j =>
    have hJ := ((P142.isJumpEnumeration.2 z.2).1 j).2 ⟨m, hj⟩
    simpa [errAt, hj, Function.comp_def] using he0.comp (child_tendsto hk h1 hJ (h2 j hj))

end CriticalFK.P488
#print axioms CriticalFK.P488.errAt_tendsto
#print axioms CriticalFK.P488.exists_steps
