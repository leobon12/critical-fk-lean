import CriticalFK.S08DefsConvergence
import CriticalFK.P165Coupling
import CriticalFK.P165Path
import CriticalFK.P142Enumeration

/-! `S08.JumpMatch` through countably many tests, as in `P166Cells`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P166
open S08 F14

/-- Best choice of witnesses, one for each index. -/
lemma exists_witness {X : Type*} [Nonempty X] {R : ℕ → ℕ → X → Prop}
    (h : ∀ k, ∀ᶠ n in atTop, ∃ x, R k n x) :
    ∃ x : ℕ → X, ∀ k₀, ∀ᶠ n in atTop, ∃ k ≥ k₀, R k n (x n) := by
  let A : ℕ → Finset ℕ := fun n => (Finset.range (n + 1)).filter fun k => ∃ x, R k n x
  let x : ℕ → X := fun n => if hA : (A n).Nonempty then
    (Finset.mem_filter.1 ((A n).max'_mem hA)).2.choose else Classical.arbitrary X
  refine ⟨x, fun k₀ => ?_⟩
  filter_upwards [h k₀, eventually_ge_atTop k₀] with n hn hk
  have hmem : k₀ ∈ A n := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hn⟩
  have hA : (A n).Nonempty := ⟨k₀, hmem⟩
  refine ⟨(A n).max' hA, (A n).le_max' _ hmem, ?_⟩
  simp only [x, hA, dite_true]
  exact (Finset.mem_filter.1 ((A n).max'_mem hA)).2.choose_spec

abbrev Code := Bool × ℤ × ℤ × ℤ × Bool

def cut (k : ℕ) (x : ℝ) : ℤ := ⌊x * (k + 1)⌋
def uncut (k : ℕ) (z : ℤ) : ℝ := z / ((k : ℝ) + 1)

lemma cut_near (k : ℕ) (x : ℝ) : |x - uncut k (cut k x)| ≤ 1 / ((k : ℝ) + 1) := by
  have h0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 := Int.floor_le (x * (k + 1))
  have h2 := (Int.lt_floor_add_one (x * (k + 1))).le
  have : x - uncut k (cut k x) = (x * (k + 1) - ⌊x * (k + 1)⌋) / (k + 1) := by
    unfold uncut cut; field_simp
  rw [this, abs_div, abs_of_pos h0]
  gcongr
  rw [abs_le]; constructor <;> linarith

def sideOf (b : Bool) : F14.Side := if b then .left else .right

/-- Coordinates of a jump, rounded. -/
def codeOf (k : ℕ) (v : S07.CornerPath) (j : ℝ≥0 × S07.Side) : Code :=
  (decide (j.2 = .left), cut k j.1, cut k (S07.sideJump v j.2 j.1),
    cut k (S07.sideLeft v j.2 j.1), decide (0 < S07.sideJump v j.2 j.1))

def jumpCell (m : ℕ × ℕ) (v : S07.CornerPath) : ℕ :=
  match S07.jumpEnumeration v m.1 with
  | none => 0
  | some j => Encodable.encode (codeOf m.2 v j) + 1

lemma measurable_cut (k : ℕ) : Measurable (cut k) :=
  Int.measurable_floor.comp (measurable_id.mul_const _)

lemma measurable_jumpCell (m : ℕ × ℕ) : Measurable (jumpCell m) := by
  have he : Measurable fun v => S07.jumpEnumeration v m.1 :=
    (measurable_pi_apply m.1).comp P142.isJumpEnumeration.1
  have hc : Measurable fun o : Option (ℝ≥0 × S07.Side) =>
      ((if o.isSome then 1 else 0 : ℕ), o.getD (0, .left)) := comap_measurable _
  have hs : MeasurableSet {v | (S07.jumpEnumeration v m.1).isSome} := by
    have : {v | (S07.jumpEnumeration v m.1).isSome} =
        (fun v => (if (S07.jumpEnumeration v m.1).isSome then 1 else 0 : ℕ)) ⁻¹' {1} := by
      ext v; cases h : S07.jumpEnumeration v m.1 <;> simp [h]
    rw [this]; exact (hc.comp he).fst (measurableSet_singleton 1)
  have hg : Measurable fun v => (S07.jumpEnumeration v m.1).getD (0, .left) := (hc.comp he).snd
  have hcode : ∀ a : S07.Side, Measurable fun p : S07.CornerPath × ℝ≥0 => codeOf m.2 p.1 (p.2, a) := by
    intro a
    have h1 : Measurable fun p : S07.CornerPath × ℝ≥0 => S07.sideLeft p.1 a p.2 :=
      P165.measurable_sideLeft a
    have h2 : Measurable fun p : S07.CornerPath × ℝ≥0 => S07.sideJump p.1 a p.2 :=
      (P165.measurable_sidePath a).sub h1
    have h3 : Measurable fun p : S07.CornerPath × ℝ≥0 => cut m.2 (p.2 : ℝ) :=
      (measurable_cut _).comp (NNReal.continuous_coe.measurable.comp measurable_snd)
    have h4 : Measurable fun p : S07.CornerPath × ℝ≥0 => cut m.2 (S07.sideJump p.1 a p.2) :=
      (measurable_cut _).comp h2
    have h5 : Measurable fun p : S07.CornerPath × ℝ≥0 => cut m.2 (S07.sideLeft p.1 a p.2) :=
      (measurable_cut _).comp h1
    have h6 : Measurable fun p : S07.CornerPath × ℝ≥0 => decide (0 < S07.sideJump p.1 a p.2) :=
      measurable_to_bool (by simpa [preimage] using measurableSet_lt measurable_const h2)
    have h0 : Measurable fun _ : S07.CornerPath × ℝ≥0 => decide (a = S07.Side.left) :=
      measurable_const
    exact h0.prodMk (h3.prodMk (h4.prodMk (h5.prodMk h6)))
  have hall : Measurable fun p : (S07.CornerPath × ℝ≥0) × S07.Side => codeOf m.2 p.1.1 (p.1.2, p.2) := by
    have : Countable S07.Side :=
      Function.Injective.countable (f := fun a : S07.Side => decide (a = .left))
        (by intro a b h; cases a <;> cases b <;> simp_all)
    exact measurable_from_prod_countable_left hcode
  have hfin : Measurable fun v => Encodable.encode
      (codeOf m.2 v ((S07.jumpEnumeration v m.1).getD (0, .left))) + 1 :=
    (Measurable.of_discrete (f := fun c : Code => Encodable.encode c + 1)).comp
      (hall.comp ((measurable_id.prodMk hg.fst).prodMk hg.snd))
  have : jumpCell m = fun v => if (S07.jumpEnumeration v m.1).isSome then Encodable.encode
      (codeOf m.2 v ((S07.jumpEnumeration v m.1).getD (0, .left))) + 1 else 0 := by
    funext v
    unfold jumpCell
    cases S07.jumpEnumeration v m.1 <;> simp
  rw [this]
  exact Measurable.ite hs hfin measurable_const

/-- The step `i` of the word, with letter `a` and lengths `d` before it, has the
coordinates `c` up to `ε`. -/
structure Matches (k : ℕ) (ε : ℝ) (P : ℝ) (b : SideLengths) (w : PeelingSequence) (c : Code)
    (x : ℕ × Step × SideLengths) : Prop where
  letter : w x.1 = some x.2.1
  before : beforeLengths b w x.1 = some x.2.2
  side : x.2.1.side = sideOf c.1
  sign : if c.2.2.2.2 then 0 < x.2.1.increment else x.2.1.increment < 0
  time : |stepTime P x.1 - uncut k c.2.1| ≤ ε
  jump : |(x.2.1.increment : ℝ) / P - uncut k c.2.2.1| ≤ ε
  child : abs ((x.2.1.child : ℝ) / P - abs (uncut k c.2.2.1)) ≤ ε
  left : |((x.2.2.get x.2.1.side : ℕ) : ℝ) / P - uncut k c.2.2.2.1| ≤ ε
  ring : match x.2.1 with
    | .bridge _ _ => True
    | .face _ runs => ¬ RingDiscrepancy runs (1 / ((k : ℝ) + 1))

def JumpRel (m : ℕ × ℕ) (P : ℝ) (b : SideLengths) (w : PeelingSequence) (i : ℕ) : Prop :=
  i = 0 ∨ ∀ c, Encodable.decode (α := Code) (i - 1) = some c →
    ∃ x, Matches m.2 (2 / ((m.2 : ℝ) + 1)) P b w c x

lemma measurableSet_jumpRel (m : ℕ × ℕ) (P : ℝ) (b : SideLengths) (i : ℕ) :
    MeasurableSet {w | JumpRel m P b w i} := by
  have := P165.countable_step
  have := P165.countable_lengths
  have : {w | JumpRel m P b w i} = {_w : PeelingSequence | i = 0} ∪
      ⋂ c, ⋂ (_ : Encodable.decode (α := Code) (i - 1) = some c), ⋃ x,
        {w | Matches m.2 (2 / ((m.2 : ℝ) + 1)) P b w c x} := by
    ext w; simp [JumpRel]
  rw [this]
  refine (MeasurableSet.const _).union (.iInter fun c => .iInter fun _ => .iUnion fun x => ?_)
  refine measurableSet_setOfPred.2 (P165.measurable_finite (x.1 + 1) _ fun w w' hw => ?_)
  have e1 := P165.before_congr b x.1 fun j hj => hw j (by omega)
  have e2 := hw x.1 (by omega)
  refine propext ⟨fun h => ⟨e2 ▸ h.1, e1 ▸ h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩,
    fun h => ⟨e2.symm ▸ h.1, e1.symm ▸ h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩⟩

lemma sideOf_spec (a : F14.Side) : sideOf (decide (continuumSide a = .left)) = a := by
  cases a <;> rfl

lemma ring_mono {runs : List ℕ} {ε ε' : ℝ} (h : ε ≤ ε') (H : ¬ RingDiscrepancy runs ε) :
    ¬ RingDiscrepancy runs ε' := fun ⟨i, hi, h'⟩ => H ⟨i, hi, h.trans_lt h'⟩

lemma tendsto_of_choice {f : ℕ → ℝ} {L : ℝ} (h : ∀ k₀ : ℕ, ∀ᶠ n in atTop, ∃ k ≥ k₀,
    |f n - L| ≤ 3 / ((k : ℝ) + 1)) : Tendsto f atTop (𝓝 L) := by
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  obtain ⟨k₀, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h k₀)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, hkk, hle⟩ := hN n hn.le
  rw [Real.dist_eq]
  have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) := by
    gcongr
  have h2 : 3 / ((k : ℝ) + 1) = 3 * (1 / ((k : ℝ) + 1)) := by ring
  linarith

/-- **Matching of all jumps through countably many tests.** -/
theorem jumps_iff {P : ℕ → ℝ} {b : ℕ → SideLengths} {w : ℕ → PeelingSequence}
    {v : S07.CornerPath} :
    (∀ t side, S07.IsJump v (t, continuumSide side) → JumpMatch P b w v t side) ↔
      ∀ m, ∀ᶠ n in atTop, JumpRel m (P n) (b n) (w n) (jumpCell m v) := by
  have enum := P142.isJumpEnumeration.2 v
  constructor
  · intro H m
    unfold jumpCell
    cases hj : S07.jumpEnumeration v m.1 with
    | none => exact .of_forall fun n => Or.inl rfl
    | some j =>
      obtain ⟨t, a'⟩ := j
      obtain ⟨a, rfl⟩ : ∃ a : F14.Side, continuumSide a = a' := by
        cases a'; exacts [⟨.left, rfl⟩, ⟨.right, rfl⟩]
      have hJ := (enum.1 (t, continuumSide a)).2 ⟨m.1, hj⟩
      obtain ⟨i, s, d, h1, h2, h3, h4, h5, h6⟩ := H t a hJ
      have hk : (0 : ℝ) < 1 / ((m.2 : ℝ) + 1) := by positivity
      have conv : ∀ {f : ℕ → ℝ} {L : ℝ}, Tendsto f atTop (𝓝 L) →
          ∀ᶠ n in atTop, |f n - uncut m.2 (cut m.2 L)| ≤ 2 / ((m.2 : ℝ) + 1) := by
        intro f L hf
        filter_upwards [Metric.tendsto_nhds.1 hf _ hk] with n hn
        rw [Real.dist_eq] at hn
        have := abs_sub_le (f n) L (uncut m.2 (cut m.2 L))
        have := cut_near m.2 L
        have h2 : 2 / ((m.2 : ℝ) + 1) = 1 / ((m.2 : ℝ) + 1) + 1 / ((m.2 : ℝ) + 1) := by ring
        linarith
      filter_upwards [h1, conv h2, conv h3, Metric.tendsto_nhds.1 h4 _ hk, conv h5, h6 _ hk]
        with n g1 g2 g3 g4 g5 g6
      refine Or.inr fun c hc => ?_
      rw [Nat.add_sub_cancel, Encodable.encodek] at hc
      obtain rfl := Option.some.inj hc
      refine ⟨(i n, s n, d n), g1.1, g1.2.1, ?_, ?_, g2, g3, ?_, ?_, g6⟩
      · rw [g1.2.2.1]; exact (sideOf_spec a).symm
      · have hs := g1.2.2.2
        simp only [codeOf, decide_eq_true_eq]
        split_ifs with hp
        · rw [sign_pos hp, sign_eq_one_iff] at hs; exact_mod_cast hs
        · have hn : S07.sideJump v (continuumSide a) t < 0 :=
            lt_of_le_of_ne (not_lt.1 hp) hJ.2.2
          rw [sign_neg hn, sign_eq_neg_one_iff] at hs; exact_mod_cast hs
      · rw [Real.dist_eq] at g4
        have e1 := abs_sub_le (((s n).child : ℝ) / P n) |S07.sideJump v (continuumSide a) t|
          |uncut m.2 (cut m.2 (S07.sideJump v (continuumSide a) t))|
        have e2 := (abs_abs_sub_abs_le_abs_sub (S07.sideJump v (continuumSide a) t)
          (uncut m.2 (cut m.2 (S07.sideJump v (continuumSide a) t)))).trans (cut_near m.2 _)
        have h2 : 2 / ((m.2 : ℝ) + 1) = 1 / ((m.2 : ℝ) + 1) + 1 / ((m.2 : ℝ) + 1) := by ring
        change abs (_ - abs (uncut m.2 (cut m.2 (S07.sideJump v (continuumSide a) t)))) ≤ _
        linarith
      · change |((d n).get (s n).side : ℝ) / P n - _| ≤ _
        rw [g1.2.2.1]; exact g5
  · intro H t a hJ
    obtain ⟨m, hm⟩ := (enum.1 _).1 hJ
    have : Nonempty (ℕ × Step × SideLengths) := ⟨(0, .bridge .left 0, ⟨0, 0⟩)⟩
    obtain ⟨x, hx⟩ := exists_witness (R := fun k n x => Matches k (2 / ((k : ℝ) + 1)) (P n) (b n)
      (w n) (codeOf k v (t, continuumSide a)) x) fun k => by
        filter_upwards [H (m, k)] with n hn
        unfold jumpCell at hn
        rw [hm] at hn
        exact hn.resolve_left (Nat.succ_ne_zero _) _ (by
          rw [Nat.add_sub_cancel, Encodable.encodek])
    have near : ∀ (k : ℕ) (f L : ℝ), |f - uncut k (cut k L)| ≤ 2 / ((k : ℝ) + 1) →
        |f - L| ≤ 3 / ((k : ℝ) + 1) := by
      intro k f L h
      have h1 := abs_sub_le f (uncut k (cut k L)) L
      have h2 := cut_near k L
      rw [abs_sub_comm] at h2
      have h3 : 3 / ((k : ℝ) + 1) = 2 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
      linarith
    have hside : ∀ᶠ n in atTop, (x n).2.1.side = a := by
      filter_upwards [hx 0] with n ⟨k, _, h⟩
      rw [h.side]; exact sideOf_spec a
    refine ⟨fun n => (x n).1, fun n => (x n).2.1, fun n => (x n).2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · filter_upwards [hx 0, hside] with n ⟨k, _, h⟩ hs
      refine ⟨h.letter, h.before, hs, ?_⟩
      have := h.sign
      simp only [codeOf, decide_eq_true_eq] at this
      split_ifs at this with hp
      · rw [sign_pos hp, sign_eq_one_iff]; exact_mod_cast this
      · have hn : S07.sideJump v (continuumSide a) t < 0 := lt_of_le_of_ne (not_lt.1 hp) hJ.2.2
        rw [sign_neg hn, sign_eq_neg_one_iff]; exact_mod_cast this
    · exact tendsto_of_choice fun k₀ => (hx k₀).mono fun n ⟨k, hk, h⟩ => ⟨k, hk, near k _ _ h.time⟩
    · exact tendsto_of_choice fun k₀ => (hx k₀).mono fun n ⟨k, hk, h⟩ => ⟨k, hk, near k _ _ h.jump⟩
    · refine tendsto_of_choice fun k₀ => (hx k₀).mono fun n ⟨k, hk, h⟩ => ⟨k, hk, ?_⟩
      have h1 := h.child
      have h2 := (abs_abs_sub_abs_le_abs_sub (uncut k (cut k (S07.sideJump v (continuumSide a) t)))
        (S07.sideJump v (continuumSide a) t))
      have h2' := cut_near k (S07.sideJump v (continuumSide a) t)
      rw [abs_sub_comm] at h2'
      have h3 := abs_sub_le (((x n).2.1.child : ℝ) / P n)
        |uncut k (cut k (S07.sideJump v (continuumSide a) t))| |S07.sideJump v (continuumSide a) t|
      have h4 : 3 / ((k : ℝ) + 1) = 2 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
      change abs (_ - abs (uncut k (cut k (S07.sideJump v (continuumSide a) t)))) ≤ _ at h1
      linarith
    · refine tendsto_of_choice fun k₀ => ?_
      filter_upwards [hx k₀, hside] with n ⟨k, hk, h⟩ hs
      refine ⟨k, hk, near k _ _ ?_⟩
      have := h.left
      rw [hs] at this; exact this
    · intro ε hε
      obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hε
      filter_upwards [hx k₀] with n ⟨k, hk, h⟩
      have := h.ring
      have h1 : 1 / ((k : ℝ) + 1) ≤ ε := by
        refine le_trans ?_ hk₀.le
        gcongr
      revert this
      cases (x n).2.1 with
      | bridge => exact fun _ => trivial
      | face _ runs => exact ring_mono h1

end CriticalFK.P166
