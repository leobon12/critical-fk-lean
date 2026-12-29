import CriticalFK.P142Enumeration
import CriticalFK.P156Readout
import CriticalFK.P142Measurable
import CriticalFK.P163Endpoint
import CriticalFK.P163Projective
import CriticalFK.S48DefsNear

/-! P488: measurable choice of the step which belongs to a jump of the limit path. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P488
open F14 S08

/-- A measurable choice which is as good as possible at all scales. `A m n i` gets smaller with `m`. -/
theorem exists_choice {Z : Type} [MeasurableSpace Z] {A : ℕ → ℕ → ℕ → Set Z} (hA : ∀ m n i, MeasurableSet (A m n i)) :
    ∃ σ : ℕ → Z → ℕ, (∀ n, Measurable (σ n)) ∧ ∀ z : ℕ → Z, (∀ m n i, z n ∈ A (m + 1) n i → z n ∈ A m n i) →
      (∀ m, ∀ᶠ n in atTop, ∃ i, z n ∈ A m n i) → ∀ m, ∀ᶠ n in atTop, z n ∈ A m n (σ n (z n)) := by
  let B : ℕ → ℕ → Set Z := fun m n => ⋃ i, A m n i
  have hB : ∀ m n, MeasurableSet (B m n) := fun m n => .iUnion fun i => hA m n i
  -- the best scale up to `n`, then the first step
  let M : ℕ → Z → ℕ := fun n z => Nat.findGreatest (fun m => z ∈ B m n) n
  have hM : ∀ n, Measurable (M n) := fun n => measurable_findGreatest fun m _ => hB m n
  let C : ℕ → ℕ → Set Z := fun n i => {z | z ∈ A (M n z) n i ∨ (z ∉ B (M n z) n)}
  have hC : ∀ n i, MeasurableSet (C n i) := by
    intro n i
    have e : C n i = ⋃ m, {z | M n z = m} ∩ (A m n i ∪ (B m n)ᶜ) := by ext z; simp [C]
    rw [e]
    exact .iUnion fun m => (hM n (measurableSet_singleton m)).inter ((hA m n i).union (hB m n).compl)
  have hex : ∀ n z, ∃ i, z ∈ C n i := by
    intro n z
    by_cases h : z ∈ B (M n z) n
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h; exact ⟨i, .inl hi⟩
    · exact ⟨0, .inr h⟩
  refine ⟨fun n z => Nat.find (hex n z), fun n => measurable_find _ (hC n), fun z hz h m => ?_⟩
  have mono : ∀ n i m m', m ≤ m' → z n ∈ A m' n i → z n ∈ A m n i := by
    intro n i m m' hmm
    induction hmm with
    | refl => exact id
    | step _ ih => exact fun h => ih (hz _ n i h)
  filter_upwards [h m, eventually_ge_atTop m] with n hn hmn
  have h1 : z n ∈ B m n := mem_iUnion.2 hn
  have h2 : m ≤ M n (z n) := Nat.le_findGreatest hmn h1
  have h3 : z n ∈ B (M n (z n)) n := Nat.findGreatest_spec (P := fun m => z n ∈ B m n) hmn h1
  exact mono n _ _ _ h2 ((Nat.find_spec (hex n (z n))).resolve_right fun h => h h3)

lemma measurable_code_get (m : ℕ) :
    Measurable (fun v : S07.CornerPath => (S07.jumpEnumeration v m).getD (0, .left)) ∧
      MeasurableSet {v : S07.CornerPath | (S07.jumpEnumeration v m).isSome} := by
  have h : Measurable fun v : S07.CornerPath => S07.jumpEnumeration v m :=
    (measurable_pi_apply m).comp P142.isJumpEnumeration.1
  have h1 : Measurable fun v : S07.CornerPath => (((if (S07.jumpEnumeration v m).isSome then 1 else 0 : ℕ),
      (S07.jumpEnumeration v m).getD (0, .left)) : ℕ × (ℝ≥0 × S07.Side)) := (comap_measurable _).comp h
  refine ⟨h1.snd, ?_⟩
  convert h1.fst (measurableSet_singleton 1) using 1
  ext v
  simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
  split_ifs with h <;> simp [h]

lemma measurableSet_sign (x : ℝ) : MeasurableSet {y : ℝ | SignType.sign x = SignType.sign y} := by
  rcases lt_trichotomy x 0 with h | h | h
  · convert (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ))) using 1
    ext y; simp [sign_neg h, eq_comm (a := (-1 : SignType)), sign_eq_neg_one_iff]
  · convert (measurableSet_singleton (0 : ℝ)) using 1
    ext y; simp [h, eq_comm (a := (0 : SignType)), sign_eq_zero_iff]
  · convert (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) using 1
    ext y; simp [sign_pos h, eq_comm (a := (1 : SignType)), sign_eq_one_iff]

/-- The step `i` is near to the jump number `m`. -/
def NearJump (ε : ℝ) (k : ℕ) (b : SideLengths) (w : List Step) (i m : ℕ) (v : S07.CornerPath) : Prop :=
  ∃ j, S07.jumpEnumeration v m = some j ∧ S48.JumpNear ε k b w i v j.1 j.2

theorem measurableSet_nearJump (ε : ℝ) (k : ℕ) (b : SideLengths) (w : List Step) (i m : ℕ) :
    MeasurableSet {v | NearJump ε k b w i m v} := by
  have := P163.countable_step
  obtain ⟨h1, h2⟩ := measurable_code_get m
  set g := fun v : S07.CornerPath => (S07.jumpEnumeration v m).getD (0, .left) with hg
  have ht : Measurable fun v => (g v).1 := h1.fst
  have ha : Measurable fun v => (g v).2 := h1.snd
  have hJ : Measurable fun v => S07.sideJump v (g v).2 (g v).1 := by
    have : ∀ a, Measurable fun v => S07.sideJump v a (g v).1 := fun a =>
      (P156.measurable_sideJump a).comp (measurable_id.prodMk ht)
    have e : (fun v => S07.sideJump v (g v).2 (g v).1) = fun v =>
        if (g v).2 = .left then S07.sideJump v .left (g v).1 else S07.sideJump v .right (g v).1 := by
      funext v; cases (g v).2 <;> simp
    rw [e]
    exact Measurable.ite (ha (measurableSet_singleton _)) (this _) (this _)
  have hL : Measurable fun v => S07.sideLeft v (g v).2 (g v).1 := by
    have : ∀ a, Measurable fun v => S07.sideLeft v a (g v).1 := fun a =>
      (P142.measurable_left_joint a).comp (measurable_id.prodMk ht)
    have e : (fun v => S07.sideLeft v (g v).2 (g v).1) = fun v =>
        if (g v).2 = .left then S07.sideLeft v .left (g v).1 else S07.sideLeft v .right (g v).1 := by
      funext v; cases (g v).2 <;> simp
    rw [e]
    exact Measurable.ite (ha (measurableSet_singleton _)) (this _) (this _)
  have ht' : Measurable fun v => ((g v).1 : ℝ) := measurable_coe_nnreal_real.comp ht
  have e : {v | NearJump ε k b w i m v} = {v | (S07.jumpEnumeration v m).isSome} ∩
      ⋃ s : Step, ⋃ c : SideLengths, {_v | w[i]? = some s ∧ beforeLengths b (S48.asSequence w) i = some c ∧
        (match s with | .bridge _ _ => True | .face _ runs => ¬ RingDiscrepancy runs ε)} ∩
        ({v | (g v).2 = continuumSide s.side} ∩ ({v | SignType.sign (s.increment : ℝ) = SignType.sign (S07.sideJump v (g v).2 (g v).1)} ∩
        ({v | |stepTime k i - (g v).1| < ε} ∩ ({v | |(s.increment : ℝ) / k - S07.sideJump v (g v).2 (g v).1| < ε} ∩
        ({v | abs ((s.child : ℝ) / k - abs (S07.sideJump v (g v).2 (g v).1)) < ε} ∩
          {v | |(c.get s.side : ℝ) / k - S07.sideLeft v (g v).2 (g v).1| < ε}))))) := by
    ext v
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨j, hj, s, c, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      have hv : g v = j := by simp [hg, hj]
      refine ⟨by simp [hj], s, c, ⟨h3, h4, h11⟩, ?_⟩
      rw [hv]
      exact ⟨h5.symm, h6, h7, h8, h9, h10⟩
    · rintro ⟨h0, s, c, ⟨h3, h4, h11⟩, h5, h6, h7, h8, h9, h10⟩
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h0
      have hv : g v = j := by simp [hg, hj]
      rw [hv] at h5 h6 h7 h8 h9 h10
      exact ⟨j, hj, s, c, h3, h4, h5.symm, h6, h7, h8, h9, h10, h11⟩
  rw [e]
  refine h2.inter (.iUnion fun s => .iUnion fun c => (MeasurableSet.const _).inter ?_)
  refine (ha (measurableSet_singleton _)).inter ((hJ (measurableSet_sign _)).inter ?_)
  refine (measurableSet_lt (measurable_const.sub ht').abs measurable_const).inter ?_
  refine (measurableSet_lt (measurable_const.sub hJ).abs measurable_const).inter ?_
  exact (measurableSet_lt (measurable_const.sub hJ.abs).abs measurable_const).inter
    (measurableSet_lt (measurable_const.sub hL).abs measurable_const)

end CriticalFK.P488
#print axioms CriticalFK.P488.measurableSet_nearJump
#print axioms CriticalFK.P488.exists_choice
