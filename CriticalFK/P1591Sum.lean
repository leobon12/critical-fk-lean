import CriticalFK.P1844Raw
import CriticalFK.P660Good
import CriticalFK.P142Enumeration

/-! P1591, part 1: a weighted sum of independent copies depends in law only on the multiset of the positive weights; hence the sum over the
jumps of a path does not depend on the enumeration. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1591
open S07

variable {ι κ : Type} [Countable ι] [Countable κ] {ρ : Measure ℝ≥0∞} [IsProbabilityMeasure ρ]

/-- The chance that the sum with the weights `a` is above `c`. -/
def chance (ρ : Measure ℝ≥0∞) (a : ι → ℝ≥0∞) (c : ℝ≥0∞) : ℝ≥0∞ := Measure.infinitePi (fun _ : ι => ρ) {A | c < ∑' i, a i * A i}

theorem over_meas (a : ι → ℝ≥0∞) (c : ℝ≥0∞) : MeasurableSet {A : ι → ℝ≥0∞ | c < ∑' i, a i * A i} :=
  measurableSet_lt measurable_const (Measurable.tsum fun i => (measurable_const (a := a i)).mul (measurable_pi_apply i))

theorem over_support (a : ι → ℝ≥0∞) (c : ℝ≥0∞) : chance ρ a c = chance ρ (fun i : {i | a i ≠ 0} => a i) c := by
  have h := Measure.infinitePi_map_restrict' (μ := fun _ : ι => ρ) (I := {i | a i ≠ 0})
  unfold chance
  rw [← h, Measure.map_apply (measurable_restrict _) (over_meas _ c)]
  congr 1
  ext A
  change c < _ ↔ c < ∑' i : {i | a i ≠ 0}, a i * A i
  rw [tsum_subtype_eq_of_support_subset (f := fun i => a i * A i) (s := {i | a i ≠ 0})]
  intro i hi h0
  exact hi (by change a i * A i = 0; rw [h0, zero_mul])

theorem over_relabel (e : ι ≃ κ) (b : κ → ℝ≥0∞) (c : ℝ≥0∞) : chance ρ (fun i => b (e i)) c = chance ρ b c := by
  have h := Measure.infinitePi_map_piCongrLeft (μ := fun _ : κ => ρ) e
  unfold chance
  rw [← h, Measure.map_apply (MeasurableEquiv.measurable _) (over_meas _ c)]
  congr 1
  ext A
  change c < _ ↔ c < ∑' k, b k * (MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ≥0∞) e A) k
  rw [← e.tsum_eq]
  simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

theorem over_equiv {a : ι → ℝ≥0∞} {b : κ → ℝ≥0∞} (e : {i | a i ≠ 0} ≃ {k | b k ≠ 0}) (h : ∀ i, b (e i) = a i) (c : ℝ≥0∞) :
    chance ρ a c = chance ρ b c := by
  rw [over_support a, over_support b, ← over_relabel e]
  simp only [h]

theorem over_scale {k : ℝ≥0∞} (h0 : k ≠ 0) (h1 : k ≠ ⊤) (a : ι → ℝ≥0∞) (c : ℝ≥0∞) : chance ρ (fun i => k * a i) c = chance ρ a (c / k) := by
  unfold chance
  congr 1
  ext A
  change c < _ ↔ c / k < _
  simp only [mul_assoc]
  rw [ENNReal.tsum_mul_left, ENNReal.div_lt_iff (.inl h0) (.inl h1), mul_comm]

/-! ### Jumps of a path -/

/-- The weights of the jumps with the property `p`, along the enumeration. -/
def wt (v : CornerPath) (p : ℝ≥0 × Side → Prop) (n : ℕ) : ℝ≥0∞ :=
  if ∃ j, jumpEnumeration v n = some j ∧ p j then ENNReal.ofReal (jumpSize v n ^ 2) else 0

theorem size_some {v : CornerPath} {n : ℕ} {j : ℝ≥0 × Side} (h : jumpEnumeration v n = some j) : jumpSize v n = |sideJump v j.2 j.1| := by
  unfold jumpSize; rw [h]

theorem wt_ne {v : CornerPath} {p : ℝ≥0 × Side → Prop} {n : ℕ} : wt v p n ≠ 0 ↔ ∃ j, jumpEnumeration v n = some j ∧ p j := by
  unfold wt
  split_ifs with h
  · refine ⟨fun _ => h, fun _ => ?_⟩
    obtain ⟨j, hj, -⟩ := h
    have := P660.jump_pos (v := v) (n := n) (by rw [hj]; rfl)
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

theorem wt_all (v : CornerPath) (n : ℕ) : wt v (fun _ => True) n = ENNReal.ofReal (jumpSize v n ^ 2) := by
  unfold wt
  split_ifs with h
  · rfl
  · rw [P660.jump_zero fun h' => h ((Option.isSome_iff_exists.1 h').imp fun j hj => ⟨hj, trivial⟩)]; simp

/-- The slots of the enumeration are the jumps. -/
def slots (v : CornerPath) (p : ℝ≥0 × Side → Prop) : {n | wt v p n ≠ 0} ≃ {j // IsJump v j ∧ p j} :=
  Equiv.ofBijective (fun n => ⟨(wt_ne.1 n.2).choose, ((P142.isJumpEnumeration.2 v).1 _).2 ⟨n, (wt_ne.1 n.2).choose_spec.1⟩, (wt_ne.1 n.2).choose_spec.2⟩) <| by
    constructor
    · intro n m h
      have h1 := (wt_ne.1 n.2).choose_spec.1
      have h2 := (wt_ne.1 m.2).choose_spec.1
      have h3 : (wt_ne.1 n.2).choose = (wt_ne.1 m.2).choose := congrArg Subtype.val h
      exact Subtype.ext ((P142.isJumpEnumeration.2 v).2 _ _ _ h1 (h2.trans (congrArg some h3.symm)))
    · rintro ⟨j, hj, hp⟩
      obtain ⟨n, hn⟩ := ((P142.isJumpEnumeration.2 v).1 j).1 hj
      have h0 : wt v p n ≠ 0 := wt_ne.2 ⟨j, hn, hp⟩
      refine ⟨⟨n, h0⟩, Subtype.ext ?_⟩
      exact Option.some.inj ((wt_ne.1 h0).choose_spec.1.symm.trans hn)

theorem slots_spec (v : CornerPath) (p : ℝ≥0 × Side → Prop) (n : {n | wt v p n ≠ 0}) : jumpEnumeration v n = some (slots v p n).1 :=
  (wt_ne.1 n.2).choose_spec.1

theorem wt_slots (v : CornerPath) (p : ℝ≥0 × Side → Prop) (n : {n | wt v p n ≠ 0}) :
    wt v p n = ENNReal.ofReal (|sideJump v (slots v p n).1.2 (slots v p n).1.1| ^ 2) := by
  have h := slots_spec v p n
  rw [← size_some h]
  unfold wt
  rw [ite_eq_left ⟨_, h, (slots v p n).2.2⟩]

/-- Two paths whose jumps correspond, with one factor for the sizes. -/
theorem over_jumps {v w : CornerPath} {p q : ℝ≥0 × Side → Prop} (e : {j // IsJump v j ∧ p j} ≃ {j // IsJump w j ∧ q j}) {s : ℝ} (hs : 0 < s)
    (h : ∀ j, |sideJump w (e j).1.2 (e j).1.1| = s * |sideJump v j.1.2 j.1.1|) (c : ℝ≥0∞) :
    chance ρ (wt w q) c = chance ρ (wt v p) (c / ENNReal.ofReal (s ^ 2)) := by
  have h0 : ENNReal.ofReal (s ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [← over_scale h0 ENNReal.ofReal_ne_top]
  have hS : {n | ENNReal.ofReal (s ^ 2) * wt v p n ≠ 0} = {n | wt v p n ≠ 0} := by
    ext n; change _ ≠ 0 ↔ _ ≠ 0; simp only [ne_eq, mul_eq_zero, h0, false_or]
  let e0 : {n | ENNReal.ofReal (s ^ 2) * wt v p n ≠ 0} ≃ {n | wt v p n ≠ 0} :=
    ⟨fun n => ⟨n.1, (Set.ext_iff.1 hS n.1).1 n.2⟩, fun n => ⟨n.1, (Set.ext_iff.1 hS n.1).2 n.2⟩, fun _ => rfl, fun _ => rfl⟩
  refine (over_equiv (e0.trans (((slots v p).trans e).trans (slots w q).symm)) (fun n => ?_) c).symm
  have e1 : wt v p n = wt v p (e0 n) := rfl
  rw [e1, wt_slots v p (e0 n), wt_slots w q]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [h, mul_pow, ENNReal.ofReal_mul (by positivity)]

end CriticalFK.P1591
