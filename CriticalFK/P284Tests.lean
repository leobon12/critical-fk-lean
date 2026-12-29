import CriticalFK.S41StatementsBeads
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! P284: the tests of beads form a multiplicative class, and a countable family of tests reads all points (start, field) of a chain. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical unitInterval
open CriticalFK.S41

namespace CriticalFK.P284

/-! ## Sums of tests -/

def tzero : BeadTest := ⟨fun _ => 0, continuous_const, ⟨0, fun _ => le_rfl⟩, fun _ => le_rfl, 1, one_pos, fun _ _ _ => rfl⟩

def tadd (g g' : BeadTest) : BeadTest where
  fn x := g.fn x + g'.fn x
  cont := g.cont.add g'.cont
  bdd := by
    obtain ⟨C, hC⟩ := g.bdd
    obtain ⟨D, hD⟩ := g'.bdd
    exact ⟨C + D, fun x => add_le_add (hC x) (hD x)⟩
  nonneg x := add_nonneg (g.nonneg x) (g'.nonneg x)
  cut := min g.cut g'.cut
  cut_pos := lt_min g.cut_pos g'.cut_pos
  small t d h := by
    show g.fn _ + g'.fn _ = 0
    rw [g.small t d (h.trans (min_le_left _ _)), g'.small t d (h.trans (min_le_right _ _)), add_zero]

/-- The perimeter of the state. -/
def mass (d : S04.DiskState) : ℝ := (d.2.2 : Measure ℂ).real univ

theorem mass_nonneg (d : S04.DiskState) : 0 ≤ mass d := measureReal_nonneg

theorem test_le (g : BeadTest) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t d, g.fn (t, d) ≤ C * mass d := by
  obtain ⟨C, hC⟩ := g.bdd
  have hC0 : 0 ≤ C := (g.nonneg (0, (0, 0, 0))).trans (hC _)
  refine ⟨C / g.cut, div_nonneg hC0 g.cut_pos.le, fun t d => ?_⟩
  by_cases h : mass d ≤ g.cut
  · rw [g.small t d h]; exact mul_nonneg (div_nonneg hC0 g.cut_pos.le) (mass_nonneg d)
  · push Not at h
    refine (hC _).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ g.cut_pos]
    exact mul_le_mul_of_nonneg_left h.le hC0

/-! ## Seen chains -/

variable {γ : ℝ}

theorem elim_len (r : RawChain HField) (s : Side) (n : ℕ) :
    (if (r n).isSome then len γ s (fieldAt r n) else 0) = (r n).elim 0 fun p => len γ s p.2 := by
  unfold fieldAt
  cases r n <;> simp

theorem seen_mass {r : RawChain HField} (h : Seen γ r) {n : ℕ} {p : ℝ × HField} (hp : r n = some p) :
    ENNReal.ofReal (mass (state γ p.2)) = len γ .left p.2 + len γ .right p.2 := by
  rw [mass, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact (h.1 n p hp).2.2.2

theorem seen_mass_pos {r : RawChain HField} (h : Seen γ r) {n : ℕ} {p : ℝ × HField} (hp : r n = some p) : 0 < mass (state γ p.2) := by
  have h1 := seen_mass h hp
  have h2 := (h.1 n p hp).1 .left
  exact ENNReal.ofReal_pos.1 (h1 ▸ h2.trans_le le_self_add)

/-- The sum of the perimeters is finite. -/
theorem seen_sum {r : RawChain HField} (h : Seen γ r) :
    ∑' n, (r n).elim 0 (fun p => ENNReal.ofReal (mass (state γ p.2))) < ⊤ := by
  have e : ∀ n, (r n).elim 0 (fun p => ENNReal.ofReal (mass (state γ p.2))) =
      (r n).elim 0 (fun p => len γ .left p.2) + (r n).elim 0 fun p => len γ .right p.2 := fun n => by
    cases hp : r n with
    | none => simp
    | some p => exact seen_mass h hp
  simp only [e]
  rw [ENNReal.tsum_add]
  exact ENNReal.add_lt_top.2 ⟨h.2.1 .left, h.2.1 .right⟩

/-- The value of the test at the bead `m`. -/
def term (γ : ℝ) (s : Side) (g : BeadTest) (r : RawChain HField) (m : ℕ) : ℝ :=
  (r m).elim 0 fun p => g.fn ((chainStart γ r s m).toReal, state γ p.2)

theorem laplace_eq (s : Side) (g : BeadTest) (r : RawChain HField) : laplace γ s g r = Real.exp (-∑' m, term γ s g r m) := rfl

theorem term_nonneg (s : Side) (g : BeadTest) (r : RawChain HField) (m : ℕ) : 0 ≤ term γ s g r m := by
  unfold term
  cases r m with
  | none => exact le_rfl
  | some p => exact g.nonneg _

theorem summable_mass {r : RawChain HField} (h : Seen γ r) : Summable fun n => (r n).elim 0 fun p => mass (state γ p.2) := by
  have h1 := seen_sum h
  have e : ∀ n, (r n).elim 0 (fun p => ENNReal.ofReal (mass (state γ p.2))) = ENNReal.ofReal ((r n).elim 0 fun p => mass (state γ p.2)) :=
    fun n => by cases r n <;> simp
  simp only [e] at h1
  refine (ENNReal.summable_toReal h1.ne).congr fun n => ENNReal.toReal_ofReal ?_
  cases r n with
  | none => exact le_rfl
  | some p => exact mass_nonneg _

theorem summable_term {r : RawChain HField} (h : Seen γ r) (s : Side) (g : BeadTest) : Summable (term γ s g r) := by
  obtain ⟨C, hC, hg⟩ := test_le g
  refine Summable.of_nonneg_of_le (term_nonneg s g r) (fun n => ?_) ((summable_mass h).mul_left C)
  unfold term
  cases r n with
  | none => simp
  | some p => exact hg _ _

theorem laplace_zero (s : Side) (r : RawChain HField) : laplace γ s tzero r = 1 := by
  have e : ∀ m, term γ s tzero r m = 0 := fun m => by unfold term; cases r m <;> rfl
  simp [laplace_eq, e]

/-- **The class of tests is multiplicative.** -/
theorem laplace_add {r : RawChain HField} (h : Seen γ r) (s : Side) (g g' : BeadTest) :
    laplace γ s (tadd g g') r = laplace γ s g r * laplace γ s g' r := by
  have e : ∀ m, term γ s (tadd g g') r m = term γ s g r m + term γ s g' r m := fun m => by
    unfold term
    cases r m with
    | none => simp
    | some p => rfl
  rw [laplace_eq, laplace_eq, laplace_eq, ← Real.exp_add]
  simp only [e]
  rw [(summable_term h s g).tsum_add (summable_term h s g'), neg_add]

theorem laplace_mem (s : Side) (g : BeadTest) (r : RawChain HField) : laplace γ s g r ∈ I :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (tsum_nonneg (term_nonneg s g r)))⟩

/-! ## The countable family -/

/-- The coordinates of a point: its start and countably many values of the field. -/
abbrev Co : Type := Option LQGMetric.CoordJ

theorem continuous_eval (φ : Test quantumStrip) : Continuous fun h : S04.StripField => h φ :=
  (continuous_apply φ).comp continuous_induced_dom

def coord (x : ℝ × S04.DiskState) : Co → I
  | none => ⟨Real.sigmoid x.1, Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
  | some c => ⟨Real.sigmoid (x.2.1 (LQGMetric.comb quantumStrip c)), Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩

theorem continuous_coord (i : Co) : Continuous fun x => (coord x i : ℝ) := by
  cases i with
  | none => exact differentiable_sigmoid.continuous.comp continuous_fst
  | some c => exact differentiable_sigmoid.continuous.comp ((continuous_eval _).comp continuous_snd.fst)

/-- The coordinates determine the start and the field. -/
theorem coord_inj {x y : ℝ × S04.DiskState} (h : coord x = coord y) : x.1 = y.1 ∧ x.2.1 = y.2.1 := by
  refine ⟨Real.sigmoid_injective (congrArg Subtype.val (congrFun h none)), ?_⟩
  refine LQGMetric.injective_pairJ quantumStrip (funext fun c => ?_)
  exact Real.sigmoid_injective (congrArg Subtype.val (congrFun h (some c)))

/-- The cutoff of the perimeter. -/
def cutoff (n : ℕ) (m : ℝ) : ℝ := min 1 (max 0 ((n + 1) * m - 1))

theorem cutoff_nonneg (n : ℕ) (m : ℝ) : 0 ≤ cutoff n m := le_min zero_le_one (le_max_left _ _)
theorem cutoff_le (n : ℕ) {m : ℝ} (hm : 0 ≤ m) : cutoff n m ≤ (n + 1) * m :=
  (min_le_right _ _).trans (max_le (by positivity) (by linarith))

theorem continuous_mass : Continuous mass := by
  have e : mass = fun d : S04.DiskState => ((d.2.2.mass : ℝ≥0) : ℝ) := rfl
  rw [e]
  exact NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_snd.snd)

theorem mul_le_one' {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

/-- **The tests of the countable family**: a cutoff times a monomial in the coordinates. -/
def test (j : ℕ × List Co) : BeadTest where
  fn x := cutoff j.1 (mass x.2) * (j.2.map fun i => (coord x i : ℝ)).prod
  cont := by
    refine Continuous.mul ?_ (continuous_list_prod _ fun i _ => continuous_coord i)
    have := continuous_mass
    unfold cutoff
    fun_prop
  bdd := by
    refine ⟨1, fun x => ?_⟩
    have h1 : (j.2.map fun i => (coord x i : ℝ)).prod ≤ 1 := by
      induction j.2 with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.prod_cons]
        exact mul_le_one' (coord x a).2.2 (List.prod_nonneg fun y hy => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy; exact (coord x i).2.1) ih
    exact mul_le_one' (min_le_left _ _) (List.prod_nonneg fun y hy => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy; exact (coord x i).2.1) h1
  nonneg x := mul_nonneg (cutoff_nonneg _ _) (List.prod_nonneg fun y hy => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy; exact (coord x i).2.1)
  cut := 1 / ((j.1 : ℝ) + 1)
  cut_pos := by positivity
  small t d h := by
    have h1 : ((j.1 : ℝ) + 1) * mass d - 1 ≤ 0 := by
      have : (0 : ℝ) < (j.1 : ℝ) + 1 := by positivity
      have h2 : mass d ≤ 1 / ((j.1 : ℝ) + 1) := h
      rw [le_div_iff₀ this] at h2
      linarith
    show cutoff j.1 (mass d) * _ = 0
    rw [cutoff, max_eq_left h1]
    simp

end CriticalFK.P284
