import CriticalFK.P896Cuts

/-! P896: the clocks of a coded walk, availability of its cuts, exact ranges. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P896
open I01 P502

/-- The clock of the `i`-th vertex, exactly the one used by `walkVertex`. -/
def clock (w : WalkCode) (i : ℕ) : unitInterval :=
  projIcc 0 1 zero_le_one ((i:ℝ) / w.steps.length)

theorem walkVertex_eq {k : ℕ} (x : FiniteSample k) (w : WalkCode) (q : WalkChart) (i : ℕ) :
    walkVertex x w q i = walkDraw x w q (clock w i) := rfl

/-- The affine time change of a cut. -/
def cutTime (w : WalkCode) (a b : ℕ) (t : unitInterval) : unitInterval :=
  projIcc 0 1 zero_le_one (((a:ℝ) + t * ((b:ℝ) - a)) / w.steps.length)

theorem cutTime_continuous (w : WalkCode) (a b : ℕ) : Continuous (cutTime w a b) :=
  continuous_projIcc.comp (by fun_prop)

theorem frac_mem (w : WalkCode) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ w.steps.length) :
    r / w.steps.length ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg h0 (Nat.cast_nonneg _), div_le_one_of_le₀ h1 (Nat.cast_nonneg _)⟩

theorem affine_mem {a b : ℕ} (hab : a ≤ b) (t : unitInterval) :
    (a:ℝ) ≤ a + t * ((b:ℝ) - a) ∧ (a:ℝ) + t * ((b:ℝ) - a) ≤ b := by
  have h : (0:ℝ) ≤ (b:ℝ) - a := sub_nonneg.mpr (by exact_mod_cast hab)
  have := t.2.1
  have := t.2.2
  constructor <;> nlinarith

theorem cutTime_coe (w : WalkCode) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.steps.length)
    (t : unitInterval) :
    (cutTime w a b t : ℝ) = ((a:ℝ) + t * ((b:ℝ) - a)) / w.steps.length := by
  have h := affine_mem hab t
  have hb' : (b:ℝ) ≤ w.steps.length := by exact_mod_cast hb
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one
    (frac_mem w ((Nat.cast_nonneg a).trans h.1) (h.2.trans hb')))

theorem clock_coe (w : WalkCode) {i : ℕ} (hi : i ≤ w.steps.length) :
    (clock w i : ℝ) = (i:ℝ) / w.steps.length :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one
    (frac_mem w (Nat.cast_nonneg i) (by exact_mod_cast hi)))

theorem cutTime_zero (w : WalkCode) (a b : ℕ) : cutTime w a b 0 = clock w a := by
  simp [cutTime, clock]

theorem cutTime_one (w : WalkCode) (a b : ℕ) : cutTime w a b 1 = clock w b := by
  simp [cutTime, clock]

theorem clock_zero (w : WalkCode) : clock w 0 = 0 := by
  apply Subtype.ext
  rw [clock_coe w (Nat.zero_le _)]
  simp

theorem clock_last (w : WalkCode) (h : 0 < w.steps.length) : clock w w.steps.length = 1 := by
  apply Subtype.ext
  rw [clock_coe w le_rfl]
  exact div_self (by exact_mod_cast h.ne')

theorem clock_mono (w : WalkCode) : Monotone (clock w) := fun i j hij =>
  monotone_projIcc _ (div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg _))

theorem cutTime_range (w : WalkCode) (h : 0 < w.steps.length) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ w.steps.length) :
    range (cutTime w a b) = Icc (clock w a) (clock w b) := by
  have hN : (0:ℝ) < w.steps.length := by exact_mod_cast h
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    have ht := affine_mem hab t
    constructor <;> rw [← Subtype.coe_le_coe, cutTime_coe w hab hb]
    · rw [clock_coe w (hab.trans hb)]
      exact div_le_div_of_nonneg_right ht.1 hN.le
    · rw [clock_coe w hb]
      exact div_le_div_of_nonneg_right ht.2 hN.le
  · have := intermediate_value_univ (0 : unitInterval) 1 (cutTime_continuous w a b)
    rwa [cutTime_zero, cutTime_one] at this

theorem walkPoint_part {k : ℕ} {x : FiniteSample k} {w : WalkCode} (hw : w.Valid x) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ w.steps.length) (t : unitInterval) :
    walkPoint x (w.part a b) t = walkPoint x w (cutTime w a b t) := by
  rw [walkPoint_eq, walkPoint_eq, cutTime_coe w hab hb, liftWalk_part hw hab hb t.2.1 t.2.2]

theorem draw_spec {k : ℕ} {x : FiniteSample k} {w : WalkCode} {q : WalkChart}
    (h : walkAvailable x w q) : Draws x w q (walkDraw x w q) := by
  unfold walkDraw
  rw [dite_eq_left h.2]
  exact h.2.choose_spec

theorem part_available {k : ℕ} {x : FiniteSample k} {w : WalkCode} {q : WalkChart}
    (h : walkAvailable x w q) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.steps.length) :
    walkAvailable x (w.part a b) q :=
  ⟨part_valid h.1 hab hb, (walkDraw x w q).comp ⟨_, cutTime_continuous w a b⟩, fun t =>
    (draw_spec h (cutTime w a b t)).trans (walkPoint_part h.1 hab hb t).symm⟩

theorem walkDraw_part {k : ℕ} {x : FiniteSample k} {w : WalkCode} {q : WalkChart}
    (h : walkAvailable x w q) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.steps.length)
    (t : unitInterval) :
    walkDraw x (w.part a b) q t = walkDraw x w q (cutTime w a b t) := by
  apply (chartEmbedding_open q).injective
  exact (draw_spec (part_available h hab hb) t).trans
    ((walkPoint_part h.1 hab hb t).trans (draw_spec h _).symm)

theorem range_part {k : ℕ} {x : FiniteSample k} {w : WalkCode} {q : WalkChart}
    (h : walkAvailable x w q) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.steps.length) :
    range (walkDraw x (w.part a b) q) = walkDraw x w q '' range (cutTime w a b) := by
  rw [← range_comp]
  exact congrArg range (funext (walkDraw_part h hab hb))

theorem walkDraw_empty {k : ℕ} {x : FiniteSample k} {w : WalkCode} {q : WalkChart}
    (h : walkAvailable x w q) (h0 : w.steps.length = 0) (s t : unitInterval) :
    walkDraw x w q s = walkDraw x w q t := by
  apply (chartEmbedding_open q).injective
  refine (draw_spec h s).trans (Eq.trans ?_ (draw_spec h t).symm)
  rw [walkPoint_eq, walkPoint_eq, liftWalk_empty _ w h0, liftWalk_empty _ w h0]

theorem Gap1_of : CriticalFK.P502.Gap1 := by
  intro k x q w h
  refine ⟨?_, ?_, ?_, fun h0 t => walkDraw_empty h h0 t 0, ?_⟩
  · rw [walkVertex_eq, clock_zero]
  · rcases Nat.eq_zero_or_pos w.steps.length with h0 | h0
    · exact walkDraw_empty h h0 _ _
    · rw [walkVertex_eq, clock_last w h0]
  · intro a b hab hb
    refine ⟨part_available h hab hb, part_length w hb, ?_, ?_, ?_⟩
    · rw [walkDraw_part h hab hb, cutTime_zero, walkVertex_eq]
    · rw [walkDraw_part h hab hb, cutTime_one, walkVertex_eq]
    · rw [range_part h hab hb]
      exact image_subset_range _ _
  · intro h0
    refine ⟨fun a => clock w a.val, fun a b hab => clock_mono w hab, clock_zero w,
      clock_last w h0, fun a => rfl, fun a b hab => ?_⟩
    have hb : b.val ≤ w.steps.length := Nat.lt_succ_iff.mp b.isLt
    rw [range_part h hab hb, cutTime_range w h0 hab hb]

#print axioms Gap1_of
end CriticalFK.P896
