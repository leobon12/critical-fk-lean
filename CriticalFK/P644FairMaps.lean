import CriticalFK.P644FairSym
import CriticalFK.P208Labels
import CriticalFK.P201Window

/-! P644, seventh part: the two symmetries. The second one exchanges the sides of a wall; the new point of the left
side lies in a rational ball of the old right side and remembers the whole old wall, so that the map is injective. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P644.Fair
open S10

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel

theorem measurable_mk {X : Type} [MeasurableSpace X] {L : X → ST3.Loop} {q : X → Sph} {l : X → ℤ}
    (h1 : Measurable L) (h2 : Measurable q) (h3 : Measurable l) :
    Measurable fun x => (⟨L x, q x, l x⟩ : Wall) :=
  P206.measurable_wallDecode.comp (h1.prodMk (h2.prodMk h3))

theorem datum_eq (W : Wall) (s : Side) : W.datum s = (W.level : ℝ) * heightGap + s.sign * heightGap := rfl

/-- The shift by half a period. -/
def up : Sym where
  e := 1
  c₀ := 2 * heightGap
  k l := -((l + 2) / 4)
  T W := ⟨W.loop, W.leftPoint, (W.level + 2) % 4⟩
  π := id
  he := Or.inl rfl
  hπ := Or.inl fun _ => rfl
  mT := measurable_mk P209.measurable_loop P209.measurable_leftPoint
    ((measurable_of_countable fun l : ℤ => (l + 2) % 4).comp P209.measurable_level)
  loop _ := rfl
  valid _ h := h
  side _ _ _ := rfl
  parity p W h := by
    unfold WallParity at h ⊢
    show (W.level + 2) % 4 % 2 = _
    rw [← h]; omega
  level W := by
    show 0 ≤ (W.level + 2) % 4 ∧ (W.level + 2) % 4 < 4
    omega
  datum W s := by
    rw [datum_eq, datum_eq]
    show (((W.level + 2) % 4 : ℤ) : ℝ) * heightGap + _ = 1 * ((W.level : ℝ) * heightGap + s.sign * heightGap) + _
    rw [Int.emod_def]
    unfold commonPeriod
    push_cast; ring
  inj W hW V hV h := by
    have k1 := congrArg Wall.loop h
    have k2 := congrArg Wall.leftPoint h
    have k3 := congrArg Wall.level h
    have h1 : W.loop = V.loop := k1
    have h2 : W.leftPoint = V.leftPoint := k2
    have h3 : (W.level + 2) % 4 = (V.level + 2) % 4 := k3
    have h4 : W.level = V.level := by have := hW.2; have := hV.2; omega
    cases W; cases V; cases h1; cases h2; cases h4; rfl

/-! ### A point of the right side -/

/-- Compact rational disks. -/
def disk (n : ℕ) : Set ℂ := closedBall (rationalPoint n.unpair.1) (((n.unpair.2 + 1 : ℝ)⁻¹) / 2)

theorem exists_disk {O : Set ℂ} (hO : IsOpen O) (hn : O.Nonempty) : ∃ n, disk n ⊆ O := by
  obtain ⟨z, hz⟩ := hn
  obtain ⟨n, -, h⟩ := P201.exists_bl hO hz
  have e := P201.bl_pair n.unpair.1 n.unpair.2
  rw [Nat.pair_unpair] at e
  rw [e] at h
  refine ⟨n, Subset.trans (closedBall_subset_ball (ε₂ := ((n.unpair.2 : ℝ) + 1)⁻¹) ?_) h⟩
  have : (0 : ℝ) < ((n.unpair.2 : ℝ) + 1)⁻¹ := by positivity
  linarith

def Good (U : Window) (n : ℕ) : Prop := disk n ⊆ points U ∨ ∀ m, ¬ disk m ⊆ points U

theorem exists_good (U : Window) : ∃ n, Good U n := by
  by_cases h : ∃ n, disk n ⊆ points U
  · exact h.imp fun _ hn => Or.inl hn
  · exact ⟨0, Or.inr (not_exists.1 h)⟩

/-- The number of the first rational disk inside a window. -/
def first (U : Window) : ℕ := Nat.find (exists_good U)

theorem first_sub {U : Window} (hn : (points U).Nonempty) : disk (first U) ⊆ points U := by
  refine (Nat.find_spec (exists_good U)).resolve_right fun h => ?_
  obtain ⟨n, h1⟩ := exists_disk U.isOpen hn
  exact h n h1

theorem measurable_first : Measurable fun W : Wall => first (P202.sw .right W) := by
  have h (m : ℕ) : MeasurableSet {W : Wall | disk m ⊆ points (P202.sw .right W)} :=
    P202.measurableSet_sub_sw .right (isCompact_closedBall _ _)
  have e : {W : Wall | ∀ m, ¬ disk m ⊆ points (P202.sw .right W)} =
      ⋂ m, {W : Wall | disk m ⊆ points (P202.sw .right W)}ᶜ := by ext W; simp
  have h2 : MeasurableSet {W : Wall | ∀ m, ¬ disk m ⊆ points (P202.sw .right W)} := by
    rw [e]; exact MeasurableSet.iInter fun m => (h m).compl
  exact measurable_find (fun W => exists_good (P202.sw .right W)) fun n => (h n).union h2

/-- An injective real code of the walls. -/
def code : Wall → ℝ := Classical.choose (exists_measurableEmbedding_real Wall)

theorem code_spec : MeasurableEmbedding code := Classical.choose_spec (exists_measurableEmbedding_real Wall)

/-- The offset in the disk, which contains the whole wall. -/
def off (W : Wall) : ℝ := Real.arctan (code W) / 2

theorem off_inj : Function.Injective off := fun _ _ h =>
  code_spec.injective (Real.arctan_injective (div_left_injective₀ two_ne_zero h))

theorem abs_off (W : Wall) : |off W| ≤ 1 := by
  have h1 := Real.neg_pi_div_two_lt_arctan (code W)
  have h2 := Real.arctan_lt_pi_div_two (code W)
  have h3 := Real.pi_lt_four
  unfold off
  rw [abs_le]; constructor <;> linarith

/-- The new marked point. -/
def spot (n : ℕ) (t : ℝ) : ℂ := rationalPoint n.unpair.1 + ((((n.unpair.2 + 1 : ℝ)⁻¹) / 2 * t : ℝ) : ℂ)

theorem spot_mem (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) : spot n t ∈ disk n := by
  have h0 : (0 : ℝ) < ((n.unpair.2 : ℝ) + 1)⁻¹ / 2 := by positivity
  rw [disk, mem_closedBall, dist_eq_norm, spot, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos h0]
  exact mul_le_of_le_one_right h0.le ht

theorem spot_inj (n : ℕ) : Function.Injective (spot n) := fun a b h => by
  have h0 : (0 : ℝ) < ((n.unpair.2 : ℝ) + 1)⁻¹ / 2 := by positivity
  exact mul_left_cancel₀ h0.ne' (Complex.ofReal_injective (add_left_cancel h))

def newPoint (W : Wall) : ℂ := spot (first (P202.sw .right W)) (off W)

theorem measurable_off : Measurable off := (Real.measurable_arctan.comp code_spec.measurable).div_const 2

theorem measurable_spot (n : ℕ) : Measurable (spot n) := by
  unfold spot
  exact measurable_const.add (Complex.measurable_ofReal.comp (measurable_const.mul measurable_id))

theorem measurable_newPoint : Measurable newPoint := by
  have h2 : Measurable (Function.uncurry spot) := measurable_from_prod_countable_right measurable_spot
  have h3 : Measurable fun W : Wall => (first (P202.sw .right W), off W) := measurable_first.prodMk measurable_off
  have e : newPoint = Function.uncurry spot ∘ fun W : Wall => (first (P202.sw .right W), off W) := rfl
  rw [e]
  exact h2.comp h3

theorem newPoint_mem {W : Wall} (hW : W.Valid) : pt (newPoint W) ∈ W.right := by
  have h1 : newPoint W ∈ points (P202.sw .right W) :=
    first_sub (by rw [P202.sw_eq hW]; exact P202.sideWindow_nonempty hW _) (spot_mem _ (abs_off W))
  rw [P202.sw_eq hW, P209.points_sideWindow hW] at h1
  exact h1

/-- The wall with the other orientation and the level `-l`. -/
def turn (W : Wall) : Wall := ⟨W.loop, pt (newPoint W), (-W.level) % 4⟩

theorem turn_left {W : Wall} (hW : W.Valid) : (turn W).left = W.right :=
  (P209.wall_sides hW).symm.compA (newPoint_mem hW)

theorem turn_right {W : Wall} (hW : W.Valid) : (turn W).right = W.left := by
  show W.loop.traceᶜ \ (turn W).left = _
  rw [turn_left hW]
  have h := P209.wall_sides hW
  rw [← h.union, union_sdiff_right]
  exact h.disj.sdiff_eq_left

/-- The reflection of the field. -/
def neg : Sym where
  e := -1
  c₀ := 0
  k l := -((-l) / 4)
  T := turn
  π := Side.opp
  he := Or.inr rfl
  hπ := Or.inr fun _ => rfl
  mT := measurable_mk P209.measurable_loop (OnePoint.continuous_coe.measurable.comp measurable_newPoint)
    ((measurable_of_countable fun l : ℤ => (-l) % 4).comp P209.measurable_level)
  loop _ := rfl
  valid W h := ⟨h.1, fun hx => (newPoint_mem h).1 hx⟩
  side W h s := by cases s; exacts [turn_left h, turn_right h]
  parity p W h := by
    unfold WallParity at h ⊢
    show (-W.level) % 4 % 2 = _
    rw [← h]; omega
  level W := by
    show 0 ≤ (-W.level) % 4 ∧ (-W.level) % 4 < 4
    omega
  datum W s := by
    have h : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
    rw [datum_eq, datum_eq, h]
    show (((-W.level) % 4 : ℤ) : ℝ) * heightGap + _ = _
    rw [Int.emod_def]
    unfold commonPeriod
    push_cast; ring
  inj W hW V hV h := by
    have k2 := congrArg Wall.leftPoint h
    have h2 : newPoint W = newPoint V := OnePoint.coe_injective k2
    have h3 : W.right = V.right := by
      have := congrArg Wall.left h
      rwa [turn_left hW.1, turn_left hV.1] at this
    have h4 : P202.sw .right W = P202.sw .right V := by
      rw [P202.sw_eq hW.1, P202.sw_eq hV.1]
      exact congrArg (fun A => win (pt ⁻¹' A)) h3
    unfold newPoint at h2
    rw [h4] at h2
    exact off_inj (spot_inj _ h2)

end CriticalFK.P644.Fair
