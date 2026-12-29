import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.IntermediateValue

/-! P1387: an injective path around the circle has a monotone real lift; the twist of the disk with a given increasing
lift on the circle and equal to the identity near 0. -/
noncomputable section
open Set Filter Topology Metric
open scoped Real
namespace CriticalFK.P1387

theorem exp_eq_iff {x y : ℝ} : Circle.exp x = Circle.exp y ↔ ∃ m : ℤ, x = y + m * (2 * π) := by
  rw [Circle.exp_eq_exp]

/-- A real lift, up to the sign of the turn. -/
theorem exists_lift {c : ℝ → Circle} (hc : Continuous c) (hi : ∀ x y, c x = c y ↔ Circle.exp x = Circle.exp y) :
    ∃ σ : ℝ → ℝ, Continuous σ ∧ (∀ x, Circle.exp (σ x) = c x) ∧
      ((StrictMono σ ∧ ∀ x, σ (x + 2 * π) = σ x + 2 * π) ∨ (StrictAnti σ ∧ ∀ x, σ (x + 2 * π) = σ x - 2 * π)) := by
  obtain ⟨y₀, hy₀⟩ := Circle.exp_surjective (c 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨c, hc⟩ 0 y₀ hy₀
  have hσ : ∀ x, Circle.exp (F x) = c x := fun x => congrFun hF x
  have hF' : Continuous F := F.continuous
  generalize (F : ℝ → ℝ) = σ at hσ hF'
  have hpi := Real.pi_pos
  have key : ∀ x y, σ x = σ y → ∃ m : ℤ, x = y + m * (2 * π) := fun x y h =>
    exp_eq_iff.1 ((hi x y).1 (by rw [← hσ, ← hσ, h]))
  have hN : ∀ x, ∃ n : ℤ, σ (x + 2 * π) = σ x + n * (2 * π) := fun x =>
    exp_eq_iff.1 (by rw [hσ, hσ, hi, Circle.exp_add, Circle.exp_two_pi, mul_one])
  choose N hN using hN
  have hNc : Continuous N := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have : ((↑) : ℤ → ℝ) ∘ N = fun x => (σ (x + 2 * π) - σ x) / (2 * π) := by
      funext x; simp only [Function.comp, hN]; field_simp; ring
    rw [this]; fun_prop
  have hNn : ∀ x, N x = N 0 := fun x => PreconnectedSpace.constant inferInstance hNc
  set n := N 0
  have hn : ∀ x, σ (x + 2 * π) = σ x + n * (2 * π) := fun x => by rw [hN, hNn]
  have hm : ∀ (m : ℤ) x, σ (x + m * (2 * π)) = σ x + m * (n * (2 * π)) := by
    intro m
    induction m using Int.induction_on with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have := hn (x + k * (2 * π))
      push_cast at ih ⊢
      rw [show x + (k + 1) * (2 * π) = x + k * (2 * π) + 2 * π by ring, this, ih]; ring
    | pred k ih =>
      intro x
      have := hn (x + (-k - 1) * (2 * π))
      push_cast at ih ⊢
      rw [show x + (-k - 1) * (2 * π) + 2 * π = x + -k * (2 * π) by ring, ih] at this
      linarith
  -- two points of one closed turn with the same value are its ends
  have hends : ∀ x ∈ Icc (0 : ℝ) (2 * π), ∀ y ∈ Icc (0 : ℝ) (2 * π), σ x = σ y →
      x = y ∨ (x = 0 ∧ y = 2 * π) ∨ (x = 2 * π ∧ y = 0) := by
    intro x hx y hy h
    obtain ⟨m, hm'⟩ := key x y h
    have h1 : (m : ℝ) < 2 := by by_contra h; push Not at h; nlinarith [hx.1, hx.2, hy.1, hy.2]
    have h2 : (-2 : ℝ) < m := by by_contra h; push Not at h; nlinarith [hx.1, hx.2, hy.1, hy.2]
    have h1' : m < 2 := by exact_mod_cast h1
    have h2' : -2 < m := by exact_mod_cast h2
    have : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl | rfl
    · right; left; push_cast at hm'; constructor <;> linarith [hx.1, hy.2]
    · left; simpa using hm'
    · right; right; push_cast at hm'; constructor <;> linarith [hx.2, hy.1]
  have hσ2 : σ (2 * π) = σ 0 + n * (2 * π) := by simpa using hn 0
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_mul, add_zero] at hσ2
    have hv1 : (σ 0 + σ π) / 2 ∈ uIcc (σ 0) (σ π) := by
      rw [mem_uIcc]; rcases le_total (σ 0) (σ π) with h | h
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    have hv2 : (σ 0 + σ π) / 2 ∈ uIcc (σ π) (σ (2 * π)) := by rw [hσ2, uIcc_comm]; exact hv1
    obtain ⟨x, hx, hx'⟩ := intermediate_value_uIcc hF'.continuousOn hv1
    obtain ⟨y, hy, hy'⟩ := intermediate_value_uIcc hF'.continuousOn hv2
    rw [uIcc_of_le hpi.le] at hx
    rw [uIcc_of_le (by linarith)] at hy
    have hne : σ 0 ≠ σ π := fun h => by
      rcases hends 0 ⟨le_rfl, by linarith⟩ π ⟨hpi.le, by linarith⟩ h with h | ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
    rcases hends x ⟨hx.1, by linarith [hx.2]⟩ y ⟨by linarith [hy.1], hy.2⟩ (hx'.trans hy'.symm) with h | h | h
    · have : x = π := le_antisymm hx.2 (h ▸ hy.1)
      rw [this] at hx'; exact hne (by linarith)
    · rw [h.1] at hx'; exact hne (by linarith)
    · linarith [h.1, hx.2]
  have hinj : Function.Injective σ := by
    intro x y h
    obtain ⟨m, rfl⟩ := key x y h
    rw [hm] at h
    have h3 : (m : ℝ) * (n * (2 * π)) = 0 := by linarith
    have h4 : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    have h5 : (m : ℝ) = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact h
      · exact absurd h (mul_ne_zero h4 (by positivity))
    rw [h5]; ring
  -- no value in the open turn differs from σ 0 by one full turn
  have hno : ∀ s : ℤ, (s = 1 ∨ s = -1) → σ 0 + s * (2 * π) ∈ uIcc (σ 0) (σ (2 * π)) → n = s := by
    intro s hs hv
    obtain ⟨x, hx, hx'⟩ := intermediate_value_uIcc hF'.continuousOn hv
    rw [uIcc_of_le (by positivity)] at hx
    have hs0 : (s : ℝ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    obtain ⟨m, hmx⟩ := exp_eq_iff.1 ((hi x 0).1 (by
      rw [← hσ, ← hσ, exp_eq_iff]; exact ⟨s, hx'⟩))
    rw [hmx, hm] at hx'
    have h2 : (m : ℝ) * n = s := by
      have : ((m : ℝ) * n - s) * (2 * π) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    have h3 : m * n = s := by exact_mod_cast h2
    have hm0 : (0 : ℝ) ≤ m := by by_contra h; push Not at h; nlinarith [hx.1]
    have hm1 : (m : ℝ) ≤ 1 := by by_contra h; push Not at h; nlinarith [hx.2]
    have hm0' : 0 ≤ m := by exact_mod_cast hm0
    have hm1' : m ≤ 1 := by exact_mod_cast hm1
    have : m = 0 ∨ m = 1 := by omega
    rcases this with h | h
    · rw [h, zero_mul] at h3; rcases hs with rfl | rfl <;> omega
    · rw [h, one_mul] at h3; exact h3
  refine ⟨σ, hF', hσ, ?_⟩
  rcases hF'.strictMono_of_inj hinj with h | h
  · have h1 : (0 : ℝ) < n := by
      have := h (show (0 : ℝ) < 2 * π by positivity)
      by_contra h'; push Not at h'; nlinarith
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast (by exact_mod_cast h1 : (0 : ℤ) < n)
    have : n = 1 := hno 1 (Or.inl rfl) (by
      rw [hσ2, mem_uIcc]; left; push_cast; constructor <;> nlinarith)
    exact Or.inl ⟨h, fun x => by rw [hn, this]; push_cast; ring⟩
  · have h1 : (n : ℝ) < 0 := by
      have := h (show (0 : ℝ) < 2 * π by positivity)
      by_contra h'; push Not at h'; nlinarith
    have h2 : (n : ℝ) ≤ -1 := by
      have : n < 0 := by exact_mod_cast h1
      exact_mod_cast (by omega : n ≤ -1)
    have : n = -1 := hno (-1) (Or.inr rfl) (by
      rw [hσ2, mem_uIcc]; right; push_cast; constructor <;> nlinarith)
    exact Or.inr ⟨h, fun x => by rw [hn, this]; push_cast; ring⟩

theorem polar (z : ℂ) : z = (‖z‖ : ℂ) * (Circle.exp z.arg : ℂ) := by
  rw [Circle.coe_exp]; exact (Complex.norm_mul_exp_arg_mul_I z).symm

/-- **The twist.** -/
theorem exists_twist {σ : ℝ → ℝ} (hc : Continuous σ) (hs : StrictMono σ) (hp : ∀ x, σ (x + 2 * π) = σ x + 2 * π) :
    ∃ R : ℂ → ℂ, Continuous R ∧ Function.Bijective R ∧ (∀ z, ‖R z‖ = ‖z‖) ∧ (∀ z, ‖z‖ < 1 / 2 → R z = z) ∧
      ∀ x : ℝ, R (Circle.exp x) = Circle.exp (σ x) := by
  have hpi := Real.pi_pos
  have hper : Function.Periodic (fun x => σ x - x) (2 * π) := fun x => by
    change σ (x + 2 * π) - (x + 2 * π) = σ x - x
    rw [hp]; ring
  let D : Real.Angle → ℝ := hper.lift
  have hD : ∀ x : ℝ, D (x : Real.Angle) = σ x - x := fun x => hper.lift_coe x
  have hDc : Continuous D := continuous_quot_lift _ (hc.sub continuous_id)
  let χ : ℝ → ℝ := fun r => min 1 (max 0 (2 * r - 1))
  have hχc : Continuous χ := by fun_prop
  have hχ0 : ∀ r, 0 ≤ χ r := fun r => le_min zero_le_one (le_max_left _ _)
  have hχ1 : ∀ r, χ r ≤ 1 := fun r => min_le_left _ _
  let R : ℂ → ℂ := fun z => z * (Circle.exp (χ ‖z‖ * D (z.arg : Real.Angle)) : ℂ)
  have hn : ∀ z, ‖R z‖ = ‖z‖ := fun z => by
    simp only [R]; rw [norm_mul, Circle.norm_coe, mul_one]
  have hsmall : ∀ z, ‖z‖ < 1 / 2 → R z = z := fun z hz => by
    have : χ ‖z‖ = 0 := by
      simp only [χ]; rw [max_eq_left (by linarith)]; norm_num
    simp [R, this]
  let τ : ℝ → ℝ → ℝ := fun s x => x + s * (σ x - x)
  -- the twist in polar coordinates
  have hR : ∀ r : ℝ, 0 < r → ∀ x : ℝ, R (r * (Circle.exp x : ℂ)) = r * (Circle.exp (τ (χ r) x) : ℂ) := by
    intro r hr x
    have h1 : ‖(r : ℂ) * (Circle.exp x : ℂ)‖ = r := by simp [abs_of_pos hr]
    have h2 : (((r : ℂ) * (Circle.exp x : ℂ)).arg : Real.Angle) = (x : Real.Angle) := by
      rw [Complex.arg_real_mul _ hr, Circle.coe_exp, Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod]
    simp only [R]
    rw [h1, h2, hD, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
  have hτc : ∀ s, Continuous (τ s) := fun s => by fun_prop
  have hτm : ∀ s, 0 ≤ s → s ≤ 1 → StrictMono (τ s) := by
    intro s h0 h1 x y hxy
    have h2 := hs hxy
    simp only [τ]
    rcases h0.eq_or_lt with rfl | h0
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hxy.le), mul_pos h0 (sub_pos.2 h2)]
  have hσm : ∀ (m : ℤ) x, σ (x + m * (2 * π)) - (x + m * (2 * π)) = σ x - x := fun m x => by
    simpa [zsmul_eq_mul] using hper.zsmul m x
  have hτp : ∀ s (m : ℤ) x, τ s (x + m * (2 * π)) = τ s x + m * (2 * π) := fun s m x => by
    simp only [τ, hσm]; ring
  have hτs : ∀ s, Function.Surjective (τ s) := by
    intro s y
    obtain ⟨k, hk⟩ := exists_nat_ge (|y - τ s 0| / (2 * π))
    rw [div_le_iff₀ (by positivity)] at hk
    have h1 := abs_le.1 hk
    have a := hτp s k 0
    have b := hτp s (-k) 0
    push_cast at a b
    exact mem_range_of_exists_le_of_exists_ge (hτc s) ⟨_, by rw [b]; linarith [h1.1]⟩ ⟨_, by rw [a]; linarith [h1.2]⟩
  refine ⟨R, ?_, ⟨?_, ?_⟩, hn, hsmall, fun x => ?_⟩
  · refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z = 0
    · subst hz
      refine (continuousAt_id (x := (0 : ℂ))).congr ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with w hw
      exact (hsmall w (mem_ball_zero_iff.1 hw)).symm
    · have h1 : ContinuousAt (fun w : ℂ => D (w.arg : Real.Angle)) z :=
        ContinuousAt.comp (f := fun w : ℂ => (w.arg : Real.Angle)) hDc.continuousAt
          (Complex.continuousAt_arg_coe_angle hz)
      have h2 : ContinuousAt (fun w : ℂ => χ ‖w‖ * D (w.arg : Real.Angle)) z :=
        (hχc.comp continuous_norm).continuousAt.mul h1
      have h3 : Continuous fun x : ℝ => (Circle.exp x : ℂ) := continuous_subtype_val.comp Circle.exp.continuous
      exact continuousAt_id.mul (ContinuousAt.comp (f := fun w : ℂ => χ ‖w‖ * D (w.arg : Real.Angle))
        h3.continuousAt h2)
  · intro z w h
    have h1 : ‖z‖ = ‖w‖ := by rw [← hn z, h, hn]
    by_cases hz : z = 0
    · rw [hz, norm_zero] at h1; rw [hz, norm_eq_zero.1 h1.symm]
    have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h2 := hR ‖z‖ hr z.arg
    have h3 := hR ‖w‖ (h1 ▸ hr) w.arg
    rw [← polar] at h2 h3
    rw [h2, h3, ← h1] at h
    have h4 := exp_eq_iff.1 (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h))
    obtain ⟨m, hm⟩ := h4
    rw [← hτp] at hm
    have h5 := (hτm _ (hχ0 _) (hχ1 _)).injective hm
    rw [polar z, polar w, ← h1, exp_eq_iff.2 ⟨m, h5⟩]
  · intro w
    by_cases hw : w = 0
    · exact ⟨0, by rw [hw, hsmall 0 (by norm_num)]⟩
    obtain ⟨x, hx⟩ := hτs (χ ‖w‖) w.arg
    exact ⟨‖w‖ * (Circle.exp x : ℂ), by rw [hR _ (norm_pos_iff.2 hw), hx, ← polar]⟩
  · have := hR 1 one_pos x
    have h1 : χ 1 = 1 := by simp only [χ]; norm_num
    rw [h1] at this
    simpa [τ] using this

end CriticalFK.P1387
