import CriticalFK.P227Arcs
import CriticalFK.P227Joint
import CriticalFK.P227Geometric

/-! P227: the fan of one slot, seen on the sphere. `SFan` lists the data: the region R of the caller, its source, the
targets, the path to each target, the half-plane charts, the crosscuts, and the position on the rim. `SFan.Ok` lists the
facts used by the comparison of two slots. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

structure SFan where
  R : Set Sph
  x : Sph
  Y : Set Sph
  P : Sph → Curve
  chart : Sph → SphereMap
  E : Set Curve
  T : Sph → ℝ
  pos : ℝ → Sph

structure SFan.Ok (S : SFan) : Prop where
  isOpen : IsOpen S.R
  simple : ∀ y ∈ S.Y, (S.P y).Simple
  start : ∀ y ∈ S.Y, (S.P y).start = S.x
  finish : ∀ y ∈ S.Y, (S.P y).finish = y
  inside : ∀ y ∈ S.Y, ∀ z ∈ (S.P y).trace, z ∈ S.R ∨ z ∈ frontier S.R
  source : S.x ∈ frontier S.R
  target : ∀ y ∈ S.Y, y ∈ frontier S.R ∧ y ≠ S.x
  enters : ∀ y ∈ S.Y, ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∃ u ∈ Ioo s t, (S.P y).run u ∈ S.R
  meet : ∀ y ∈ S.Y, ∀ y' ∈ S.Y, Meets (S.P y) (S.P y')
  off : ∀ y ∈ S.Y, ∀ y' ∈ S.Y, y ≠ y' → y ∉ (S.P y').trace
  pre : ∀ y ∈ S.Y, ∀ y' ∈ S.Y, ∃ c : Curve, c.Nontrivial ∧ c.Prefix (S.P y) ∧ c.Prefix (S.P y')
  cross : ∀ g ∈ S.E, g.Simple ∧ g.start ∈ frontier S.R ∧ g.finish ∈ frontier S.R ∧ g.openTrace ⊆ S.R
  onE : ∀ y ∈ S.Y, ∀ u ∈ (S.P y).trace, u ∈ S.R → ∃ g ∈ S.E, u ∈ g.openTrace
  runs : ∀ y ∈ S.Y, ∀ g ∈ S.E, ((S.P y).trace ∩ g.openTrace).Nonempty → ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ (S.P y).part s t = g
  offE : ∀ y ∈ S.Y, ∀ g ∈ S.E, y ∉ g.trace
  conn : ∀ T : Set Sph, IsPreconnected T → (∀ z ∈ T, ∃ g ∈ S.E, z ∈ g.openTrace) → ∀ g ∈ S.E, (T ∩ g.openTrace).Nonempty → T ⊆ g.openTrace
  acc : ∀ y ∈ S.Y, ∀ ε > 0, ∃ t ∈ Ioo (0 : ℝ) ε, t < 1 ∧ (S.P y).run t ∈ frontier S.R
  sign : ∀ y ∈ S.Y, ∀ w ∈ frontier S.R, w ≠ y → (0 < (value (InverseOn (S.chart y) (closure half) w)).re ↔ 0 < S.T w ∧ S.T w < S.T y)
  zero : S.T S.x = 0
  turn : ∀ w ∈ frontier S.R, S.T w ∈ Ico (0 : ℝ) 1 ∧ S.pos (S.T w) = w
  place : ∀ t ∈ Ico (0 : ℝ) 1, S.pos t ∈ frontier S.R ∧ S.T (S.pos t) = t
  arcs : ∀ l r : ℝ, 0 ≤ l → l < r → r < 1 → RimArc (frontier S.R) {z | z ∈ frontier S.R ∧ l < S.T z ∧ S.T z < r} (S.pos l) (S.pos r)
  charted : Charted (frontier S.R)
  gap : ∀ y ∈ S.Y, ∀ τ ∈ unitInterval, (S.P y).run τ ∈ S.R → ∃ l r : ℝ, 0 ≤ l ∧ l < r ∧ r < 1 ∧
    (∀ y' ∈ S.Y, (S.P y).run τ ∈ (S.P y').trace ↔ l < S.T y' ∧ S.T y' < r) ∧
    (∀ ρ ∈ Icc 0 τ, (S.P y).run ρ ∈ frontier S.R → ¬ (l < S.T ((S.P y).run ρ) ∧ S.T ((S.P y).run ρ) < r)) ∧
    (∃ ρ ∈ Icc 0 τ, (S.P y).run ρ = S.pos l) ∧ (∃ ρ ∈ Icc 0 τ, (S.P y).run ρ = S.pos r) ∧
    ∃ ρ ∈ Ico 0 τ, ((S.P y).run ρ = S.pos l ∨ (S.P y).run ρ = S.pos r) ∧ ∀ ρ' ∈ Ioc ρ τ, (S.P y).run ρ' ∈ S.R

/-! ### The sign of a contact -/

theorem chordCoord_turn {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hxy : x ≠ y) (hzy : z ≠ y) :
    0 < (chordCoord x y z).re ↔ 0 < S04.turn x z ∧ S04.turn x z < S04.turn x y := by
  have hβ := P91.turn_mem x y
  have hθ := P91.turn_mem x z
  have hβ0 : 0 < S04.turn x y := turn_ne_zero hx hy hxy
  set β := S04.turn x y
  set θ := S04.turn x z
  have e1 : y = S04.circleFrom x β := (P91.circleFrom_turn hx hy).symm
  have e2 : z = S04.circleFrom x θ := (P91.circleFrom_turn hx hz).symm
  have hne : θ ≠ β := fun h => hzy (by rw [e1, e2, h])
  have hxx : x * (starRingEnd ℂ) x = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]; norm_num
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  set b := Real.pi * β
  set t := Real.pi * θ
  have hs : ∀ u : ℝ, 0 < u → u < 1 → 0 < Real.sin (Real.pi * u) := fun u h0 h1 =>
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have sbt : Real.sin (b - t) ≠ 0 := by
    have : b - t = Real.pi * (β - θ) := by ring
    rw [this]
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hs _ (by linarith) (by linarith [hθ.1, hβ.2])).ne'
    · have := hs (θ - β) (by linarith) (by linarith [hβ.1, hθ.2])
      rw [show Real.pi * (β - θ) = -(Real.pi * (θ - β)) by ring, Real.sin_neg]
      exact neg_ne_zero.2 this.ne'
  have ex : ∀ u : ℝ, Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I) = (Complex.cos (Real.pi * u : ℝ) + Complex.sin (Real.pi * u : ℝ) * Complex.I) ^ 2 := fun u => by
    rw [← Complex.exp_mul_I, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have key : chordCoord x y z = ((2 * Real.sin b * Real.sin t / Real.sin (b - t) : ℝ) : ℂ) := by
    unfold chordCoord
    rw [div_eq_iff (sub_ne_zero.2 hzy)]
    have hsc : (Real.sin (b - t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 sbt
    rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hsc]
    unfold chordShift
    rw [e1, e2]
    unfold S04.circleFrom
    have eb : Complex.exp ((2 * Real.pi * β : ℝ) * Complex.I) = ((Real.cos b : ℝ) + (Real.sin b : ℝ) * Complex.I : ℂ) ^ 2 := by
      rw [ex, Complex.ofReal_cos, Complex.ofReal_sin]
    have et : Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) = ((Real.cos t : ℝ) + (Real.sin t : ℝ) * Complex.I : ℂ) ^ 2 := by
      rw [ex, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [eb, et, Real.sin_sub]
    push_cast
    have c1 : Complex.cos b ^ 2 = 1 - Complex.sin b ^ 2 := by linear_combination Complex.sin_sq_add_cos_sq (b : ℂ)
    have c2 : Complex.cos t ^ 2 = 1 - Complex.sin t ^ 2 := by linear_combination Complex.sin_sq_add_cos_sq (t : ℂ)
    have c3 : Complex.I ^ 2 = -1 := Complex.I_sq
    generalize Complex.cos (b : ℂ) = cb at *
    generalize Complex.sin (b : ℂ) = sb at *
    generalize Complex.cos (t : ℂ) = ct at *
    generalize Complex.sin (t : ℂ) = st at *
    have f1 : 1 - x * (cb + sb * Complex.I) ^ 2 * (starRingEnd ℂ) x = -2 * Complex.I * sb * (cb + sb * Complex.I) := by
      linear_combination (-(cb + sb * Complex.I) ^ 2) * hxx - c1 + sb ^ 2 * c3
    have f2 : x - x * (ct + st * Complex.I) ^ 2 = x * (-2 * Complex.I * st * (ct + st * Complex.I)) := by
      linear_combination (-x) * c2 + x * st ^ 2 * c3
    have f3 : (ct + st * Complex.I) ^ 2 - (cb + sb * Complex.I) ^ 2 =
        -2 * Complex.I * (sb * ct - cb * st) * (cb + sb * Complex.I) * (ct + st * Complex.I) := by
      linear_combination (1 - 2 * sb ^ 2 + 2 * Complex.I * sb * cb) * c2 + (-1 + 2 * st ^ 2 - 2 * Complex.I * ct * st) * c1 +
        (st ^ 2 - sb ^ 2 + 2 * (sb * ct - cb * st) * (sb * ct + cb * st) + 2 * Complex.I * (sb * ct - cb * st) * sb * st) * c3
    rw [f1, f2]
    linear_combination (2 * sb * st * x) * (-f3) + (4 * sb * st * x * (cb + sb * Complex.I) * (ct + st * Complex.I) * (sb * ct - cb * st) * Complex.I) * c3
  rw [key, Complex.ofReal_re]
  have sb := hs β hβ0 hβ.2
  constructor
  · intro h
    have ht0 : 0 < θ := lt_of_le_of_ne hθ.1 fun e => by
      rw [show t = 0 by simp only [t, ← e, mul_zero]] at h; simp at h
    refine ⟨ht0, not_le.1 fun hh => ?_⟩
    have h1 := hs θ ht0 hθ.2
    have h2 := hs (θ - β) (sub_pos.2 (lt_of_le_of_ne hh hne.symm)) (by linarith [hβ.1, hθ.2])
    have h3 : Real.sin (b - t) < 0 := by
      rw [show b - t = -(Real.pi * (θ - β)) by ring, Real.sin_neg]; linarith
    exact absurd h (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (by positivity) h3.le))
  · rintro ⟨h0, h1⟩
    have h2 := hs θ h0 hθ.2
    have h3 : 0 < Real.sin (b - t) := by
      rw [show b - t = Real.pi * (β - θ) by ring]; exact hs _ (by linarith) (by linarith [hβ.2])
    exact div_pos (by positivity) h3

end CriticalFK.P227
#print axioms CriticalFK.P227.chordCoord_turn
