import CriticalFK.P2223Show
import CriticalFK.P2223Count

/-! P2223, part 3: from the counts at one size to `Seated`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2223
open I01
open P1867 (RingRun)

theorem Row.mono {x : PalmSample} {r d lo hi} {E E' : ℝ} {F : List (ℕ × ℕ)} (h : Row x r d lo hi E F) (hE : E ≤ E') : Row x r d lo hi E' F :=
  ⟨fun a ha => let ⟨o, h1, h2⟩ := h.sits a ha; ⟨o, h1.trans hE, h2⟩, fun n hn => let ⟨a, h1, h2⟩ := h.full n hn; ⟨a, h1, h2.trans hE⟩, h.size.trans hE⟩

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {R : ∀ j, RingPanel (ST1.representative (y.primary.finite j ω).2.1.1.1)} {F : ℕ → List (ℕ × ℕ)} {lo hi : ℕ → ℕ} {d : Bool}
  {b : S12.Address} {left : Bool} {ρ c c' : ℝ}

theorem seated_of (H : RingRun y.primary ω b left ρ R) (h1 : Tendsto (fun j => (lo j : ℝ) / (R j).outer) atTop (𝓝 c)) (h2 : Tendsto (fun j => (hi j : ℝ) / (R j).outer) atTop (𝓝 c')) (h : c < c')
    (rows : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, 4 ≤ ε * y.primary.scale j → lo j + 2 ≤ hi j → 2 * (ε / 4 * y.primary.scale j) < (hi j : ℝ) - lo j → Row (y.primary.finite j ω) (R j) d (lo j) (hi j) (ε * y.primary.scale j) (F j))
    (bases : ∀ᶠ j in atTop, ∀ o < (R j).outer, ((R j).slice o (o + 1)).Nonempty) : Seated y ω R F lo hi d := by
  have hP := H.scale
  have hpos : 0 < ρ * (c' - c) := mul_pos H.pos (sub_pos.2 h)
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, Row (y.primary.finite j ω) (R j) d (lo j) (hi j) (ε * y.primary.scale j) (F j) := by
    intro ε hε
    set η := min ε (ρ * (c' - c) / 2) with hη
    have η0 : 0 < η := lt_min hε (by positivity)
    have η1 : η ≤ ρ * (c' - c) / 2 := min_le_right _ _
    have δ0 : 0 < ρ * (c' - c) / 8 := by positivity
    filter_upwards [rows η η0, near_of hP (over_scale H h1) δ0, near_of hP (over_scale H h2) δ0, hP.eventually_ge_atTop (4 / η), hP.eventually_gt_atTop 0] with j k0 k1 k2 k3 k4
    rw [div_le_iff₀ η0] at k3
    have k5 : η * y.primary.scale j ≤ ρ * (c' - c) / 2 * y.primary.scale j := mul_le_mul_of_nonneg_right η1 k4.le
    rw [abs_le] at k1 k2
    have k6 : 3 / 2 * (η * y.primary.scale j) ≤ (hi j : ℝ) - lo j := by nlinarith [k1.2, k2.1]
    refine (k0 (by linarith) ?_ (by linarith)).mono (mul_le_mul_of_nonneg_right (min_le_left _ _) k4.le)
    have : (lo j : ℝ) + 2 ≤ hi j := by linarith
    exact_mod_cast this
  exact ⟨fun ε hε => (key ε hε).mono fun j h => h.sits, fun ε hε => (key ε hε).mono fun j h => h.full, fun ε hε => (key ε hε).mono fun j h => h.size, bases⟩

end CriticalFK.P2223
