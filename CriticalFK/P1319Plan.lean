import CriticalFK.P1319Estimates

/-! P1319: independent analytic pieces for `P1246.Gap4`. The assembly,
harmonic cancellation, height squeeze, and Green monotonicity are proved. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1319
open S10 P801 P1180 P1246

/-- TRACE RATE. Pull the bounded harmonic difference back by `P205.sideChart`.
`P205.inner_collar` puts a full outer collar in the annulus and avoids the
coordinate pole. Convert `PhysicalBoundaryTrace` using `P205.transported`
and `P206.transported_support_collar` (P206SleeveLocal.lean).
`P205.vanish_at` (P205Vanish.lean) directly bounds the pullback by
`2 * |B| * log |w| / log r` on a smaller collar. Set `d = -log r`.
The centre is excluded by positive depth. -/
def Gap1 : Prop := ∀ (W W₂ : S10.Wall) (s s₂ : Side) (g : PlaneField)
    (v : ℂ → ℝ) (e B σ : ℝ),
  W.Valid → W₂.Valid → closure (W₂.side s₂.opp) ⊆ W.side s →
  (σ = 1 ∨ σ = -1) →
  Harmonic (points (sideWindow W s ⊓ sideWindow W₂ s₂)) v →
  (∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow W s ⊓ sideWindow W₂ s₂) →
    g φ = ∫ z, v z * φ z) →
  (∀ z ∈ points (sideWindow W s ⊓ sideWindow W₂ s₂),
    0 ≤ σ * (e - v z) ∧ σ * (e - v z) ≤ B) →
  P1081.PhysicalBoundaryTrace ⊤ g (W₂.side s₂) (W.side s) e →
  ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧
    ∀ z ∈ points (sideWindow W s ⊓ sideWindow W₂ s₂),
      0 < depth W₂ s₂ z → depth W₂ s₂ z < d → σ * (e - v z) ≤ C * depth W₂ s₂ z

/-- ONE-DIMENSIONAL RAMPS. Normalize a nonnegative smooth bump on `(1,2)`.
Put two copies at scales `a` and `t`, with equal mass and first-moment
difference one, and integrate their difference twice. For example take
`t = min d 1 / (8(n+1))`, `a = t / (16(n+1)^2)`. The common mass is at
most `2/t`; `G` is zero before `a` and one after `2t`. Use smooth bump
and integral calculus in Mathlib. -/
def Gap2 : Prop := ∀ d : ℝ, 0 < d → Nonempty (Profiles d)

/-- GEOMETRIC COMPOSITION. Use `P205.inner_collar` and `P205.exists_collar`
to choose a positive log-depth `d`. A spherical cutoff is one near the
closed complement of the other side and zero at depths at least `d`.
Compose the ramps with log-depth and multiply by this cutoff. Its fixed
normalized negative Laplacian is `ρ`; the two second-derivative terms
are the sources `b₂` and `b₁`. Compact bands avoid the pole, including
when the pole is on the wall. `Reaches` follows by compactness. -/
def Gap3 : Prop := ∀ (W W₂ : S10.Wall) (s s₂ : Side), W.Valid → W₂.Valid →
  closure (W₂.side s₂.opp) ⊆ W.side s →
  ∃ d : ℝ, 0 < d ∧ ∀ P : Profiles d, ∃ θ μ ν ρ, Tests W W₂ s s₂ P θ μ ν ρ

/-- RADIAL SOURCE ENERGY. Transport a nonnegative log-radial density to the
disk (`P1209.green_pull`, `P25.rcov_cell`, or the conformal Green transport
lemma used there). Its mass is `∫ b`; the angular average of the disk
Green function at log-depths `x,y` is `min x y`. Hence the energy is
at most `u (∫ b)^2` for a density supported in `[a,u]`, `a>0`.
Remove the coordinate pole using `Lib.N21_2.greenCov_remove_point`. -/
def Gap4 : Prop := ∀ (W : S10.Wall) (s : Side), W.Valid →
  ∀ (a u : ℝ) (b : ℝ → ℝ), 0 < a → a ≤ u →
    ContDiff ℝ (⊤ : ℕ∞) b → (∀ x, 0 ≤ b x) → tsupport b ⊆ Icc a u →
    ∀ ν : PlaneTest, (∀ z, ν z = source W s b z) →
      mass ν = (∫ x, b x) ∧ greenCov (points (sideWindow W s)) ν ν ≤ u * mass ν ^ 2

/-- All analytic inputs are independent; the height and energy limits follow
from their explicit bounds. -/
theorem Gap4_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) :
    CriticalFK.P1246.Gap4 := by
  intro W W₂ s s₂ g v e B σ hW hW₂ hK hσ hv hg hb htrace
  obtain ⟨C, d₁, hC, hd₁, hrate⟩ := h1 W W₂ s s₂ g v e B σ hW hW₂ hK hσ hv hg hb htrace
  obtain ⟨d₂, hd₂, hgeom⟩ := h3 W W₂ s s₂ hW hW₂ hK
  obtain ⟨P⟩ := h2 (min d₁ d₂) (lt_min hd₁ hd₂)
  let Q := P.mono (min_le_right d₁ d₂)
  obtain ⟨θ, μ, ν, ρ, T⟩ := hgeom Q
  have hnu : ∀ n z, 0 ≤ ν n z := fun n z => by
    rw [T.nu_eq]
    exact source_nonneg W₂ s₂ (Q.nonneg_b₁ n) z
  have hm : ∀ n, mass (ν n) ≤ 2 / Q.t n := by
    intro n
    have ha := Q.a_pos n
    obtain ⟨heq, -⟩ := h4 W₂ s₂ hW₂ (Q.a n) (2 * Q.a n) (Q.b₁ n)
      ha (by linarith) (Q.smooth_b₁ n) (Q.nonneg_b₁ n) (Q.supp_b₁ n) (ν n) (T.nu_eq n)
    rw [heq]
    exact Q.mass_bound n
  have henergy : ∀ n,
      0 ≤ greenCov (points (sideWindow W s ⊓ sideWindow W₂ s₂)) (ν n) (ν n) ∧
      greenCov (points (sideWindow W s ⊓ sideWindow W₂ s₂)) (ν n) (ν n) ≤
        8 * (Q.a n / Q.t n ^ 2) := by
    intro n
    have ha := Q.a_pos n
    obtain ⟨-, he⟩ := h4 W₂ s₂ hW₂ (Q.a n) (2 * Q.a n) (Q.b₁ n)
      ha (by linarith) (Q.smooth_b₁ n) (Q.nonneg_b₁ n) (Q.supp_b₁ n) (ν n) (T.nu_eq n)
    exact annulus_energy_bound hW₂ ha.le (Q.t_pos n) (hnu n) (hm n) he
  have hheight : ∀ n, 0 ≤ σ * (e * mass (ν n) - g (ν n)) ∧
      σ * (e * mass (ν n) - g (ν n)) ≤ 4 * C * (Q.a n / Q.t n) := by
    intro n
    have hn := height_bound hv hg (ν n) (T.supp_nu n) (hnu n) (M := C * (2 * Q.a n)) (by
      intro z hz
      have hzA : z ∈ points (sideWindow W s ⊓ sideWindow W₂ s₂) :=
        T.supp_nu n (subset_tsupport _ hz)
      have hdepth : depth W₂ s₂ z ∈ Icc (Q.a n) (2 * Q.a n) := by
        by_contra h
        exact hz ((T.nu_eq n z).trans (source_eq_zero W₂ s₂ (Q.supp_b₁ n) h))
      refine ⟨(hb z hzA).1, (hrate z hzA ((Q.a_pos n).trans_le hdepth.1) ?_).trans ?_⟩
      · have ht := P.small n
        have hsep := Q.separated n
        have hpos := Q.t_pos n
        have hmin := min_le_left d₁ d₂
        change 2 * Q.t n < min d₁ d₂ at ht
        linarith [hdepth.2]
      · exact mul_le_mul_of_nonneg_left hdepth.2 hC)
    refine ⟨hn.1, hn.2.trans ?_⟩
    calc
      C * (2 * Q.a n) * mass (ν n) ≤ C * (2 * Q.a n) * (2 / Q.t n) :=
        mul_le_mul_of_nonneg_left (hm n)
          (mul_nonneg hC (mul_nonneg (by norm_num) (Q.a_pos n).le))
      _ = 4 * C * (Q.a n / Q.t n) := by ring
  refine ⟨θ, μ, ν, ρ, ⟨T.supp_mu, T.supp_nu, T.supp_rho, T.mu_nonneg, T.split,
    fun n => harmonic_lap_zero hv hg (θ n), ?_, ?_, T.reaches⟩⟩
  · exact squeeze_zero (fun n => (henergy n).1) (fun n => (henergy n).2)
      (by simpa using Q.ratio_zero.const_mul 8)
  · exact squeeze_zero (fun n => (hheight n).1) (fun n => (hheight n).2)
      (Q.height_scale_zero C)

#print axioms Gap4_plan
end CriticalFK.P1319
