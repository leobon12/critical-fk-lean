import CriticalFK.P1209Data

/-! P1209: plan for `P1065.Gap5`. Clause (2), the laws, the charts, the Gaussian input
and the averaged errors are proved; four independent pieces are left. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open IGBlueprint hiding H
open scoped Classical ENNReal
open QuantumZipper (H)
namespace CriticalFK.P1209
open S10 P801 P1018 P1065 P1074 P1183

/-- One sample point: two sides of valid walls, each bounded in its chart, a harmonic function
`v` on the plane part of the intersection which is bounded near the pole if both sides
contain it, and averaged errors against the heights `c` and `e` which are small together
for small `t` along a sequence of radii tending to one. -/
structure Meet (W W₂ : S10.Wall) (s s₂ : Side) (k n k' n' : ℕ) (c e : ℝ) (v : ℂ → ℝ)
    (z : ℂ) : Prop where
  valid : W.Valid
  valid₂ : W₂.Valid
  chart : sid (rationalPoint k) W s ≤ dsk n
  chart₂ : sid (rationalPoint k') W₂ s₂ ≤ dsk n'
  mem : z ∈ points (sideWindow W s ⊓ sideWindow W₂ s₂)
  harm : Harmonic (points (sideWindow W s ⊓ sideWindow W₂ s₂)) v
  bdd : pole ∈ W.side s → pole ∈ W₂.side s₂ → ∃ R B : ℝ, ∀ y : ℂ, R < ‖y‖ → |v y| ≤ B
  small : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧ ∃ᶠ j in atTop,
    Err k n W W₂ s s₂ c v z t (P25.rn j) + Err k' n' W₂ W s₂ s e v z t (P25.rn j) ≤
      ENNReal.ofReal ε * P25.Disc.mass (ball 0 (P25.rn j))

/-- The joint mean is bounded near the pole when both sides contain it. By `exists_index` and
`data_U`, `nested` work in one chart `(k, n)` of the base side; `b = lft n` is the pole. Near
`b` the loss `P25.rd` of the punctured intersection against the side is bounded, so
`P1187.side_one` with `q = 1`, `T = 1` and natural numbers `η` gives, after Fubini and Fatou
(`P25.fub`), that the average of `|v - c|` over the annulus `2⁻ⁱ⁻¹ < |y - b| < 2⁻ⁱ` has
bounded liminf almost surely on each event `loss ≤ η²` near `b`. The sub-mean value property
on balls bounds `v` on circles of a sequence of radii; the maximum principle on the annuli
between them (`IGBlueprint.Lib.N79_2.harmonic_nonpos`) bounds it near `b`. Measurability of
the event in `r₀` is not needed if the indicator of `P1187.errF` is kept. -/
def Gap1 : Prop := ∀ (d : Overlap) (P : Measure d.Ω) (ℛ : MeasurableSpace d.Ω)
  (g : d.Ω → PlaneField) (v : d.Ω → ℂ → ℝ), IsOverlap d P → IsMeeting d P ℛ g v →
  ∀ᵐ ω ∂P, ω ∈ d.G → pole ∈ (d.wall ω).side d.side → pole ∈ (d.other ω).side d.oside →
    ∃ R B : ℝ, ∀ y : ℂ, R < ‖y‖ → |v ω y| ≤ B

/-- Deterministic bound if a point `p` lies in neither side. In a chart with pole `p` both sides
and the component of the intersection at `z` are simply connected (`P1132.disky_inter`) and
not the whole plane; `v` extends over the image of the pole by `bdd` and
`IGBlueprint.Lib.HarmRemovable.exists_tendsto_of_bounded`. Apply `P25.two_sides` there with
Riemann maps from `P25.exists_cell`; its distance hypothesis is proved as `P25.cov_dist`.
`P25.dens`, `P25.cr` ratios and `P25.part` are invariant under the change of chart
(`Cell.lintegral_dens`), so its right side is at most the sum of the two `Err`: argue as in
`P1187.part_le`, `P25.W_eq`; the missing origin in the smaller set changes no variance
(`green_punct`). Then let `ε → 0` in `small` as in `P1187.mean_le`. -/
def Gap2 : Prop := ∀ (W W₂ : S10.Wall) (s s₂ : Side) (k n k' n' : ℕ) (c e : ℝ) (v : ℂ → ℝ)
  (z : ℂ), Meet W W₂ s s₂ k n k' n' c e v z → (∃ p, p ∉ W.side s ∧ p ∉ W₂.side s₂) →
    v z ≤ max c e

/-- Deterministic bound if the two sides cover the sphere; the intersection is then an
annulus. Each complement is compact inside the other side. In the Riemann map `f` of `W.side s`
at `z` the ball of a fixed small radius `r₀` which touches the unit circle from inside at `x/|x|`
lies in the intersection; comparison of variances (`Lib.N30_5FinMkCov.green_mono`,
`P25.rcov_cell`, `P25.greenDiff_diag`) shows that the loss tends to 0 as `|x| → 1`. So for
fixed `t` all points near the circle are counted in `Err`, the mass of a fixed smaller disc is
negligible, and some circle `|x| = r` has a small average of `|v - c|`; the same for `W₂` and
`e`. On the region between the two image curves `v - max c e` is at most the sum of the two
Poisson integrals of `|v - c|`, `|v - e|` (`P25.Disc.pois`, `P25.Disc.pois_harmonic`, maximum
principle `Lib.N79_2.harmonic_nonpos` in a chart; the pole by `bdd` as in `Gap2`), and at `z`
these are the circle averages. -/
def Gap3 : Prop := ∀ (W W₂ : S10.Wall) (s s₂ : Side) (k n k' n' : ℕ) (c e : ℝ) (v : ℂ → ℝ)
  (z : ℂ), Meet W W₂ s s₂ k n k' n' c e v z → (∀ p, p ∈ W.side s ∨ p ∈ W₂.side s₂) →
    v z ≤ max c e

/-- The boundary values on the arcs inside the base side, given the bounds. Follow
`P1188.Gap3` file by file. (a) Given the other wall alone (`law_V`, record `recV`) the lift
`K'` is Gaussian in the other side with constant mean, hence has its height as sleeve trace:
`P206.gaussian_transported_trace`, also if the side contains the pole; disintegrate over the
wall as in `P1188.ae_noise_reads`. (b) Given the joint record the residual `K - g` is Gaussian
with the variance of the intersection, at most that of the other side
(`Lib.N30_5FinMkCov.green_mono`), so it has sleeve trace 0 along countably many tests:
`P1188.ae_residual_reads`. (c) Sleeves over an arc inside the base side lie in the intersection
(`P1152.density_test`, `P206.transported_support_collar`), where `g` is integration against
the bounded harmonic `v`; hence `v` has the boundary value `e` at each point of the arc
(`P1188.trace_of_reads`, `P1133.local_vanish`), in every chart of the other side
(`P1188.auto_extend`). Use `S10.sideChart` (`P205.sideChart_spec`) and `P205.coord` in place of the chart of a bounded
disk. `lift_test`, `gap_eq` compare the two lifts. -/
def Gap4 : Prop := ∀ (d : Overlap) (P : Measure d.Ω) (ℛ : MeasurableSpace d.Ω)
  (g : d.Ω → PlaneField) (v : d.Ω → ℂ → ℝ), IsOverlap d P → IsMeeting d P ℛ g v →
  (∀ᵐ ω ∂P, ω ∈ d.G → ∀ z ∈ points (d.U ω ⊓ d.V ω),
    min ((d.wall ω).datum d.side) ((d.wall ω).datum d.side + d.gap ω) ≤ v ω z ∧
      v ω z ≤ max ((d.wall ω).datum d.side) ((d.wall ω).datum d.side + d.gap ω)) →
  ∀ᵐ ω ∂P, ω ∈ d.G → P1081.PhysicalBoundaryTrace ⊤ (g ω) ((d.other ω).side d.oside)
    ((d.wall ω).side d.side) ((d.wall ω).datum d.side + d.gap ω)

/-- The hypotheses are symmetric under the change of sign. -/
theorem Meet.neg {W W₂ : S10.Wall} {s s₂ : Side} {k n k' n' : ℕ} {c e : ℝ} {v : ℂ → ℝ} {z : ℂ}
    (h : Meet W W₂ s s₂ k n k' n' c e v z) :
    Meet W W₂ s s₂ k n k' n' (-c) (-e) (fun y => -v y) z := by
  have key : ∀ (k n : ℕ) (W W₂ : S10.Wall) (s s₂ : Side) (c t ρ : ℝ),
      Err k n W W₂ s s₂ (-c) (fun y => -v y) z t ρ = Err k n W W₂ s s₂ c v z t ρ := by
    intro k n W W₂ s s₂ c t ρ
    exact J_congr fun y _ => by rw [← abs_neg]; congr 1; ring
  refine ⟨h.valid, h.valid₂, h.chart, h.chart₂, h.mem, fun y hy => (h.harm y hy).neg, ?_, ?_⟩
  · intro h1 h2
    obtain ⟨R, B, hB⟩ := h.bdd h1 h2
    exact ⟨R, B, fun y hy => by rw [abs_neg]; exact hB y hy⟩
  · simp only [key]; exact h.small

variable {d : Overlap} {P : Measure d.Ω} {ℛ : MeasurableSpace d.Ω} {g : d.Ω → PlaneField}
  {v : d.Ω → ℂ → ℝ}

/-- At one sample the averaged error of the record is the one of the harmonic mean. -/
theorem JS_eq {Ω : Type} {k n : ℕ} {A₀ G : Set Ω} {W W₂ : Ω → S10.Wall} {s s₂ : Side}
    {c : Ω → ℝ} {r : Ω × ℂ → ℝ} {ω : Ω} {u : ℂ → ℝ} {e z t ρ : _} (hA : ω ∈ A₀) (hG : ω ∈ G)
    (hW : (W ω).Valid) (hW₂ : (W₂ ω).Valid) (hk : sid (rationalPoint k) (W ω) s ≤ dsk n)
    (hr : ∀ y ∈ points (sideWindow (W ω) s ⊓ sideWindow (W₂ ω) s₂), r (ω, y) - c ω = u y - e) :
    JS k n A₀ G W W₂ s s₂ c r ((z - rationalPoint k)⁻¹ + lft n) t t⁻¹ ρ ω =
      Err k n (W ω) (W₂ ω) s s₂ e u z t ρ := by
  have eA : WA k n A₀ W s ω = sid (rationalPoint k) (W ω) s := ite_eq_left ⟨hA, hk⟩
  have eC : WC k n A₀ G W W₂ s s₂ ω =
      punct (sid (rationalPoint k) (W ω) s ⊓ sid (rationalPoint k) (W₂ ω) s₂) := by
    rw [WC, ite_eq_left hG, eA]
  rw [JS, Err, eA, eC]
  refine J_congr fun y hy => ?_
  rw [P1187.compl_up] at hy
  have h1 := (((match_sid (rationalPoint k) hW s).inf
    (match_sid (rationalPoint k) hW₂ s₂)).punct _ hy.2.2).1 hy.2
  rw [dif, hr _ h1]

/-- Almost every sample satisfies the hypotheses of the deterministic bounds. -/
theorem ae_meet (h1 : Gap1) (hd : IsOverlap d P) (hm : IsMeeting d P ℛ g v) :
    ∀ᵐ ω ∂P, ω ∈ d.G → ∀ i, rationalPoint i ∈ points (d.U ω ⊓ d.V ω) → ∃ k n k' n',
      Meet (d.wall ω) (d.other ω) d.side d.oside k n k' n' ((d.wall ω).datum d.side)
        ((d.wall ω).datum d.side + d.gap ω) (v ω) (rationalPoint i) := by
  obtain ⟨P₀, B, b⟩ := exists_before hd
  have hP₀ := b.prob
  have hs := ae_all_iff.2 fun i => ae_all_iff.2 fun k => ae_all_iff.2 fun n =>
    ae_all_iff.2 fun k' => ae_all_iff.2 fun n' =>
      @small d.Ω _ _ _ d.mΩ P₀ hP₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (data_U₀ b hm) (data_V b hm) k n k' n' ((rationalPoint i - rationalPoint k)⁻¹ + lft n)
        ((rationalPoint i - rationalPoint k')⁻¹ + lft n')
  filter_upwards [ae_wall_valid hm.isBase, hm.valid, hm.mean, value_mean hm,
    h1 d P ℛ g v hd hm, b.ae hs, b.ae_mem] with ω hW hV hv hr hp hs hB hG i hi
  obtain ⟨k, n, hk⟩ := exists_index hW d.side
  obtain ⟨k', n', hk'⟩ := exists_index (hV hG) d.oside
  have hGB : ω ∈ d.G ∩ B := ⟨hG, hB⟩
  refine ⟨k, n, k', n', hW, hV hG, hk, hk', hi, (hv hG).1, hp hG, fun ε hε => ?_⟩
  obtain ⟨t, h0, h2, h3⟩ := hs i k n k' n' ε hε
  refine ⟨t, h0, h2, h3.mono fun j hj => ?_⟩
  rwa [JS_eq hB hGB hW (hV hG) hk (u := v ω) (e := (d.wall ω).datum d.side)
      fun y hy => by simp only; rw [hr hG y hy],
    JS_eq hG hGB (hV hG) hW hk' (u := v ω) (e := (d.wall ω).datum d.side + d.gap ω)
      fun y hy => by
        simp only
        rw [hr hG y ⟨hy.2, hy.1⟩, gap_eq]; ring] at hj

/-- **Clause (1)**: the joint mean lies between the two heights. -/
theorem between (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (hd : IsOverlap d P)
    (hm : IsMeeting d P ℛ g v) :
    ∀ᵐ ω ∂P, ω ∈ d.G → ∀ z ∈ points (d.U ω ⊓ d.V ω),
      min ((d.wall ω).datum d.side) ((d.wall ω).datum d.side + d.gap ω) ≤ v ω z ∧
        v ω z ≤ max ((d.wall ω).datum d.side) ((d.wall ω).datum d.side + d.gap ω) := by
  have up : ∀ (W W₂ : S10.Wall) (s s₂ : Side) (k n k' n' : ℕ) (c e : ℝ) (v : ℂ → ℝ) (z : ℂ),
      Meet W W₂ s s₂ k n k' n' c e v z → v z ≤ max c e := by
    intro W W₂ s s₂ k n k' n' c e v z h
    by_cases hp : ∃ p, p ∉ W.side s ∧ p ∉ W₂.side s₂
    · exact h2 _ _ _ _ _ _ _ _ _ _ _ _ h hp
    · refine h3 _ _ _ _ _ _ _ _ _ _ _ _ h fun p => ?_
      by_contra hc
      exact hp ⟨p, fun k => hc (Or.inl k), fun k => hc (Or.inr k)⟩
  filter_upwards [ae_meet h1 hd hm, hm.mean] with ω h hv hG
  obtain ⟨hh, -⟩ := hv hG
  set c := (d.wall ω).datum d.side
  set e := c + d.gap ω
  have hrat : ∀ i, rationalPoint i ∈ points (d.U ω ⊓ d.V ω) →
      v ω (rationalPoint i) ∈ Icc (min c e) (max c e) := by
    intro i hi
    obtain ⟨k, n, k', n', hM⟩ := h hG i hi
    refine ⟨?_, up _ _ _ _ _ _ _ _ _ _ _ _ hM⟩
    have := up _ _ _ _ _ _ _ _ _ _ _ _ hM.neg
    rw [max_neg_neg] at this
    linarith
  intro z hz
  by_contra hne
  have hn := ((hh z hz).1.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds
    (show v ω z ∈ (Icc (min c e) (max c e))ᶜ from hne))).and
      ((d.U ω ⊓ d.V ω).isOpen.mem_nhds hz)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hn
  obtain ⟨i, hi⟩ := P202.denseRange_rationalPoint.exists_mem_open
    Metric.isOpen_ball ⟨z, Metric.mem_ball_self hr⟩
  exact (hball _ hi).1 (hrat i (hball _ hi).2)

/-- **The exact requested target** from the four pieces. -/
theorem Gap5_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) : CriticalFK.P1065.Gap5 := by
  intro _ _ d P ℛ g v hd hm
  have hb := between h1 h2 h3 hd hm
  filter_upwards [hb, contained hd hm, h4 d P ℛ g v hd hm hb] with ω a b c hG
  exact ⟨a hG, b hG, c hG⟩

#print axioms Gap5_plan

end CriticalFK.P1209
