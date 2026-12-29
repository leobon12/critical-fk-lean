import CriticalFK.P1246End
import CriticalFK.P1246Geo
import CriticalFK.P1210

/-! P1246: plan for `P1225.Gap2`. The probabilistic end, the freezing over the joint record and the
assembly are proved here; seven independent pieces are left. Notation: `U` the base side, `V` the
other side, `K = Vᶜ` (closed, in the sphere), `K ⊆ U`, `A = U ⊓ V` the annulus, `c` and `e` the heights,
`O = childOpen ⊓ V`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1246
open S10 P801 P1018 P1065 P1180

/-- UNION RECORD. Take `𝒥 = child ⊔ ℛ` and the window `childOpen ⊓ V`. A child event inside
`{supp θ ⊆ childOpen}` and an event of `ℛ` inside `G ∩ {supp θ ⊆ U ⊓ V}` are fresh in the direction `θ`
(`P1208.fresh_of_record`). Given `comap K ⊔ base` they are independent (`IsMeeting.independent`), and their
conditional probabilities given it are invariant under shifts by `θ`, since `K` given `base` is Gaussian
with window `U ⊇ supp θ` (`full_base`). So the products are fresh: follow `P1208Joint`, `P1208Mul`,
`P1208Both`, with `comap K ⊔ base` in place of the field modulo the period. Then `P1208.FreshOn` on the
random window: `FreshOn.exists_mean` (P1208Rec) and `FreshOn.harmonic` (P1208Harm) give record and mean.
`𝒰` may be larger than `𝒥` (`P1208.recd`). -/
def Gap1 : Prop := ∀ (d : Overlap) (P : Measure d.Ω) (ℛ : MeasurableSpace d.Ω)
  (g : d.Ω → PlaneField) (v : d.Ω → ℂ → ℝ), IsMeeting d P ℛ g v →
    ∃ (𝒰 : MeasurableSpace d.Ω) (g' : d.Ω → PlaneField) (v' : d.Ω → ℂ → ℝ), IsUnion d P ℛ 𝒰 g' v'

/-- AVERAGED ERRORS of the union mean `v'` in a child cell `X.side u` against its height, and in `V`
against `e`, small together (`P1209.Meet`). As `P1209.ae_meet`, with these changes. (a) Side `X`: the walls
of the children are not `child`-measurable, their cells are: use the component of `childOpen` at a
rational point as window, with mean `childMean`; own record `child`, finer record `𝒰`; `P1187.Nested`,
`P1209.bound_JS`. (b) Side `V`: compare `𝒰` with `ℛ`, not with a record of `V` (`Meet` counts the points
where the loss of `X.side u ⊓ V` against `V` is small, and there the loss against `U ⊓ V` is smaller:
`Lib.N30_5FinMkCov.green_mono`): `P1187.side_one` with `A = U ⊓ V`, record `ℛ` and as `q` the weight `P25.W` of
`V`, which is `ℛ`-measurable, then `P25.fub`; then `|v' - e| ≤ |v' - v| + |v - e|`, and `v → e` at all of `∂V` by the
third clause of `MeetingBounds`, because `K ⊆ U`; `v` is bounded. (c) `bdd`: as `P1209.Gap1`, for the
pair `child`, `𝒰`. -/
def Gap2 : Prop := ∀ (d : Overlap) (P : Measure d.Ω) (ℛ : MeasurableSpace d.Ω)
  (g : d.Ω → PlaneField) (v : d.Ω → ℂ → ℝ) (𝒰 : MeasurableSpace d.Ω) (g' : d.Ω → PlaneField)
  (v' : d.Ω → ℂ → ℝ), IsMeeting d P ℛ g v → MeetingBounds d P g v → IsUnion d P ℛ 𝒰 g' v' →
  ∀ᵐ ω ∂P, ω ∈ d.G → closure ((d.other ω).side d.oside.opp) ⊆ (d.wall ω).side d.side →
    ∀ n X u, ChildAt (d.system ω) (d.wall ω) d.side n X u → ∀ i,
      rationalPoint i ∈ points (sideWindow X u ⊓ sideWindow (d.other ω) d.oside) →
        ∃ k m k' m', P1209.Meet X (d.other ω) u d.oside k m k' m' (d.heights ω n)
          ((d.wall ω).datum d.side + d.gap ω) (v' ω) (rationalPoint i)

/-- NO MASS OF THE MEAN ON THE GASKET. For a test `φ ≥ 0` in `U ⊓ V` choose, from a countable list and
measurably in `child`, tests `0 ≤ φ_j ≤ φ` with support in `childOpen` (hence in `O`) and `∫ (φ - φ_j) → 0`;
possible since `U \ childOpen` has area zero (`IsBase.layer`). Given `child`, `K (φ - φ_j)` is Gaussian with mean
`∫ childValue (φ - φ_j)` and variance at most the one in `U`; both tend to 0 (`P1210.green_tendsto`,
`P206.side_admissible`). `g' (φ - φ_j)` is the conditional mean of `K (φ - φ_j)` given `𝒰`, so it tends to 0 in
probability, and `g' φ_j = ∫ v' φ_j ≤ b ∫ φ_j`. First countably many `φ`, then all by continuity
(`P1210.exists_gen` with a small positive bump added). -/
def Gap3 : Prop := ∀ (d : Overlap) (P : Measure d.Ω) (ℛ : MeasurableSpace d.Ω)
  (g : d.Ω → PlaneField) (v : d.Ω → ℂ → ℝ) (𝒰 : MeasurableSpace d.Ω) (g' : d.Ω → PlaneField)
  (v' : d.Ω → ℂ → ℝ), IsMeeting d P ℛ g v → IsUnion d P ℛ 𝒰 g' v' →
  ∀ᵐ ω ∂P, ω ∈ d.G → ∀ (b : ℝ) (φ : PlaneTest), (∀ z, 0 ≤ φ z) →
    tsupport φ ⊆ points (d.U ω ⊓ d.V ω) →
      ((∀ z ∈ points (d.childOpen ω ⊓ d.V ω), v' ω z ≤ b) → g' ω φ ≤ b * mass φ) ∧
      ((∀ z ∈ points (d.childOpen ω ⊓ d.V ω), b ≤ v' ω z) → b * mass φ ≤ g' ω φ)

/-- TEST FUNCTIONS (no probability). Let `f` be the chart of `V` with `f 0` a plane point outside the
closure of `U`, and `p = -log |f⁻¹|`: positive, harmonic on `A`, zero at `∂K`. By the trace clause
`q = σ (e - v)` tends to 0 at `∂K`, so `0 ≤ q ≤ C p` near `K` (maximum principle,
`IGBlueprint.Lib.N79_2.harmonic_nonpos`). Take `θ n = χ · G_n(p)`, `χ` a cutoff which is 1 near `K` and 0
near `Uᶜ` (and near the pole, if it is not in `K`), `G_n = 0` below `a_n`, 1 above `t_n`, `a_n` much smaller than
`t_n² → 0`, `G_n'' = b₁ - b₂` with smooth `b₁, b₂ ≥ 0`. Since `p` is harmonic, `ν n = χ b₁(p) |∇p|² / 2π`, `μ n` the
same with `b₂`, `ρ = lap χ`. `ν n` has mass about `1/t_n` at depth `a_n`: its energy in `V ⊇ A` (chart
invariance, `P1209.green_pull`, `P25.rcov_cell`) is about `a_n / t_n²`, and `∫ q ν_n` about `a_n / t_n`.
`zero`: `∫ v Δθ = 0` for harmonic `v`. Trace to limit: `P1188.trace_of_reads`. -/
def Gap4 : Prop := ∀ (W W₂ : S10.Wall) (s s₂ : Side) (g : PlaneField) (v : ℂ → ℝ) (e B σ : ℝ),
  W.Valid → W₂.Valid → closure (W₂.side s₂.opp) ⊆ W.side s → (σ = 1 ∨ σ = -1) →
  Harmonic (points (sideWindow W s ⊓ sideWindow W₂ s₂)) v →
  (∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow W s ⊓ sideWindow W₂ s₂) →
    g φ = ∫ z, v z * φ z) →
  (∀ z ∈ points (sideWindow W s ⊓ sideWindow W₂ s₂), 0 ≤ σ * (e - v z) ∧ σ * (e - v z) ≤ B) →
  P1081.PhysicalBoundaryTrace ⊤ g (W₂.side s₂) (W.side s) e →
  ∃ θ μ ν ρ, Approach (sideWindow W s ⊓ sideWindow W₂ s₂) (sideWindow W₂ s₂) g e σ θ μ ν ρ

/-- CAPACITY (no probability). `K` is a continuum, in no child cell, so it meets the continuum
`Γ = ` sphere without all child cells (remove finitely many disjoint Jordan disks from the sphere, then a
decreasing intersection of continua), and `Γ ⊇ Uᶜ`. Boundary bumping: for small `ε < δ` a connected part of `Γ`
in the neighbourhood of `K` joins distance `δ` to distance `ε`. The difference of the two variances is the
infimum over `f ∈ C_c^∞(O)` of the energy of `h = θ n - f` (`P1180.green_sub_lap`, `P1180.exists_exhaust`,
`Lib.N25_1Fin.rv_lap`, `norm_gd_sq`). `h = 0` near `K`; `h = 1` on that part of `Γ` for large `n` (`Reaches`). All
circles of radius `r` between `ε` and `δ` about the nearest point of `K` meet both sets, so the energy is at least
`C log (δ/ε)` (Cauchy-Schwarz on circles). If that point is the pole or near it, use the chart `1/z`
(invariance: `P1209.green_pull`). -/
def Gap5 : Prop := ∀ (S : WallSystem) (W W₂ : S10.Wall) (s s₂ : Side), ValidSystem false S →
  Occurs S W → W₂.Valid → Outside S W s W₂ s₂ →
  ∀ θ : ℕ → LQGMetric.MarkovZB.zsSub (points (sideWindow W s ⊓ sideWindow W₂ s₂)),
    Reaches (sideWindow W s ⊓ sideWindow W₂ s₂) (sideWindow W₂ s₂) θ →
    Tendsto (fun n =>
      greenCov (points (sideWindow W s ⊓ sideWindow W₂ s₂)) (lap (θ n)) (lap (θ n)) -
      greenCov (points (childWindow S W s ⊓ sideWindow W₂ s₂)) (lap (θ n)) (lap (θ n))) atTop atTop

/-- A MEASURABLE VERSION of the claim. `K ⊆ U`, and `K` in one child cell, are countable conditions:
for some `m` every closed rational ball of the plane, of spherical diameter below `1/m`, which contains a
rational point of the open side `V.opp`, is contained in the window `U`, resp. `childOpen`
(`Lib.N46_2Fin.meas_cb`, `P206.measurable_sideWindow`, `d.childOpen` is measurable). By compactness this says
`K ⊆` the union of the open cells, first without the pole; if the pole is in `K`, a punctured neighbourhood of it
is connected and lies in the disjoint cells, hence in one cell, which then contains the pole. `K` is
connected and the cells of different direct children are disjoint (`P209Half`), so `K` lies in one cell.
`d.gap` is measurable. -/
def Gap6 : Prop := ∀ (d : Overlap) (P : Measure d.Ω), IsBase d P → Measurable d.other →
  Measurable d.shifts → (∀ᵐ ω ∂P, ω ∈ d.G → (d.other ω).Valid) →
  ∃ E : Set d.Ω, MeasurableSet E ∧ ∀ᵐ ω ∂P, ω ∈ d.G → (ω ∈ E ↔ P1225.Annulus (d.config ω))

/-- COMPARISON OF TWO SIDES. -/
def Gap7 : Prop := P1209.Gap2 ∧ P1209.Gap3

/-- **One fibre.** A meeting with a trivial JOINT record does not see the failure event `F`. -/
theorem fibre_null (h4 : Gap4) (h5 : Gap5) (hB : TwoSidesBound) {d : Overlap} {Q : Measure d.Ω}
    {ℛ 𝒰 : MeasurableSpace d.Ω} {g g' : d.Ω → PlaneField} {v v' : d.Ω → ℂ → ℝ}
    (hf : ∀ E : Set d.Ω, MeasurableSet[ℛ] E → Q E = 0 ∨ Q E = 1)
    (hQ : IsProbabilityMeasure Q)
    (hR : FullRecordOn (mΩ := d.mΩ) ℛ Q ⊤ d.G d.K g (fun ω => d.U ω ⊓ d.V ω))
    (hU : FullRecordOn (mΩ := d.mΩ) 𝒰 Q ⊤ d.G d.K g' (fun ω => d.childOpen ω ⊓ d.V ω))
    (mw : Measurable[ℛ] d.wall) (mo : Measurable[ℛ] d.other) (ms : Measurable[ℛ] d.shifts)
    (hG : ∀ᵐ ω ∂Q, ω ∈ d.G)
    (hv : ∀ᵐ ω ∂Q, ValidSystem false (d.system ω) ∧ Occurs (d.system ω) (d.wall ω))
    (hv₂ : ∀ᵐ ω ∂Q, (d.other ω).Valid)
    (hl : ∀ᵐ ω ∂Q, d.childOpen ω = childWindow (d.system ω) (d.wall ω) d.side ∧
      ∀ n X, d.system ω n = some X → DirectChild (d.system ω) (d.wall ω) d.side X →
        d.heights ω n = (d.wall ω).datum d.side + 2 * heightGap ∨
          d.heights ω n = (d.wall ω).datum d.side - 2 * heightGap)
    (hm : ∀ᵐ ω ∂Q, Harmonic (points (d.U ω ⊓ d.V ω)) (v ω) ∧
      ∀ φ : PlaneTest, tsupport φ ⊆ points (d.U ω ⊓ d.V ω) → g ω φ = ∫ z, v ω z * φ z)
    (hb : MeetingBounds d Q g v)
    (hm' : ∀ᵐ ω ∂Q, Harmonic (points (d.childOpen ω ⊓ d.V ω)) (v' ω))
    (h2 : ∀ᵐ ω ∂Q, closure ((d.other ω).side d.oside.opp) ⊆ (d.wall ω).side d.side →
      ∀ n X u, ChildAt (d.system ω) (d.wall ω) d.side n X u → ∀ i,
        rationalPoint i ∈ points (sideWindow X u ⊓ sideWindow (d.other ω) d.oside) →
          ∃ k m k' m', P1209.Meet X (d.other ω) u d.oside k m k' m' (d.heights ω n)
            ((d.wall ω).datum d.side + d.gap ω) (v' ω) (rationalPoint i))
    (h3 : ∀ᵐ ω ∂Q, ∀ (b : ℝ) (φ : PlaneTest), (∀ z, 0 ≤ φ z) →
      tsupport φ ⊆ points (d.U ω ⊓ d.V ω) →
        ((∀ z ∈ points (d.childOpen ω ⊓ d.V ω), v' ω z ≤ b) → g' ω φ ≤ b * mass φ) ∧
        ((∀ z ∈ points (d.childOpen ω ⊓ d.V ω), b ≤ v' ω z) → b * mass φ ≤ g' ω φ))
    {F : Set d.Ω} (hF : @MeasurableSet d.Ω d.mΩ F) (hFA : ∀ᵐ ω ∂Q, ω ∈ F → ¬ P1225.Annulus (d.config ω)) :
    Q F = 0 := by
  have hle : ℛ ≤ d.mΩ := FullRecordOn.le (mΩ := d.mΩ) hR
  have mU : Measurable[ℛ] d.U := (P206.measurable_sideWindow d.side).comp mw
  have mV : Measurable[ℛ] d.V := (P206.measurable_sideWindow d.oside).comp mo
  have mc : Measurable[ℛ] fun ω => (d.wall ω).datum d.side := (P202.measurable_datum d.side).comp mw
  have mg : Measurable[ℛ] d.gap :=
    (((P202.measurable_datum d.oside).comp mo).add
      ((P1209.shifts_real ms).mul_const commonPeriod)).sub mc
  obtain ⟨U₀, hU₀⟩ := const_window (mΩ := d.mΩ) hle hf mU
  obtain ⟨V₀, hV₀⟩ := const_window (mΩ := d.mΩ) hle hf mV
  obtain ⟨c₀, hc₀⟩ := const_real (mΩ := d.mΩ) hle hf mc
  obtain ⟨p₀, hp₀⟩ := const_real (mΩ := d.mΩ) hle hf mg
  obtain ⟨g₀, hg₀⟩ := const_field (mΩ := d.mΩ) hle hf (FullRecordOn.gm (mΩ := d.mΩ) hR)
  by_contra hne
  obtain ⟨ω₀, hω₀, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ :=
    ((frequently_ae_mem_iff.2 hne).and_eventually (hFA.and (hG.and (hv.and (hv₂.and (hm.and
      (hb.and (hU₀.and (hV₀.and (hc₀.and (hp₀.and hg₀))))))))))).exists
  have k1 := k1 hω₀
  obtain ⟨b1, -, b3⟩ := k6 k2
  unfold P1225.Annulus at k1
  push Not at k1
  obtain ⟨hK, hgap, -⟩ := k1
  have hK : closure ((d.other ω₀).side d.oside.opp) ⊆ (d.wall ω₀).side d.side := hK
  have hgap : 2 * heightGap ≤ |d.gap ω₀| := hgap
  have hgpos : 0 < heightGap := by unfold heightGap; positivity
  have hW := (k3.1.1 _ k3.2).1
  -- the sign
  obtain ⟨σ, hσ, hσp⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * p₀ = |p₀| := by
    rcases le_total 0 p₀ with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
  rw [k10] at hgap
  obtain ⟨θ, μ, ν, ρ, T⟩ := h4 (d.wall ω₀) (d.other ω₀) d.side d.oside (g ω₀) (v ω₀)
    ((d.wall ω₀).datum d.side + d.gap ω₀) |p₀| σ hW k4 hK hσ k5.1 k5.2 (fun z hz => by
      obtain ⟨a1, a2⟩ := b1 z hz
      rw [k9, k10] at a1 a2 ⊢
      rcases hσ with rfl | rfl
      · have : 0 ≤ p₀ := by rw [one_mul] at hσp; rw [hσp]; exact abs_nonneg _
        rw [min_eq_left (by linarith)] at a1
        rw [max_eq_right (by linarith)] at a2
        rw [← hσp]; constructor <;> linarith
      · have : p₀ ≤ 0 := by have := abs_nonneg p₀; linarith
        rw [min_eq_right (by linarith)] at a1
        rw [max_eq_left (by linarith)] at a2
        rw [← hσp]; constructor <;> linarith) b3
  have eA : sideWindow (d.wall ω₀) d.side ⊓ sideWindow (d.other ω₀) d.oside =
    d.U ω₀ ⊓ d.V ω₀ := rfl
  refine hne (fibre_end (mΩ := d.mΩ) (O := fun ω => d.U ω ⊓ d.V ω) hσ T hW
    (inf_le_left : _ ≤ sideWindow (d.wall ω₀) d.side) hR hU hG ?_ ?_ ?_ ?_ hF ?_)
  · filter_upwards [hU₀, hV₀] with ω a1 a2
    rw [a1, a2, eA, k7, k8]
  · filter_upwards [hU₀, hV₀, hl] with ω a1 a2 a3
    rw [eA, k7, k8, ← a1, ← a2, a3.1]
    exact inf_le_inf_right _ (P1210.childWindow_le _ _ _)
  · filter_upwards [hg₀] with ω a
    rw [a, k11]
  · filter_upwards [hU₀, hV₀, hc₀, hp₀, hv, hv₂, hl, hm', h2, h3]
      with ω a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 φ hφ hs
    have hside : (d.wall ω).side d.side = (d.wall ω₀).side d.side :=
      side_eq (a5.1.1 _ a5.2).1 hW (a1.trans k7.symm)
    have hside₂ : (d.other ω).side d.oside = (d.other ω₀).side d.oside :=
      side_eq a6 k4 (a2.trans k8.symm)
    have hK' : closure ((d.other ω).side d.oside.opp) ⊆ (d.wall ω).side d.side := by
      rw [closure_opp a6, hside₂, hside, ← closure_opp k4]; exact hK
    have hs' : tsupport φ ⊆ points (d.U ω ⊓ d.V ω) := by
      rw [a1, a2, ← k7, ← k8]; exact hs
    have hbd := union_bound hB (σ := σ) (e := (d.wall ω).datum d.side + d.gap ω) hσ
      (S := d.system ω) (W := d.wall ω) (s := d.side) (W₂ := d.other ω) (s₂ := d.oside)
      (κ := d.heights ω) (v := v' ω) (by
        rw [← a7.1]
        exact fun z hz => (a8 z hz).1.continuousAt.continuousWithinAt) (by
        intro n X u hX
        have h5 := a7.2 n X hX.1 hX.2.1
        rw [a4]
        rcases h5 with h5 | h5 <;> rw [h5] <;> rcases hσ with rfl | rfl <;> linarith) (a9 hK')
    rw [← a7.1] at hbd
    obtain ⟨b1, b2⟩ := a10 ((d.wall ω).datum d.side + d.gap ω) φ hφ hs'
    rw [k9, k10, ← a3, ← a4]
    rcases hσ with rfl | rfl
    · rw [one_mul, one_mul]
      exact b1 fun z hz => by have := hbd z hz; rwa [one_mul, one_mul] at this
    · have := b2 fun z hz => by have := hbd z hz; linarith
      linarith
  · filter_upwards [hU₀, hV₀, hv, hv₂, hl, hFA] with ω a1 a2 a3 a4 a5 a6 hω
    have h6 := a6 hω
    unfold P1225.Annulus at h6
    push Not at h6
    obtain ⟨c1, -, c3⟩ := h6
    have hO : Outside (d.system ω) (d.wall ω) d.side (d.other ω) d.oside :=
      ⟨c1, fun ⟨X, u, e1, e2, e3⟩ => c3 X u e1 e2 e3⟩
    have key : ∀ (A V : Window), A = d.U ω ⊓ d.V ω → V = d.V ω →
        ∀ θ : ℕ → LQGMetric.MarkovZB.zsSub (points A), Reaches A V θ →
          Tendsto (fun n => greenCov (points A) (lap (θ n)) (lap (θ n)) -
            greenCov (points (d.childOpen ω ⊓ d.V ω)) (lap (θ n)) (lap (θ n))) atTop atTop := by
      rintro _ _ rfl rfl θ hθ
      rw [a5.1]
      exact h5 _ _ _ _ _ a3.1 a3.2 a4 hO θ hθ
    exact key _ _ (eA.trans (by rw [k7, k8, a1, a2])) (k8.trans a2.symm) θ T.reaches

/-- **The target** from the seven pieces. -/
theorem Gap2_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6)
    (h7 : Gap7) : CriticalFK.P1225.Gap2 := by
  intro _ _ _ d P ℛ g v H HB
  have hB := H.isBase
  have := hB.probability
  obtain ⟨𝒰, g', v', HU⟩ := h1 d P ℛ g v H
  have hle : ℛ ≤ d.mΩ := FullRecordOn.le (mΩ := d.mΩ) H.full
  have hG : @MeasurableSet d.Ω d.mΩ d.G := hle _ (FullRecordOn.success (mΩ := d.mΩ) H.full)
  obtain ⟨E, hE, hEA⟩ := h6 d P hB (H.measurable_other.mono hle le_rfl)
    (H.measurable_shifts.mono hle le_rfl) H.valid
  have hGE : @MeasurableSet d.Ω d.mΩ (d.G ∩ Eᶜ) :=
    @MeasurableSet.inter d.Ω d.mΩ _ _ hG (@MeasurableSet.compl d.Ω _ d.mΩ hE)
  have hnull : P (d.G ∩ Eᶜ) = 0 := by
    by_contra hpos
    obtain ⟨κ, hκ⟩ := P1210.exists_fibres ℛ (mΩ := d.mΩ) P hle H.generated
    have aU : ∀ᵐ ω ∂P, LQGMetric.ZBAdmissible (d.U ω) :=
      hB.valid.mono fun ω h => P206.side_admissible (h.1.1 _ h.2).1 d.side
    have f1 := P1210.record_fibre ℛ ℛ (mΩ := d.mΩ) hκ le_rfl H.generated H.full
      (aU.mono fun _ h _ => P1210.anch_of_le h inf_le_left)
    have f2 := P1210.record_fibre ℛ 𝒰 (mΩ := d.mΩ) hκ HU.record_le HU.generated HU.full (by
      filter_upwards [aU, hB.layer] with ω h hl _
      refine P1210.anch_of_le h (inf_le_left.trans ?_)
      rw [hl.1]
      exact P1210.childWindow_le _ _ _)
    have pae := P1210.Fibres.ae (mΩ := d.mΩ) hκ
    have ppos := P1210.Fibres.positive (mΩ := d.mΩ) hκ
    have pfr := P1210.Fibres.frozen (mΩ := d.mΩ) hκ
    have pprob := P1210.Fibres.prob (mΩ := d.mΩ) hκ
    have key : ∀ᵐ x ∂P, κ x (d.G ∩ Eᶜ) = 0 := by
      filter_upwards [f1, f2, pfr, pae _ hB.valid, pae _ H.valid, pae _ hB.layer, pae _ H.mean,
        pae _ HB, pae _ HU.mean, pae _ (h2 d P ℛ g v 𝒰 g' v' H HB HU),
        pae _ (h3 d P ℛ g v 𝒰 g' v' H HU), pae _ hEA]
        with x f1 f2 fr p1 p2 p3 p4 p5 p6 p7 p8 p9
      have := pprob x
      rcases fr _ (FullRecordOn.success (mΩ := d.mΩ) H.full) with h0 | h0
      · exact measure_mono_null inter_subset_left h0
      have aG : ∀ᵐ ω ∂κ x, ω ∈ d.G := (@prob_compl_eq_zero_iff d.Ω d.mΩ (κ x) _ _ hG).2 h0
      exact fibre_null h4 h5 (twoSidesBound h7.1 h7.2) fr this f1 f2
        (hB.measurable_wall.mono H.base_le le_rfl) H.measurable_other H.measurable_shifts aG p1
        (by filter_upwards [aG, p2] with ω a b using b a)
        (p3.mono fun ω h => ⟨h.1, h.2.2⟩)
        (by filter_upwards [aG, p4] with ω a b using b a) p5
        (by filter_upwards [aG, p6] with ω a b using (b a).1)
        (by filter_upwards [aG, p7] with ω a b using b a)
        (by filter_upwards [aG, p8] with ω a b using b a)
        hGE
        (by filter_upwards [p9] with ω a hω using fun h => hω.2 ((a hω.1).2 h))
    obtain ⟨x, hx, hx'⟩ := ppos _ hGE (pos_iff_ne_zero.2 hpos) _ key
    exact hx'.ne' hx
  filter_upwards [hEA, measure_eq_zero_iff_ae_notMem.1 hnull] with ω h h' hω
  exact (h hω).1 (by_contra fun hn => h' ⟨hω, hn⟩)

#print axioms Gap2_plan

end CriticalFK.P1246
