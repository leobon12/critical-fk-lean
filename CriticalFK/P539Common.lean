import CriticalFK.P539Repair
import CriticalFK.P539Sides
import CriticalFK.P539Positive
import CriticalFK.P705Companion

/-! P539: the free maps of all offsets on one sample space, with one limit sphere and one height. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P539
open I01 S09 ST3

theorem coordinate_eq {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (n : ℕ) (w : ST1.Sphere) :
    primaryCoordinate p ω n w = ST4.uniformization (ST1.representative (p.finite n ω).2.1.1.1).1
      (p.finite n ω).2.1.1.2 ((p.placement ω n).symm w) := by
  have h : ∃ f : ST1.Sphere ≃ₜ ST1.Sphere, ∀ z, f z = ST4.uniformization (ST1.representative (p.finite n ω).2.1.1.1).1
      (p.finite n ω).2.1.1.2 ((p.placement ω n).symm z) :=
    ⟨(p.placement ω n).symm.trans (unif (p.finite n ω)), fun z => unif_eq _ _⟩
  unfold primaryCoordinate
  rw [dite_eq_left h]
  exact h.choose_spec w

/-- All comparisons of one sequence of maps with one marked sphere and height. -/
structure Near (z : ℕ → PalmSample) (P : ℕ → ℝ) (S : SphereMarked) (h : ℝ) : Prop where
  normal : Normalizes z S
  central : CentralNear z S
  marked : MarkedComparison (fun n => markOf (z n)) S
  area : Tendsto (fun n => pairAreaUnit (P n) * (2 * ((z n).1 + 1) : ℝ)) atTop (𝓝 (Real.exp (2 * h)))
  ends : S.2.2 = false → S.2.1.IsSimple → (OnePoint.infty : ST3.Sphere) ∉ S.2.1.trace → S.1.2 0 ∉ S.2.1.trace →
    S.1.2 2 ∉ S.2.1.trace → ∀ᶠ n in atTop, (OppositeEnds (z n) ↔ OrdinaryEnds S)

theorem near_of {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} (h : x.SpatialComparison ω)
    (hu : TendstoUniformly (fun j z => primaryCoordinate x.primary ω j z)
      (S16.prescribedNormalization (x.sphere ω).1.2) atTop) :
    Near (fun n => x.primary.finite n ω) x.primary.scale (x.sphere ω) (x.height ω) := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨η, h6, h7⟩, h8, h9⟩ := h
  simp only [coordinate_eq] at hu
  exact ⟨⟨x.primary.placement ω, h1, h2, h3, h4, h5, hu⟩, ⟨x.primary.placement ω, η, h6, h7, hu⟩, h8, h9,
    fun k1 k2 k3 k4 k5 => ends_limit k1 k2 k3 k4 k5 h6 h7 h5⟩

/-- Perimeter of the maps with offset `i`. -/
def per (j : ℕ → ℕ) (i : ℤ) (n : ℕ) : ℝ := (2 : ℝ) ^ (((j n : ℤ) - i).toNat)

theorem per_pos (j : ℕ → ℕ) (i : ℤ) (n : ℕ) : 0 < per j i n := pow_pos two_pos _

theorem per_tendsto {j : ℕ → ℕ} (hj : StrictMono j) (i : ℤ) : Tendsto (per j i) atTop atTop := by
  refine (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).comp ?_
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [hj.tendsto_atTop.eventually_ge_atTop (N + i.toNat)] with n hn
  have := Int.self_le_toNat i
  omega

theorem per_quot {j : ℕ → ℕ} (hj : StrictMono j) (i : ℤ) : ∀ᶠ n in atTop, per j 0 n / per j i n = (2 : ℝ) ^ i := by
  filter_upwards [hj.tendsto_atTop.eventually_ge_atTop i.toNat] with n hn
  have := Int.self_le_toNat i
  have h1 (k : ℤ) (hk : k ≤ j n) : per j k n = (2 : ℝ) ^ ((j n : ℤ) - k) := by
    rw [per, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rw [h1 0 (by omega), h1 i (by omega), ← zpow_sub₀ two_ne_zero]
  congr 1; ring

/-- The free maps of all offsets, their common limit, and the readings of the maps of offset 0. -/
structure Common (j : ℕ → ℕ) (T : ℕ → ℝ) (Ω : Type) [MeasurableSpace Ω] where
  law : Measure Ω
  prob : IsProbabilityMeasure law
  sphere : Ω → SphereMarked
  sphere_meas : Measurable sphere
  height : Ω → ℝ
  height_meas : Measurable height
  ac : law.map (fun ω => (sphere ω,height ω)) ≪ pairContinuumClass
  ca : pairContinuumClass ≪ law.map (fun ω => (sphere ω,height ω))
  maps : ℤ → ℕ → Ω → PalmSample
  maps_law : ∀ i n, Measurable (maps i n) ∧ law.map (maps i n) = pairLaw (per j i n)
  near : ∀ i, ∀ᵐ ω ∂law, Near (fun n => maps i n ω) (per j i) (sphere ω) (height ω)
  values : ∀ᵐ ω ∂law, ∀ q k, ∃ v, Tendsto (fun n => P705.palmValue (T n) (maps 0 n ω) q k) atTop (𝓝 v)

theorem common_exists (hF : StandardFamily) (h8 : P8_5_surface) {j : ℕ → ℕ} {T : ℕ → ℝ} (hj : StrictMono j)
    (hT : ∀ n, 0 < T n) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (r : ℕ → ℕ),
      StrictMono r ∧ Nonempty (Common (j ∘ r) (T ∘ r) Ω) := by
  let ε : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  have ε0 : ε.symm 0 = 0 := rfl
  obtain ⟨Ω, m, hΩ, x, r, hr, hx, hs⟩ := hF (fun e => per j (ε e)) (fun _ => ⟨fun _ => T, fun _ _ => 1⟩)
    fun e => ⟨per_pos j _, per_tendsto hj _, fun _ n => ⟨hT n, one_pos⟩⟩
  have hfree (e) := P705.free_law (hx e).1
  have hlaw (e) : (x e).primary.law = (x 0).primary.law := (hx e).2.2.2.1
  have hin (e) : ∀ᵐ ω ∂(x 0).primary.law, (x e).sphere ω = (x 0).sphere ω ∧ (x e).height ω = (x 0).height ω :=
    (hx e).2.2.2.2.mono fun ω h => ⟨congrArg (fun v : SurfaceInput => v.2.1.1) h, congrArg (fun v : SurfaceInput => v.2.1.2) h⟩
  have hsc (e : ℕ) (i : ℤ) (h : ε e = i) : (x e).primary.scale = per (j ∘ r) i := by rw [(hs e).1, ← h]; rfl
  refine ⟨Ω, m, hΩ, r, hr, ⟨{
    law := (x 0).primary.law
    prob := (hfree 0).1
    sphere := (x 0).sphere
    sphere_meas := (hfree 0).2.1
    height := (x 0).height
    height_meas := (hfree 0).2.2.1
    ac := (hx 0).1.1.2.2.2.1
    ca := (hx 0).1.1.2.2.2.2.1
    maps := fun i => (x (ε.symm i)).primary.finite
    maps_law := fun i n => ?_
    near := fun i => ?_
    values := ?_ }⟩⟩
  · have h1 := (hfree (ε.symm i)).2.2.2.2 n
    rw [hlaw, hsc _ i (ε.apply_symm_apply i)] at h1
    exact h1
  · have h1 := (hx (ε.symm i)).1.1.2.2.2.2.2
    have h2 := (h8 .free Ω (x (ε.symm i)) _ (hx (ε.symm i)).1 (hs (ε.symm i)).2 (hx (ε.symm i)).2.1 (hx (ε.symm i)).2.2.1).2 ⟨0, fun _ => rfl⟩
    rw [hlaw] at h1 h2
    filter_upwards [h1, h2, hin (ε.symm i)] with ω k1 k2 ⟨k3, k4⟩
    have k5 := near_of k1 k2.1
    rwa [k3, k4, hsc _ i (ε.apply_symm_apply i)] at k5
  · filter_upwards [((hx 0).2.2.1 .finite).2.2.1 (by decide)] with ω ⟨v, hv⟩ q k
    refine ⟨(v 0 q k).1, ?_⟩
    have h1 := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hv 0) q) k).fst_nhds
    refine h1.congr fun n => ?_
    exact P705.surface_value (x 0) _ ω 0 n q k

end CriticalFK.P539
