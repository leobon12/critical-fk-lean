import CriticalFK.P1246Moment
import CriticalFK.P1246Defs
import CriticalFK.P1210Green
import CriticalFK.P1209Plan

/-! P1246: sides are determined by their windows; constant fields; the pointwise bound of the union
mean in the child cells from the comparison of two sides. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1246
open S10 P801 P1018 P1065

theorem not_isolated : ¬ IsOpen ({pole} : Set Sph) := fun h => by
  have h1 := h.mem_nhds (mem_singleton pole)
  have h2 : ({pole} : Set Sph) ∈ 𝓝[≠] (OnePoint.infty : OnePoint ℂ) := mem_nhdsWithin_of_mem_nhds h1
  have h3 : (∅ : Set Sph) ∈ 𝓝[≠] (OnePoint.infty : OnePoint ℂ) := by
    filter_upwards [h2, self_mem_nhdsWithin] with x hx hy using hy hx
  exact (inferInstance : (𝓝[≠] (OnePoint.infty : OnePoint ℂ)).NeBot).ne (empty_mem_iff_bot.1 h3)

/-- The side of a valid wall can be read from its window. -/
theorem side_eq {W W' : S10.Wall} {s s' : Side} (hW : W.Valid) (hW' : W'.Valid)
    (h : sideWindow W s = sideWindow W' s') : W.side s = W'.side s' := by
  have key : ∀ {W W' : S10.Wall} {s s' : Side}, W.Valid → W'.Valid →
      sideWindow W s = sideWindow W' s' → W.side s ⊆ W'.side s' := by
    intro W W' s s' hW hW' h x hx
    have hp : ∀ z : ℂ, pt z ∈ W.side s ↔ pt z ∈ W'.side s' := fun z => by
      have := congrArg (fun V : Window => z ∈ points V) h
      simpa only [P206.points_side, mem_preimage, eq_iff_iff] using this
    induction x using OnePoint.rec with
    | coe z => exact (hp z).1 hx
    | infty =>
      by_contra hn
      have h1 := P209.sides hW s
      have h2 := P209.sides hW' s'
      have h3 : (OnePoint.infty : Sph) ∈ closure (W'.side s'.opp) := by
        rw [h2.symm.closureA]
        by_contra h4
        rw [mem_union, not_or] at h4
        exact ((h2.union ▸ h4.2 : (OnePoint.infty : Sph) ∈ W'.side s' ∪ W'.side s'.opp)).elim hn h4.1
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 h3 _ h1.openA hx
      have sub : ∀ y ∈ W.side s ∩ W'.side s'.opp, y = pole := by
        rintro y ⟨a, b⟩
        induction y using OnePoint.rec with
        | infty => rfl
        | coe z => exact (h2.disj.le_bot ⟨(hp z).1 a, b⟩).elim
      refine not_isolated ?_
      have : W.side s ∩ W'.side s'.opp = {pole} :=
        Subset.antisymm sub fun z hz => by rw [mem_singleton_iff.1 hz, ← sub y ⟨hy, hy'⟩]; exact ⟨hy, hy'⟩
      rw [← this]
      exact h1.openA.inter h2.openB
  exact Subset.antisymm (key hW hW' h) (key hW' hW h.symm)

/-- The closure of the opposite side is the complement of the side. -/
theorem closure_opp {W : S10.Wall} (hW : W.Valid) (s : Side) :
    closure (W.side s.opp) = (W.side s)ᶜ := by
  have h := P209.sides hW s
  rw [h.symm.closureA]
  ext x
  constructor
  · rintro (hx | hx) hs
    · exact h.disj.le_bot ⟨hs, hx⟩
    · exact h.disjA.le_bot ⟨hs, hx⟩
  · intro hx
    by_contra hn
    rw [mem_union, not_or] at hn
    exact ((h.union ▸ hn.2 : x ∈ W.side s ∪ W.side s.opp)).elim hx hn.1

/-- On a trivial record a recorded field is almost surely constant. -/
theorem const_field {Ω : Type} {ℛ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] (hle : ℛ ≤ mΩ)
    (hf : ∀ E : Set Ω, MeasurableSet[ℛ] E → Q E = 0 ∨ Q E = 1) {g : Ω → PlaneField}
    (hg : Measurable[ℛ] g) : ∃ g₀, ∀ᵐ ω ∂Q, g ω = g₀ := by
  choose c hc using fun j => const_real hle hf
    ((LQGMetric.measurable_distOn_apply (U := (⊤ : Window)) (P1210.gen j)).comp hg)
  have h1 := ae_all_iff.2 hc
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure Q
  obtain ⟨ω₀, h₀⟩ := h1.exists
  refine ⟨g ω₀, h1.mono fun ω h => DFunLike.ext _ _ fun φ => ?_⟩
  obtain ⟨j, hj, -⟩ := P1210.exists_gen φ
  refine tendsto_nhds_unique (hj (g ω)) ((hj (g ω₀)).congr fun i => ?_)
  exact (h₀ (j i)).trans (h (j i)).symm

/-- The comparison of two sides, as it is used: both cases of the plan of `P1065.Gap5`. -/
def TwoSidesBound : Prop := ∀ (W W₂ : S10.Wall) (s s₂ : Side) (k n k' n' : ℕ) (c e : ℝ)
  (v : ℂ → ℝ) (z : ℂ), P1209.Meet W W₂ s s₂ k n k' n' c e v z → v z ≤ max c e

theorem twoSidesBound (h2 : P1209.Gap2) (h3 : P1209.Gap3) : TwoSidesBound := by
  intro W W₂ s s₂ k n k' n' c e v z h
  by_cases hp : ∃ p, p ∉ W.side s ∧ p ∉ W₂.side s₂
  · exact h2 _ _ _ _ _ _ _ _ _ _ _ _ h hp
  · refine h3 _ _ _ _ _ _ _ _ _ _ _ _ h fun p => ?_
    by_contra hc
    exact hp ⟨p, fun k => hc (Or.inl k), fun k => hc (Or.inr k)⟩

theorem mem_childWindow {S : WallSystem} {W : S10.Wall} {s : Side} {z : ℂ}
    (h : z ∈ points (childWindow S W s)) : ∃ n X u, ChildAt S W s n X u ∧ pt z ∈ X.side u :=
  interior_subset (s := pt ⁻¹' {z | ∃ n X u, ChildAt S W s n X u ∧ z ∈ X.side u}) h

/-- **The pointwise bound** in all child cells, in the sense of a sign. -/
theorem union_bound (hB : TwoSidesBound) {S : WallSystem} {W W₂ : S10.Wall} {s s₂ : Side}
    {κ : ℕ → ℝ} {e σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {v : ℂ → ℝ}
    (hv : ContinuousOn v (points (childWindow S W s ⊓ sideWindow W₂ s₂)))
    (hκ : ∀ n X u, ChildAt S W s n X u → σ * κ n ≤ σ * e)
    (hM : ∀ n X u, ChildAt S W s n X u → ∀ i,
      rationalPoint i ∈ points (sideWindow X u ⊓ sideWindow W₂ s₂) → ∃ k m k' m',
        P1209.Meet X W₂ u s₂ k m k' m' (κ n) e v (rationalPoint i)) :
    ∀ z ∈ points (childWindow S W s ⊓ sideWindow W₂ s₂), σ * v z ≤ σ * e := by
  intro z hz
  obtain ⟨n, X, u, hX, hzX⟩ := mem_childWindow hz.1
  have hrat : ∀ i, rationalPoint i ∈ points (sideWindow X u ⊓ sideWindow W₂ s₂) →
      σ * v (rationalPoint i) ≤ σ * e := by
    intro i hi
    obtain ⟨k, m, k', m', h⟩ := hM n X u hX i hi
    have h1 := hκ n X u hX
    rcases hσ with rfl | rfl
    · have := hB _ _ _ _ _ _ _ _ _ _ _ _ h
      rw [one_mul, one_mul] at h1 ⊢
      exact this.trans (max_le h1 le_rfl)
    · have := hB _ _ _ _ _ _ _ _ _ _ _ _ h.neg
      have h2 : max (-κ n) (-e) ≤ -e := max_le (by linarith) le_rfl
      linarith
  by_contra hne
  have hzO : z ∈ points (sideWindow X u ⊓ sideWindow W₂ s₂) :=
    ⟨by have : z ∈ points (sideWindow X u) := by rw [P206.points_side]; exact hzX
        exact this, hz.2⟩
  have hc : ContinuousAt (fun z => σ * v z) z := continuousAt_const.mul
    (hv.continuousAt ((childWindow S W s ⊓ sideWindow W₂ s₂).isOpen.mem_nhds hz))
  have hn := (hc.eventually (isClosed_Iic.isOpen_compl.mem_nhds
    (show σ * v z ∈ (Iic (σ * e))ᶜ from hne))).and
      ((sideWindow X u ⊓ sideWindow W₂ s₂).isOpen.mem_nhds hzO)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hn
  obtain ⟨i, hi⟩ := P202.denseRange_rationalPoint.exists_mem_open
    Metric.isOpen_ball ⟨z, Metric.mem_ball_self hr⟩
  exact (hball _ hi).1 (hrat i (hball _ hi).2)

end CriticalFK.P1246
