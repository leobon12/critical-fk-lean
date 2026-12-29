import CriticalFK.P2271Exact
import CriticalFK.P2185Land
import CriticalFK.P2219Path

/-! P2271, part 3: **when the trunk of a caller a meets the ring of its child i** (`meet`), in the words of the input: at the birth σ of the child, or later at a time ρ, and then the side of the birth stays above a level g between σ and ρ
and reaches it at ρ; g is above the side just before the birth. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2271
open K13 hiding kid lifeOf sideOf nodeAt core signOf sourceOf
open P1832 P1855
open P598 (BornAt lifeOf sideOf perimOf)
open P2036 (nd)
open P2082 (loop wall)
open P1552 (sideIx)
open P1551 (whole)
open P2185 (pt)

variable {v : I01.SurfaceInput} {D : K13.Data} {V : S12.Address → K13.Visit}

theorem loop_edge {r : Tour} (h : P2082.Good r V) {a : S12.Address} (hp : (V a).positive = true) : loop r (V a) = closure (cell r (V a)) \ cell r (V a) := by
  obtain ⟨W, t, -, hv, e, e', -⟩ := wall h hp
  rw [e', e, trace_of (P209.sides hv t)]

theorem meet (G : P2082.Good (v,D) V) (hD : Sharp D) {a : S12.Address} {i : ℕ} {k : Fin 2} {σ ρ : ℝ≥0} (hb : BornAt v a i k σ) (hs : (nd v (P598.kid a i)).2.1 = true) (hρ : (ρ : ℝ≥0∞) < lifeOf (nd v a))
    (hm : pt D V a ρ ∈ loop (v,D) (V (P598.kid a i))) :
    ρ = σ ∨ σ < ρ ∧ ∃ g, Function.leftLim (sideOf (nd v a) k) σ < g ∧ (sideOf (nd v a) k ρ = g ∨ Function.leftLim (sideOf (nd v a) k) ρ = g) ∧ ∀ u, σ ≤ u → u < ρ → g ≤ sideOf (nd v a) k u := by
  have R := G.ready
  have hp : (V (P598.kid a i)).positive = true := (R.signs _).1.symm.trans hs
  have hcut := (R.born a i k σ).1 hb
  have ek : P598.kid a i = P873.child a i := P1860.kid_child a i
  have hpos : 0 < S07.sideJump ((V a).path D.1) (sideIx k) ((V a).start + σ) := by
    by_contra hn
    have := ((R.positive_iff hcut).2 hn).1
    rw [← ek, hp] at this; cases this
  obtain ⟨j', c1, c, c2, c3⟩ := G.tour.tour.children a i
  obtain rfl := K13.cut_unique hcut c1
  dsimp only at c2 c3
  rw [ite_eq_left hpos] at c3
  obtain ⟨n, hn, he⟩ := c3
  have hmet : K13.Met D.1 (V a).caller := R.tour.met a
  obtain ⟨X, L1, L2⟩ := hD (V a).caller (V a).goal hmet
  -- the child
  obtain ⟨m, hm1⟩ : ∃ m, ((V a).branch D.1).exploration.offspring m = some c := by
    unfold S07.jumpComponent at c2
    split_ifs at c2 with h
    exact ⟨_, c2⟩
  obtain ⟨hcs, ht⟩ : S07.toBool (sideIx k) = c.side ∧ c.time = (V a).start + σ := by
    unfold S07.jumpComponent at c2
    split_ifs at c2 with h
    obtain ⟨c', h1, h2, h3⟩ := Nat.find_spec h
    cases Option.some.inj (h1.symm.trans c2)
    exact ⟨h3.symm, h2⟩
  obtain ⟨C1, C2, C3⟩ := L2 m c hm1
  have ip : InjOn (quantum D.1 (V a).caller).embed (Metric.closedBall 0 1) := P1863.embed_inj (r := (v,D)) G.rim.tour.charts hmet
  have hc := (quantum D.1 (V a).caller).continuous_embed
  have ecell : cell (v,D) (V (P598.kid a i)) = (quantum D.1 (V a).caller).embed '' (c.chart '' Metric.ball 0 1) := by
    rw [(whole (r := (v,D)) G.tour.tour (P598.kid a i) hp).2.1]
    exact (congrArg (region (v,D)) he.caller).trans hn.1.2.2
  rw [loop_edge G hp, ecell] at hm
  have hcl : closure ((quantum D.1 (V a).caller).embed '' (c.chart '' Metric.ball 0 1)) ⊆ (quantum D.1 (V a).caller).embed '' (c.chart '' Metric.closedBall 0 1) :=
    closure_minimal (image_mono (image_mono Metric.ball_subset_closedBall)) (((isCompact_closedBall _ _).image_of_continuousOn C1).image hc).isClosed
  obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hcl hm.1
  set b := (V a).branch D.1 with hbdef
  have e' : c.chart z = b.exploration.geometry.trunk ((V a).start + ρ) := ip (C2 (mem_image_of_mem _ hz)) (L1 _) e
  have hz1 : z ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 fun h => hm.2 ?_)
    exact ⟨_, ⟨z, mem_ball_zero_iff.2 h, rfl⟩, e⟩
  obtain ⟨q, hq, e2⟩ := C3 (mem_image_of_mem _ hz1)
  have hcp : c.positive = true := by
    obtain ⟨a', h1, -, -, h4, -⟩ := P228.jump_child X.matched hm1
    have : a' = sideIx k := by rw [← hcs] at h1; revert h1; cases a' <;> cases sideIx k <;> simp [S07.toBool]
    rw [this, ht] at h4
    exact h4.2 hpos
  have hlife := (R.alive a ρ).1 hρ
  have LL : ∀ {τ : ℝ≥0}, 0 < τ → S07.sideLeft ((V a).path D.1) (sideIx k) ((V a).start + τ) = Function.leftLim (sideOf (nd v a) k) τ := fun {τ} h0 => by
    have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
    exact (leftLim_eq_of_tendsto (R.side_left a k)).symm
  have σ0 : 0 < σ := by obtain ⟨_, _, -, -, -, h, -⟩ := id hb; exact h
  rcases touched X hm1 hcp hlife hq (e'.symm.trans e2.symm) with h | ⟨a', h1, -, h3, h4, h5, h6, h7⟩
  · left
    rw [ht] at h; exact add_left_cancel h
  · right
    have : a' = sideIx k := by rw [← hcs] at h1; revert h1; cases a' <;> cases sideIx k <;> simp [S07.toBool]
    subst this
    rw [ht] at h3 h6 h7
    have h3 : σ < ρ := lt_of_add_lt_add_left h3
    refine ⟨h3, S07.sideLeft ((V a).path D.1) (sideIx k) ((V a).start + σ) + q, ?_, ?_, fun u u1 u2 => ?_⟩
    · rw [← LL σ0]; linarith
    · rw [← LL (σ0.trans h3), R.side a k ρ]; exact h6
    · rw [R.side a k u]
      exact h7 _ ⟨by gcongr, by gcongr⟩

end CriticalFK.P2271
