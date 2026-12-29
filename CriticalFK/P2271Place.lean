import CriticalFK.P2271Pass

/-! P2271, part 9: `Pass.place`: the slot at every depth of the new side of a passage has a place, of one of the two kinds of `Kind`; `Pass.apart`: places of different depths are different. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2271
open I01 P2067 P1548
open P598 (kid perimOf sideOf lifeOf nodeAt BornAt)
open P1480 (turnTo)
open P2036 (nd)
open P2178 (trace SlotAt Shown Even)
open P2153 (Block)
open P2252 (Near Filled)
open P2185 (pt)
open P2082 (loop)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b : Block Ω} {D : K13.Data} {V : S12.Address → K13.Visit} {q : BoundaryPort} {a : S12.Address} {k : Fin 2} {s t : ℝ≥0} {h : ℕ → ℕ} {E L c : ℝ}
variable (C : Scene y b.ω D V) (P : Pass y b q a k s t h E L)

theorem Scene.scale {ω : Ω} (C : Scene y ω D V) : Tendsto y.primary.scale atTop atTop := C.fit.sam.fine.base.scale

/-- Points of the ring of a child lie in its cell. -/
theorem Scene.inside {ω : Ω} (C : Scene y ω D V) {g : S12.Address} (hs : (nd (surfaceInput y ω) g).2.1 = true) (x : ℝ) : ringPath (surfaceInput y ω) D V g x ∈ P598.core .marks (surfaceInput y ω) g := by
  have h1 := P2082.ring_mem C.good (C.positive hs) x
  rw [loop_edge C.good (C.positive hs)] at h1
  have := C.good.core g
  exact this.ge h1.1

theorem Scene.cont {ω : Ω} (C : Scene y ω D V) {g : S12.Address} (hs : (nd (surfaceInput y ω) g).2.1 = true) : Continuous (ringPath (surfaceInput y ω) D V g) := P2148.ring_cont C.good (C.positive hs)

include C P

theorem Pass.back : ∀ τ, 0 < τ → τ < t → Function.leftLim (sideOf (nd (surfaceInput y b.ω) a) k) τ ≠ sideOf (nd (surfaceInput y b.ω) a) k τ →
    ¬ P143.BackAt (sideOf (nd (surfaceInput y b.ω) a) k) τ (Function.leftLim (sideOf (nd (surfaceInput y b.ω) a) k) τ) := fun _ _ h1 h2 =>
  C.back a k (lt_trans (by exact_mod_cast h1) P.life) h2

theorem Pass.even : Even y b.ω fun j x ℓ => SlotAt y b.ω j a (h j) k x ℓ := C.smooth.side a _ t h (C.ready.facts.node_at a) P.life P.stop.1 k

theorem Pass.filled {u w : ℝ} (h0 : 0 < u) (h1 : w < L) : Filled y b.ω (fun j x ℓ => SlotAt y b.ω j a (h j) k x ℓ) u w := by
  filter_upwards [P.taken.1 w h1, P.shown.2 w h1, P.edge, C.scale.eventually_gt_atTop 0] with j k1 k2 k3 k4 x x1 x2
  have x0 : 0 < x := by have : (0 : ℝ) < x := (mul_pos h0 k4).trans_le x1
                        exact_mod_cast this
  obtain ⟨e, he, rfl⟩ := k1 x x0 x2
  exact ⟨e.1, (k2 e.2 e.1 x2).1 he, k3 e he⟩

theorem Pass.into (h0 : 0 < c) (h1 : c < L) {z : ST1.Sphere} (H : Near y b.ω (fun j n ℓ => (ℓ,n) ∈ b.face y q j) c z) : Near y b.ω (fun j x ℓ => SlotAt y b.ω j a (h j) k x ℓ) c z := by
  intro ε hε
  obtain ⟨δ, d0, d1⟩ := H ε hε
  refine ⟨min δ (min c ((L - c) / 2)), lt_min d0 (lt_min h0 (by linarith)), ?_⟩
  filter_upwards [d1, P.shown.2 ((c + L) / 2) (by linarith), C.scale.eventually_gt_atTop 0] with j k1 k2 k3 x ℓ hx hc p hp
  obtain ⟨m1, m2⟩ := lt_min_iff.1 hc
  obtain ⟨m2, m3⟩ := lt_min_iff.1 m2
  rw [abs_lt] at m2 m3
  have x0 : 0 < x := by
    have h2 : 0 < (x : ℝ) / y.primary.scale j := by linarith
    rw [lt_div_iff₀ k3, zero_mul] at h2
    exact_mod_cast h2
  exact k1 x ℓ ((k2 x ℓ ((div_le_iff₀ k3).1 (by linarith))).2 x0 hx) m1 p hp

theorem Pass.out (h1 : c < L) {z : ST1.Sphere} (H : Near y b.ω (fun j x ℓ => SlotAt y b.ω j a (h j) k x ℓ) c z) : Near y b.ω (fun j n ℓ => (ℓ,n) ∈ b.face y q j) c z := by
  intro ε hε
  obtain ⟨δ, d0, d1⟩ := H ε hε
  refine ⟨min δ ((L - c) / 2), lt_min d0 (by linarith), ?_⟩
  filter_upwards [d1, P.shown.2 ((c + L) / 2) (by linarith), C.scale.eventually_gt_atTop 0] with j k1 k2 k3 x ℓ hx hc p hp
  obtain ⟨m1, m3⟩ := lt_min_iff.1 hc
  have m3 := (abs_lt.1 m3).2
  exact k1 x ℓ ((k2 x ℓ ((div_le_iff₀ k3).1 (by linarith))).1 hx) m1 p hp

/-- A depth which is passed by a jump. -/
theorem Pass.ring_strict (h0 : 0 < c) (h1 : c < L) {i : ℕ} {σ : ℝ≥0} (hb : BornAt (surfaceInput y b.ω) a i k σ) (hs : (nd (surfaceInput y b.ω) (kid a i)).2.1 = true) (hσ : σ < t)
    (low : Function.leftLim (sideOf (nd (surfaceInput y b.ω) a) k) σ < E - c) (up : ∀ u, σ ≤ u → u < t → E - c < sideOf (nd (surfaceInput y b.ω) a) k u) :
    Near y b.ω (fun j x ℓ => SlotAt y b.ω j a (h j) k x ℓ) c (ringPath (surfaceInput y b.ω) D V (kid a i) ((sideOf (nd (surfaceInput y b.ω) a) k σ - (E - c)) / perimOf (nd (surfaceInput y b.ω) (kid a i)))) := by
  obtain ⟨j1, j2, j3⟩ := C.jump hb hs
  obtain ⟨h', g1, g2, g3⟩ := gap (P2219.cad _ a k) hσ P.end_ (show E - c < E by linarith) (P.back C) up
  obtain ⟨u₁, u1, u2⟩ := exists_between (max_lt (show E - h' < c by linarith) (show c / 2 < c by linarith))
  obtain ⟨w₁, w1, w2⟩ := exists_between (lt_min h1 (show c < E - Function.leftLim (sideOf (nd (surfaceInput y b.ω) a) k) σ by linarith))
  obtain ⟨w2, w3⟩ := lt_min_iff.1 w2
  have F := P2248.follows (b := b) (q := q) C.fit (C.fine a) P.life P.stop P.end_ P.shown (c := max (E - h') (c / 2)) (lt_max_of_lt_right (by linarith)) u1 (u2.trans w1) w2 hb hσ hs (by linarith)
    fun u e1 e2 => by have := g3 u e1 e2; have := le_max_left (E - h') (c / 2); linarith
  obtain ⟨tb, t1, t2⟩ := side_near C.fit C.seen C.good F.side
  obtain rfl := t1 (P2248.kid_ne a i).1 (P2248.roof_ne _ a i)
  have hsz : P2179.size (surfaceInput y b.ω) (kid a i) (P2153.roof (surfaceInput y b.ω) a) = perimOf (nd (surfaceInput y b.ω) (kid a i)) := by simp [P2179.size, (P2248.kid_ne a i).1]
  have hsp : P2179.spot false (sideOf (nd (surfaceInput y b.ω) a) k σ - E) c = sideOf (nd (surfaceInput y b.ω) a) k σ - (E - c) := by simp [P2179.spot]; ring
  have := up σ le_rfl hσ
  have N := near_follow C.scale F u2 w1 (t2 _ (by rw [hsp]; linarith) (by rw [hsp, hsz]; linarith))
  rw [hsp, hsz] at N
  exact P.into C h0 h1 (by simpa [turnTo] using N)

theorem Pass.ring (h0 : 0 < c) (h1 : c < L) {i : ℕ} {σ : ℝ≥0} (hb : BornAt (surfaceInput y b.ω) a i k σ) (hs : (nd (surfaceInput y b.ω) (kid a i)).2.1 = true) (hσ : σ < t)
    (low : Function.leftLim (sideOf (nd (surfaceInput y b.ω) a) k) σ ≤ E - c) (up : ∀ u, σ ≤ u → u < t → E - c < sideOf (nd (surfaceInput y b.ω) a) k u) :
    Near y b.ω (fun j x ℓ => SlotAt y b.ω j a (h j) k x ℓ) c (ringPath (surfaceInput y b.ω) D V (kid a i) ((sideOf (nd (surfaceInput y b.ω) a) k σ - (E - c)) / perimOf (nd (surfaceInput y b.ω) (kid a i)))) := by
  rcases lt_or_eq_of_le low with l | l
  · exact P.ring_strict C h0 h1 hb hs hσ l up
  obtain ⟨h', g1, g2, g3⟩ := gap (P2219.cad _ a k) hσ P.end_ (show E - c < E by linarith) (P.back C) up
  refine near_lim C.scale (P.even C) (u := c / 2) (w := (c + L) / 2) (by linarith) (by linarith) (by linarith) (P.filled C (by linarith) (by linarith)) fun ε hε => ?_
  have hc : Continuous fun x : ℝ => ringPath (surfaceInput y b.ω) D V (kid a i) ((sideOf (nd (surfaceInput y b.ω) a) k σ - (E - x)) / perimOf (nd (surfaceInput y b.ω) (kid a i))) := (C.cont hs).comp (by fun_prop)
  have e1 : ∀ᶠ x : ℝ in 𝓝[<] c, dist (ringPath (surfaceInput y b.ω) D V (kid a i) ((sideOf (nd (surfaceInput y b.ω) a) k σ - (E - x)) / perimOf (nd (surfaceInput y b.ω) (kid a i))))
      (ringPath (surfaceInput y b.ω) D V (kid a i) ((sideOf (nd (surfaceInput y b.ω) a) k σ - (E - c)) / perimOf (nd (surfaceInput y b.ω) (kid a i)))) < ε :=
    (Metric.tendsto_nhds.1 (hc.tendsto c) ε hε).filter_mono nhdsWithin_le_nhds
  obtain ⟨c', k1, k2, k3⟩ := (e1.and (Ioo_mem_nhdsLT (show max (max 0 (c - ε)) (E - h') < c from max_lt (max_lt h0 (by linarith)) (by linarith)))).exists
  obtain ⟨k2, k4⟩ := max_lt_iff.1 k2
  obtain ⟨k2, k5⟩ := max_lt_iff.1 k2
  exact ⟨c', _, by rw [abs_lt]; constructor <;> linarith, P.ring_strict C k2 (k3.trans h1) hb hs hσ (by linarith) fun u u1 u2 => by linarith [g3 u u1 u2], k1⟩

/-- A depth whose level was a value of the side for the last time at ρ: the point of the trunk. Slightly smaller depths lie on small rings which were exposed soon after ρ. -/
theorem Pass.tip (h0 : 0 < c) (h1 : c < L) {ρ : ℝ≥0} (hρ : ρ < t) (val : sideOf (nd (surfaceInput y b.ω) a) k ρ = E - c) (up : ∀ u, ρ < u → u < t → E - c < sideOf (nd (surfaceInput y b.ω) a) k u) :
    Near y b.ω (fun j x ℓ => SlotAt y b.ω j a (h j) k x ℓ) c (pt D V a ρ) := by
  refine near_lim C.scale (P.even C) (u := c / 2) (w := (c + L) / 2) (by linarith) (by linarith) (by linarith) (P.filled C (by linarith) (by linarith)) fun ε hε => ?_
  have R := C.ready
  have T := C.good.tour
  have ρl : (ρ : ℝ≥0∞) < lifeOf (nd (surfaceInput y b.ω) a) := lt_trans (by exact_mod_cast hρ) P.life
  obtain ⟨E₀, f1, -, f2⟩ := P2185.small_cells R.facts T a (half_pos hε)
  have t1 : ∀ᶠ u in 𝓝[>] ρ, dist (pt D V a u) (pt D V a ρ) < ε / 2 :=
    (Metric.tendsto_nhds.1 (P2185.pt_cont R.facts T ρl) _ (half_pos hε)).filter_mono nhdsWithin_le_nhds
  have t2 : ∀ᶠ u in 𝓝[>] ρ, u ∉ E₀ := by
    have : ∀ᶠ u in 𝓝[≠] ρ, u ∉ E₀ := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((f1.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (show ρ ∈ (E₀ \ {ρ})ᶜ by simp)), self_mem_nhdsWithin] with u h1 h2 h4 using h1 ⟨h4, h2⟩
    exact this.filter_mono (nhdsWithin_mono _ fun u hu => ne_of_gt hu)
  obtain ⟨t', t3, t4⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hρ).1 (t1.and (t2.and (Ioo_mem_nhdsGT hρ)))
  obtain ⟨m, m1, m2⟩ := exists_between (show ρ < t' from t3)
  have mt : m < t := (t4 ⟨m1, m2⟩).2.2.2
  obtain ⟨h', g1, g2, g3⟩ := gap (P2219.cad _ a k) mt P.end_ (show E - c < E by linarith) (P.back C) fun u u1 u2 => up u (m1.trans_le u1) u2
  have ne : ∀ᵐ c : ℝ, sideOf (nd (surfaceInput y b.ω) a) k 0 ≠ c := by simp [ae_iff]
  obtain ⟨x, x1, x2, n1, n2⟩ := P2219.ae_pick ((P2219.ae_sub (R.miss a) E).and (P2219.ae_sub ne E)) (show max (max 0 (c - ε)) (E - h') < c from max_lt (max_lt h0 (by linarith)) (by linarith))
  obtain ⟨x1, x5⟩ := max_lt_iff.1 x1
  obtain ⟨x3, x4⟩ := max_lt_iff.1 x1
  obtain ⟨_, ⟨r, r1, rfl⟩, r2⟩ := (isGLB_lt_iff P.low).1 (show E - L < E - x by linarith)
  obtain ⟨i, -, -, p₁, q₁, σ, a1, a2, hb, -, hσ, hs, hlow, hup, -⟩ := P2219.rises R P.lt P.life P.end_ x3 ⟨r, r1, r2⟩ (n1 k) n2
  cases P2219.node R a1
  cases P2219.node R a2
  obtain ⟨j1, j2, j3⟩ := C.jump hb hs
  have s1 : ρ < σ := by
    by_contra hn
    have := hup ρ (not_lt.1 hn) hρ
    linarith
  have s2 : σ ≤ m := by
    by_contra hn
    have := P143.le_leftLim_of (P2219.cad (surfaceInput y b.ω) a k) (not_le.1 hn) (h := h') fun u hu => (g3 u hu.1.le (hu.2.trans hσ)).le
    linarith
  have s3 := t4 ⟨s1, s2.trans_lt m2⟩
  refine ⟨x, _, by rw [abs_lt]; constructor <;> linarith, P.ring_strict C x3 (x2.trans h1) hb hs hσ (by linarith) hup, ?_⟩
  have s4 := f2 i k σ hb s3.2.1 _ (C.inside hs ((sideOf (nd (surfaceInput y b.ω) a) k σ - (E - x)) / perimOf (nd (surfaceInput y b.ω) (kid a i)))) _ (P2185.pt_touch R.facts T hb)
  have s5 := s3.1
  exact (dist_triangle _ (pt D V a σ) _).trans_lt (by linarith)

/-- **Every depth has a place.** -/
theorem Pass.place (h0 : 0 < c) (h1 : c < L) : ∃ z, Kind (surfaceInput y b.ω) D V a k t E c z ∧ Near y b.ω (fun j x ℓ => SlotAt y b.ω j a (h j) k x ℓ) c z := by
  obtain ⟨_, ⟨r, r1, rfl⟩, r2⟩ := (isGLB_lt_iff P.low).1 (show E - L < E - c by linarith)
  obtain ⟨ρ, a1, a2, a3, a4 | ⟨a4, a5, a6⟩⟩ := split (s := s) (P2219.cad (surfaceInput y b.ω) a k) P.end_ (show E - c < E by linarith) ⟨r, r1.1, r1.2, r2⟩
  · exact ⟨_, .tip ρ a2 a4 a3 rfl, P.tip C h0 h1 a2 a4 a3⟩
  · have hd : 0 < sideOf (nd (surfaceInput y b.ω) a) k ρ - Function.leftLim (sideOf (nd (surfaceInput y b.ω) a) k) ρ := by linarith
    obtain ⟨i, b1, b2, -⟩ := P2219.birth C.ready (lt_trans (by exact_mod_cast a2) P.life) hd.ne'
    rw [decide_eq_true hd] at b2
    have up : ∀ u, ρ ≤ u → u < t → E - c < sideOf (nd (surfaceInput y b.ω) a) k u := fun u u1 u2 => (eq_or_lt_of_le u1).elim (fun e => e ▸ a6) fun e => a3 u e u2
    exact ⟨_, .ring i ρ b1 b2 a2 a5 up rfl, P.ring C h0 h1 b1 b2 a2 a5 up⟩

end CriticalFK.P2271
