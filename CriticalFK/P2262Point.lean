import CriticalFK.P2262Line
import CriticalFK.P2252
import CriticalFK.P2262Near

/-! P2262, part 13: **from slots to points.** A slot whose edges tend to a point x and whose number on a side of a ring tends to r is the slot at x: the ring path is x at the fraction of r (`ring_lim`). The same for places on an interface, the two ends included (`seat_lim`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2262
open I01 P1548 P2153 P2179
open P2178 (trace)
open P2067 (ringPath)
open P1480 (turnTo)
open P2082 (Good loop)
open P1867 (RingRun Seen)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {b : Block Ω} {D : K13.Data} {V : S12.Address → K13.Visit} {x : ST1.Sphere} {ℓ : ℕ → ℕ}

/-- The label ℓ j has an edge, and its edges tend to x. -/
def At (y : RawSurfaceData Ω) (ω : Ω) (ℓ : ℕ → ℕ) (x : ST1.Sphere) : Prop := (∀ᶠ j in atTop, (trace y ω j (ℓ j)).Nonempty) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ p ∈ trace y ω j (ℓ j), dist p x < ε

/-- Sets whose limit is in one point are near this point. -/
theorem near_upper {A : ℕ → Set ST1.Sphere} (h : spatialUpperLimit A ⊆ {x}) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ p ∈ A j, dist p x < ε := by
  by_contra hn
  rw [not_eventually] at hn
  have h0 : ∀ j, ∃ p : ST1.Sphere, (¬ ∀ p ∈ A j, dist p x < ε) → p ∈ A j ∧ ε ≤ dist p x := fun j => by
    by_cases k : ∀ p ∈ A j, dist p x < ε
    · exact ⟨x, fun h => absurd k h⟩
    · push Not at k
      obtain ⟨p, h1, h2⟩ := k
      exact ⟨p, fun _ => ⟨h1, h2⟩⟩
  choose p hp using h0
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop hn
  obtain ⟨w, ψ, hψ, hw⟩ := CompactSpace.tendsto_subseq fun i => p (φ i)
  have h2 : ∀ i, p (φ (ψ i)) ∈ A (φ (ψ i)) ∧ ε ≤ dist (p (φ (ψ i))) x := fun i => hp _ (h1 _)
  have h3 : w ∈ spatialUpperLimit A := by
    refine mem_iInter.2 fun k => mem_closure_of_tendsto hw ?_
    filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually_ge_atTop k] with i hi
    exact mem_iUnion₂.2 ⟨_, hi, (h2 i).1⟩
  obtain rfl := h h3
  have h4 : ε ≤ dist w w := ge_of_tendsto (hw.dist tendsto_const_nhds) (.of_forall fun i => (h2 i).2)
  rw [dist_self] at h4
  linarith

/-- If the edges lie in A, then x lies in the limit of A. -/
theorem At.mem (h : At y ω ℓ x) {A : ℕ → Set ST1.Sphere} (hA : ∀ᶠ j in atTop, trace y ω j (ℓ j) ⊆ A j) : x ∈ spatialUpperLimit A := by
  refine P1848.mem_upper fun ε hε => ?_
  filter_upwards [h.1, h.2 ε hε, hA] with j ⟨p, hp⟩ h2 h3
  exact ⟨p, h3 hp, h2 p hp⟩

/-- **A slot of a ring near the number r.** -/
theorem ring_lim (G : Good (surfaceInput y ω,D) V) {g d : S12.Address} (hs : Sides (surfaceInput y ω) g d) {t : Bool}
    (ht : ∀ u w : ℝ, 0 < u → u < w → w < size (surfaceInput y ω) g d → ringRim y ω g d u w = (fun r => ringPath (surfaceInput y ω) D V g (turnTo t (r / size (surfaceInput y ω) g d))) '' Icc u w)
    {r : ℝ} (r0 : 0 < r) (r1 : r < size (surfaceInput y ω) g d) (hx : ∀ u w : ℝ, 0 < u → u < r → r < w → w < size (surfaceInput y ω) g d → x ∈ ringRim y ω g d u w) :
    ringPath (surfaceInput y ω) D V g (turnTo t (r / size (surfaceInput y ω) g d)) = x := by
  have hc : Continuous fun r => ringPath (surfaceInput y ω) D V g (turnTo t (r / size (surfaceInput y ω) g d)) := by
    refine (P2148.ring_cont G (P2082.own_positive G (P2252.own_side hs))).comp ?_
    unfold turnTo; split_ifs <;> fun_prop
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ, h1, h2⟩ := Metric.continuous_iff.1 hc r ε hε
  set η := min (δ / 2) (min (r / 2) ((size (surfaceInput y ω) g d - r) / 2)) with hη
  have e0 : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have e1 : η ≤ δ / 2 := min_le_left _ _
  have e2 : η ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : η ≤ (size (surfaceInput y ω) g d - r) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have h3 := hx (r - η) (r + η) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [ht _ _ (by linarith) (by linarith) (by linarith)] at h3
  obtain ⟨r', ⟨q1, q2⟩, rfl⟩ := h3
  rw [dist_comm]
  exact (h2 r' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).le

/-- The edges of slots with numbers near r tend to a point of every part of the side around r. -/
theorem At.ring (h : At y ω ℓ x) (hP : Tendsto y.primary.scale atTop atTop) {g d : S12.Address} {r : ℝ} (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ n : ℕ, Ring y ω j g d n (ℓ j) ∧ |(n : ℝ) - r * y.primary.scale j| ≤ ε * y.primary.scale j)
    {u w : ℝ} (h1 : u < r) (h2 : r < w) : x ∈ ringRim y ω g d u w := by
  refine h.mem ?_
  filter_upwards [hr (min (r - u) (w - r)) (lt_min (by linarith) (by linarith)), hP.eventually_gt_atTop 0] with j ⟨n, n1, n2⟩ k p hp
  have m1 := mul_le_mul_of_nonneg_right (min_le_left (r - u) (w - r)) k.le
  have m2 := mul_le_mul_of_nonneg_right (min_le_right (r - u) (w - r)) k.le
  rw [abs_le] at n2
  refine mem_iUnion₂.2 ⟨(ℓ j, n), ⟨n1, ?_, ?_⟩, hp⟩
  · change u * _ ≤ (n : ℝ); linarith [sub_mul r u (y.primary.scale j)]
  · change (n : ℝ) ≤ w * _; linarith [sub_mul w r (y.primary.scale j)]

/-- The number on the ring over the place φ of a slice, as a fraction of the ring: c + φ/ρ, or c' - φ/ρ. -/
def frac (d : Bool) (ρ c c' φ : ℝ) : ℝ := if d then c + φ / ρ else c' - φ / ρ

/-- **An entry of a slice near the place φ**, the ends included. -/
theorem seat_lim (h : At y ω ℓ x) (S : P1860.Fit y ω) (T : P2067.Toured (surfaceInput y ω) D V) {g : S12.Address} {ρ c c' φ : ℝ} {d : Bool} {R : ∀ j, RingPanel (ST1.representative (y.primary.finite j ω).2.1.1.1)}
    {F : ℕ → List (ℕ × ℕ)} {lo hi : ℕ → ℕ} (H : RingRun y.primary ω g (P2067.turned (surfaceInput y ω) g) ρ R) (hc : Continuous (ringPath (surfaceInput y ω) D V g)) (K : P2223.Seated y ω R F lo hi d)
    (h1 : Tendsto (fun j => (lo j : ℝ) / (R j).outer) atTop (𝓝 c)) (h2 : Tendsto (fun j => (hi j : ℝ) / (R j).outer) atTop (𝓝 c')) {n : ℕ → ℕ} (hn : ∀ᶠ j in atTop, (ℓ j, n j) ∈ F j)
    (hφ : Tendsto (fun j => (n j : ℝ) / y.primary.scale j) atTop (𝓝 φ)) : ringPath (surfaceInput y ω) D V g (frac d ρ c c' φ) = x := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ, d0, d1⟩ := P2185.run_close S T H hc (frac d ρ c c' φ) (half_pos hε)
  have hρ := H.pos
  have hO : Tendsto (fun j => (n j : ℝ) / (R j).outer) atTop (𝓝 (φ / ρ)) := by
    refine (hφ.div H.outer hρ.ne').congr' ?_
    filter_upwards [H.scale.eventually_gt_atTop 0] with j hj
    exact div_div_div_cancel_right₀ hj.ne' _ _
  have hS : Tendsto (fun j => δ * ρ / 4 * (y.primary.scale j / (R j).outer)) atTop (𝓝 (δ / 4)) := by
    have := (H.outer.inv₀ hρ.ne').const_mul (δ * ρ / 4)
    rw [show δ * ρ / 4 * ρ⁻¹ = δ / 4 by field_simp] at this
    exact this.congr fun j => by rw [inv_div]
  have hA : ∀ᶠ j in atTop, |(if d then (lo j : ℝ) / (R j).outer + n j / (R j).outer else (hi j : ℝ) / (R j).outer - n j / (R j).outer) - frac d ρ c c' φ| < δ / 2 := by
    have : Tendsto (fun j => if d then (lo j : ℝ) / (R j).outer + n j / (R j).outer else (hi j : ℝ) / (R j).outer - n j / (R j).outer) atTop (𝓝 (frac d ρ c c' φ)) := by
      unfold frac
      cases d
      · simpa using h2.sub hO
      · simpa using h1.add hO
    have := Metric.tendsto_nhds.1 this (δ / 2) (half_pos d0)
    simpa only [Real.dist_eq] using this
  obtain ⟨j, k1, k2, k3, k4, k5, k6, k7, k8⟩ := (d1.and (hA.and ((hS.eventually_lt_const (show δ / 4 < δ / 2 by linarith)).and ((K.sits (δ * ρ / 4) (by positivity)).and (H.base.and (hn.and ((h.2 (ε / 2) (half_pos hε)).and (H.outer_top.eventually_gt_atTop 0)))))))).exists
  obtain ⟨o, o1, o2, z, hz⟩ := k4 _ k6
  have k8 : (0 : ℝ) < (R j).outer := by exact_mod_cast k8
  have ho : o < (R j).outer := by
    obtain ⟨t, ⟨i, i1, i2, -⟩, -⟩ := mem_iUnion₂.1 (o2 hz)
    have := k5 i; omega
  have hd : |(o : ℝ) / (R j).outer - frac d ρ c c' φ| < δ := by
    have m1 : |(o : ℝ) / (R j).outer - (if d then (lo j : ℝ) / (R j).outer + n j / (R j).outer else (hi j : ℝ) / (R j).outer - n j / (R j).outer)| < δ / 2 := by
      have m2 : |(o : ℝ) - (if d then (lo j : ℝ) + n j else (hi j : ℝ) - n j)| ≤ δ * ρ / 4 * y.primary.scale j := by
        refine le_trans (le_of_eq ?_) o1
        unfold P2223.place
        cases d
        · rw [← abs_neg]; congr 1; simp; ring
        · congr 1; simp; ring
      have e : (o : ℝ) / (R j).outer - (if d then (lo j : ℝ) / (R j).outer + n j / (R j).outer else (hi j : ℝ) / (R j).outer - n j / (R j).outer) = ((o : ℝ) - (if d then (lo j : ℝ) + n j else (hi j : ℝ) - n j)) / (R j).outer := by
        split_ifs <;> ring
      rw [e, abs_div, abs_of_pos k8]
      refine lt_of_le_of_lt (div_le_div_of_nonneg_right m2 k8.le) ?_
      rwa [mul_div_assoc]
    calc _ ≤ _ := abs_sub_le _ _ _
      _ < δ := by linarith
  obtain ⟨s, hs, hz⟩ := mem_iUnion₂.1 hz
  have q1 := k1 o ho hd (ℓ j) (fun a ha => fun z hz => o2 (mem_iUnion₂.2 ⟨a, ha, hz⟩)) s hs z hz
  have q2 := k7 _ (mem_image_of_mem _ (mem_iUnion₂.2 ⟨s, hs, hz⟩))
  rw [dist_comm] at q1
  exact ((dist_triangle _ _ _).trans_lt (add_lt_add q1 q2)).le.trans (by linarith)

end CriticalFK.P2262
