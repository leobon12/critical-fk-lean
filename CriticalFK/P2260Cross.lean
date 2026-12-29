import CriticalFK.P2260Chart
import CriticalFK.P2248
import CriticalFK.P2251
import CriticalFK.P2178Twin

/-! P2260, part 7. `carried` (one chart): around the place x the interface of the passage runs along the ring of a child, so a point which lies on every part of the rim around x has the number of this place on the ring.
`cross` (two charts): the partner of the child has the same number at x, the point of the jump is the same, and a point has only one number on one ring; so the partner slot of the other bridge stands in the other passage at x. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2260
open I01 S08 P1153 P1374 P1644 P1548 P2153 P2179 P2250 P2180
open P1798 (ev_lt)
open P598 (nodeAt sideOf perimOf sourceOf lifeOf kid BornAt)
open P2178 (SlotAt Goes Spent Rises Shown trace Track Like)
open P1823 (Stop)
open P2036 (nd)
open P2148 (tt)
open P2067 (ringPath)
open P1480 (turnTo)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b b' : Block Ω} {V V' : S12.Address → K13.Visit}

/-- z lies on every part of the side of the ring around the number x. -/
def Sees (y : RawSurfaceData Ω) (ω : Ω) (g d : S12.Address) (x : ℝ) (z : ST1.Sphere) : Prop := ∀ u w, 0 < u → u < x → x < w → w < size (surfaceInput y ω) g d → z ∈ ringRim y ω g d u w

theorem Chart.good (C : Chart y b V) : P2082.Good (surfaceInput y b.ω,b.r.2) V := by rw [C.input]; exact C.shown.fine.good

theorem window {x m : ℝ} (h0 : 0 < x) (h1 : x < m) {δ : ℝ} (hδ : 0 < δ) : ∃ u w, 0 < u ∧ u < x ∧ x < w ∧ w < m ∧ x - δ < u ∧ w < x + δ := by
  obtain ⟨u, u1, u2⟩ := exists_between (show max 0 (x - δ) < x from max_lt h0 (by linarith))
  obtain ⟨w, w1, w2⟩ := exists_between (show x < min m (x + δ) from lt_min h1 (by linarith))
  exact ⟨u, w, (le_max_left _ _).trans_lt u1, u2, w1, w2.trans_le (min_le_left _ _), (le_max_right _ _).trans_lt u1, w2.trans_le (min_le_right _ _)⟩

/-- **A point lies on one ring only**, and has one number on a side of it. -/
theorem Chart.same (C : Chart y b V) {g d g' d' : S12.Address} (hs : Sides (surfaceInput y b.ω) g d) (hs' : Sides (surfaceInput y b.ω) g' d') {x x' : ℝ} {z : ST1.Sphere} (h0 : 0 < x) (h1 : x < size (surfaceInput y b.ω) g d)
    (h0' : 0 < x') (h1' : x' < size (surfaceInput y b.ω) g' d') (hz : Sees y b.ω g d x z) (hz' : Sees y b.ω g' d' x' z) : g = g' ∧ (d = d' → x = x') := by
  have G := C.good
  obtain ⟨t, ht⟩ := P2252.side_path C.site.fit C.site.seen G hs
  obtain ⟨t', ht'⟩ := P2252.side_path C.site.fit C.site.seen G hs'
  have p := P2082.own_positive G (P2252.own_side hs)
  have p' := P2082.own_positive G (P2252.own_side hs')
  have pt : ∀ δ > 0, ∃ r, 0 < r ∧ r < size (surfaceInput y b.ω) g d ∧ |r - x| < δ ∧ ringPath (surfaceInput y b.ω) b.r.2 V g (turnTo t (r / size (surfaceInput y b.ω) g d)) = z := fun δ hδ => by
    obtain ⟨u, w, a1, a2, a3, a4, a5, a6⟩ := window h0 h1 hδ
    have := hz u w a1 a2 a3 a4
    rw [ht u w a1 (a2.trans a3) a4] at this
    obtain ⟨r, r1, r2⟩ := this
    exact ⟨r, a1.trans_le r1.1, r1.2.trans_lt a4, by rw [abs_lt]; constructor <;> linarith [r1.1, r1.2], r2⟩
  have pt' : ∀ δ > 0, ∃ r, 0 < r ∧ r < size (surfaceInput y b.ω) g' d' ∧ |r - x'| < δ ∧ ringPath (surfaceInput y b.ω) b.r.2 V g' (turnTo t' (r / size (surfaceInput y b.ω) g' d')) = z := fun δ hδ => by
    obtain ⟨u, w, a1, a2, a3, a4, a5, a6⟩ := window h0' h1' hδ
    have := hz' u w a1 a2 a3 a4
    rw [ht' u w a1 (a2.trans a3) a4] at this
    obtain ⟨r, r1, r2⟩ := this
    exact ⟨r, a1.trans_le r1.1, r1.2.trans_lt a4, by rw [abs_lt]; constructor <;> linarith [r1.1, r1.2], r2⟩
  obtain rfl : g = g' := by
    obtain ⟨r, -, -, -, r1⟩ := pt 1 one_pos
    obtain ⟨r', -, -, -, r1'⟩ := pt' 1 one_pos
    exact P2252.same_ring G hs hs' (r1 ▸ P2082.ring_mem G p _) (r1' ▸ P2082.ring_mem G p' _)
  refine ⟨rfl, ?_⟩
  rintro rfl
  by_contra hne
  have hδ : 0 < |x - x'| / 2 := by have := abs_pos.2 (sub_ne_zero.2 hne); linarith
  -- the same side has the same direction
  have pt'' : ∀ δ > 0, ∃ r, 0 < r ∧ r < size (surfaceInput y b.ω) g d ∧ |r - x'| < δ ∧ ringPath (surfaceInput y b.ω) b.r.2 V g (turnTo t (r / size (surfaceInput y b.ω) g d)) = z := fun δ hδ => by
    obtain ⟨u, w, a1, a2, a3, a4, a5, a6⟩ := window h0' h1' hδ
    have := hz' u w a1 a2 a3 a4
    rw [ht u w a1 (a2.trans a3) a4] at this
    obtain ⟨r, r1, r2⟩ := this
    exact ⟨r, a1.trans_le r1.1, r1.2.trans_lt a4, by rw [abs_lt]; constructor <;> linarith [r1.1, r1.2], r2⟩
  obtain ⟨r, r1, r2, r3, r4⟩ := pt _ hδ
  obtain ⟨r', r1', r2', r3', r4'⟩ := pt'' _ hδ
  have hm : 0 < size (surfaceInput y b.ω) g d := r1.trans r2
  have q := P2082.ring_once G p _ (P2252.turn_open (t := t) r1 r2) _ (Ioo_subset_Icc_self (P2252.turn_open (t := t) r1' r2')) (r4.trans r4'.symm)
  have q : r / size (surfaceInput y b.ω) g d = r' / size (surfaceInput y b.ω) g d := by
    cases t <;> simp only [turnTo, Bool.false_eq_true, ite_false, ite_true] at q <;> linarith
  rw [(div_left_inj' hm.ne').1 q] at r3
  have := abs_sub_le x r' x'
  rw [abs_sub_comm x r'] at this
  linarith

/-- **Around the place x the interface runs along the ring.** -/
theorem Chart.carried (C : Chart y b V) {a : S12.Address} {q : BoundaryPort} {s t : ℝ≥0} {k : Fin 2} {H : ℕ → ℕ} {E L' x c₀ e : ℝ} {i : ℕ} (ht : (t : ℝ≥0∞) < lifeOf (nd (surfaceInput y b.ω) a)) (hh : Stop y.primary b.ω a (nd (surfaceInput y b.ω) a) 0 H t)
    (hE : Tendsto (sideOf (nd (surfaceInput y b.ω) a) k) (𝓝[<] t) (𝓝 E)) (hS : Shown y (b.face y q) (fun j => SlotAt y b.ω j a (H j) k) L') (c0 : 0 < c₀) (cx : c₀ < x) (xL : x < L')
    (hR : Rises (surfaceInput y b.ω) a s t k E c₀ i e) (he : e + (x - c₀) < perimOf (nd (surfaceInput y b.ω) (kid a i))) {z : ST1.Sphere} (hz : ∀ φ ψ, 0 ≤ φ → φ < x → x < ψ → ψ < L' → z ∈ b.rim y q φ ψ) :
    (∃ u w, c₀ < u ∧ u < x ∧ x < w ∧ w < L' ∧ Follows y b q (kid a i) (roof (surfaceInput y b.ω) a) false (e - c₀) u w) ∧ 0 < e + (x - c₀) ∧ Sees y b.ω (kid a i) (roof (surfaceInput y b.ω) a) (e + (x - c₀)) z := by
  have F := C.still.calm.ready.facts
  have hP := C.still.calm.fit.sam.fine.base.scale
  obtain ⟨p₁, q₁, σ, b1, b2, hb, b3, b4, b5, b6, b7, b8⟩ := hR
  cases Option.some.inj ((F.node_at a).symm.trans b1)
  cases Option.some.inj ((F.node_at _).symm.trans b2)
  have e0 : 0 < e := by have := b7 σ le_rfl b4; linarith
  obtain ⟨u, u1, u2⟩ := exists_between cx
  obtain ⟨w, w1, w2⟩ := exists_between (show x < min L' (x + (perimOf (nd (surfaceInput y b.ω) (kid a i)) - (e + (x - c₀)))) from lt_min xL (by linarith))
  have w3 := w2.trans_le (min_le_left _ _)
  have w4 := w2.trans_le (min_le_right _ _)
  have FF := P2248.follows (b := b) (q := q) C.site.fit (C.still.calm.fine a) ht hh hE hS c0 u1 (u2.trans w1) w3 hb b4 b5 (by linarith) b7
  rw [show sideOf (nd (surfaceInput y b.ω) a) k σ - E = e - c₀ by linarith] at FF
  refine ⟨⟨u, w, u1, u2, w1, w3, FF⟩, by linarith, fun u' w' h0 h1 h2 h3 => ?_⟩
  -- a small window around x
  obtain ⟨δ, d0, d1⟩ := exists_between (show 0 < min (min (x - u) (w - x)) (min (e + (x - c₀) - u') (w' - (e + (x - c₀)))) from lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
  simp only [lt_min_iff] at d1
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := d1
  have := hz (x - δ / 2) (x + δ / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [P2178.rim_part] at this
  refine P2078.upper_mono ?_ this
  filter_upwards [FF.sound (δ / 2) (by linarith), hP.eventually_gt_atTop 0] with j k1 k2
  refine iUnion₂_subset fun α ⟨m1, m2, m3⟩ => ?_
  have k3 := k2.le
  obtain ⟨X, X1, X2⟩ := k1 α m1 ((mul_le_mul_of_nonneg_right (by linarith) k3).trans m2) (m3.trans (mul_le_mul_of_nonneg_right (by linarith) k3))
  simp only [P2179.spot, Bool.false_eq_true, ite_false] at X2
  have X2 := abs_le.1 X2
  have g1 := mul_le_mul_of_nonneg_right d3.le k3
  have g2 := mul_le_mul_of_nonneg_right d4.le k3
  exact fun q hq => mem_iUnion₂.2 ⟨(α.1,X), ⟨X1, by dsimp only; nlinarith [X2.1], by dsimp only; nlinarith [X2.2]⟩, hq⟩

theorem Landed.sees {j₀ m : ℕ} {c g : S12.Address} {κ : Fin 2} {τ : ℝ≥0} {I v n : ℕ → ℕ} {x₁ : ℝ} {z : ST1.Sphere} (D : Landed y b j₀ c m κ τ I v g x₁ n z) (hP : Tendsto y.primary.scale atTop atTop) :
    Sees y b.ω g (roof (surfaceInput y b.ω) c) x₁ z := fun u w _ h1 h2 _ => by
  refine D.see _ ?_
  filter_upwards [D.ring, D.num.eventually_const_lt h1, D.num.eventually_lt_const h2, hP.eventually_gt_atTop 0] with j k1 k2 k3 k4
  rw [lt_div_iff₀ k4] at k2
  rw [div_lt_iff₀ k4] at k3
  exact fun q hq => mem_iUnion₂.2 ⟨(v j,n j), ⟨k1, k2.le, k3.le⟩, hq⟩

/-- Numbers which come as near as one likes to a place can be chosen in one sequence. -/
theorem pick {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {A : ℕ → ℕ → Prop} {x : ℝ} (h : ∀ ε > 0, ∀ᶠ j in atTop, ∃ m : ℕ, A j m ∧ |(m : ℝ) - x * P j| ≤ ε * P j) :
    ∃ d : ℕ → ℕ, Tendsto (fun j => (d j : ℝ) / P j) atTop (𝓝 x) ∧ ∀ᶠ j in atTop, A j (d j) := by
  have near : ∀ j, ∃ d, (∃ m, A j m) → A j d ∧ ∀ m, A j m → |(d : ℝ) - x * P j| ≤ |(m : ℝ) - x * P j| + P j / (j + 1) ∨ P j ≤ 0 := fun j => by
    by_cases hA : ∃ m, A j m
    · rcases le_or_gt (P j) 0 with h0 | h0
      · obtain ⟨m, hm⟩ := hA; exact ⟨m, fun _ => ⟨hm, fun _ _ => .inr h0⟩⟩
      · set S := {r : ℝ | ∃ m : ℕ, A j m ∧ r = |(m : ℝ) - x * P j|} with hS
        have hn : S.Nonempty := by obtain ⟨m, hm⟩ := hA; exact ⟨_, m, hm, rfl⟩
        have hb : BddBelow S := ⟨0, by rintro _ ⟨m, -, rfl⟩; exact abs_nonneg _⟩
        obtain ⟨_, ⟨d, d1, rfl⟩, d2⟩ := exists_lt_of_csInf_lt hn (show sInf S < sInf S + P j / (j + 1) from lt_add_of_pos_right _ (by positivity))
        exact ⟨d, fun _ => ⟨d1, fun m hm => .inl (d2.le.trans (add_le_add_left (csInf_le hb ⟨m, hm, rfl⟩) _))⟩⟩
    · exact ⟨0, fun h => absurd h hA⟩
  choose d hd using near
  refine ⟨d, ?_, by filter_upwards [h 1 one_pos] with j ⟨m, h1, _⟩ using (hd j ⟨m, h1⟩).1⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 4) (by linarith), hP.eventually_gt_atTop 0, (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (show (0 : ℝ) < ε / 4 by linarith)] with j ⟨m, h1, h2⟩ h3 h4
  have h5 := ((hd j ⟨m, h1⟩).2 m h1).resolve_right (not_le.2 h3)
  have h6 : P j / (j + 1) ≤ ε / 4 * P j := by
    rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right h4.le h3.le
  rw [Real.dist_eq, show (d j : ℝ) / P j - x = ((d j : ℝ) - x * P j) / P j by field_simp, abs_div, abs_of_pos h3, div_lt_iff₀ h3]
  nlinarith

end CriticalFK.P2260
#print axioms CriticalFK.P2260.Chart.same
#print axioms CriticalFK.P2260.Chart.carried
#print axioms CriticalFK.P2260.Landed.sees
#print axioms CriticalFK.P2260.pick
