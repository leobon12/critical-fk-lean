import CriticalFK.P2178Defs
import CriticalFK.P2223Defs
import CriticalFK.P2137

/-! P2223, part 1: limits of interfaces of a ring. `Seated`: the numbers of a list of labels follow the bases of a slice of the ring, up to o(scale), forwards or backwards. `Seated.show_eq`: then the part of the list between two lengths
converges to the arc between the corresponding fractions. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2223
open I01 S03 P1823 P2178
open P1867 (RingRun Seen)
open P2067 (Toured ringPath turned)

/-- Sets which come near to B have their limit in that of B. -/
theorem upper_sub {A B : ℕ → Set ST1.Sphere} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ y ∈ A j, ∃ z ∈ B j, dist y z < ε) : spatialUpperLimit A ⊆ spatialUpperLimit B := by
  intro w hw
  refine mem_iInter.2 fun k => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε / 2) (half_pos hε))
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hw (max k N)) (ε / 2) (half_pos hε)
  obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
  obtain ⟨z, hz, h2⟩ := hN j ((le_max_right _ _).trans hj) y hy
  exact ⟨z, mem_iUnion₂.2 ⟨j, (le_max_left _ _).trans hj, hz⟩, by linarith [dist_triangle w y z]⟩

variable {Ω : Type} [MeasurableSpace Ω]

theorem place_dist (d : Bool) (lo hi o o' : ℕ) : |(o : ℝ) - o'| = |place d lo hi o - place d lo hi o'| := by
  unfold place
  cases d
  · rw [← abs_neg]; congr 1; simp
  · congr 1; simp

/-- The numbers of the list F follow the bases of the slice (lo,hi) of the ring R. -/
structure Seated (y : RawSurfaceData Ω) (ω : Ω) (R : ∀ j, RingPanel (ST1.representative (y.primary.finite j ω).2.1.1.1)) (F : ℕ → List (ℕ × ℕ)) (lo hi : ℕ → ℕ) (d : Bool) : Prop where
  sits : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ a ∈ F j, ∃ o : ℕ, |place d (lo j) (hi j) o - a.2| ≤ ε * y.primary.scale j ∧ edge (y.primary.finite j ω) a.1 ⊆ (R j).slice o (o + 1) ∧ (edge (y.primary.finite j ω) a.1).Nonempty
  full : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ n : ℕ, n + lo j < hi j → ∃ a ∈ F j, |(a.2 : ℝ) - n| ≤ ε * y.primary.scale j
  size : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, |((F j).length : ℝ) - (hi j - lo j : ℕ)| ≤ ε * y.primary.scale j
  bases : ∀ᶠ j in atTop, ∀ o < (R j).outer, ((R j).slice o (o + 1)).Nonempty

variable {y : RawSurfaceData Ω} {ω : Ω} {R : ∀ j, RingPanel (ST1.representative (y.primary.finite j ω).2.1.1.1)} {F : ℕ → List (ℕ × ℕ)} {lo hi : ℕ → ℕ} {d : Bool}
  {b : S12.Address} {left : Bool} {ρ c c' φ ψ : ℝ}

/-- Closeness in the unit of the scale, from a limit. -/
theorem near_of {P f : ℕ → ℝ} {l : ℝ} (hP : Tendsto P atTop atTop) (h : Tendsto (fun j => f j / P j) atTop (𝓝 l)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, |f j - l * P j| ≤ ε * P j := by
  filter_upwards [Metric.tendsto_nhds.1 h ε hε, hP.eventually_gt_atTop 0] with j h1 h2
  rw [Real.dist_eq] at h1
  have e : f j - l * P j = (f j / P j - l) * P j := by field_simp
  rw [e, abs_mul, abs_of_pos h2]
  exact mul_le_mul_of_nonneg_right h1.le h2.le

theorem over_scale (H : RingRun y.primary ω b left ρ R) {f : ℕ → ℕ} {u : ℝ} (h : Tendsto (fun j => (f j : ℝ) / (R j).outer) atTop (𝓝 u)) : Tendsto (fun j => (f j : ℝ) / y.primary.scale j) atTop (𝓝 (u * ρ)) := by
  refine (h.mul H.outer).congr' ?_
  filter_upwards [H.outer_top.eventually_gt_atTop 0] with j hj
  field_simp

/-- The interval of fractions which belongs to the lengths φ to ψ of the slice (c,c'). -/
def span (d : Bool) (ρ c c' φ ψ : ℝ) : ℝ × ℝ := if d then (c + φ / ρ, c + ψ / ρ) else (c' - ψ / ρ, c' - φ / ρ)

/-- The two descriptions of a part of the slice: by numbers, and by fractions of the ring. -/
theorem places_ev (H : RingRun y.primary ω b left ρ R) (h1 : Tendsto (fun j => (lo j : ℝ) / (R j).outer) atTop (𝓝 c)) (h2 : Tendsto (fun j => (hi j : ℝ) / (R j).outer) atTop (𝓝 c'))
    (hc : 0 ≤ c) (hc' : c' ≤ 1) (h0 : 0 ≤ φ) (h3 : φ < ψ) (_h4 : ψ < ρ * (c' - c)) {ε : ℝ} (hε : 0 < ε) (e1 : 10 * ε ≤ ψ - φ) (e2 : 10 * ε ≤ ρ * (c' - c) - ψ) :
    ∀ᶠ j in atTop, 0 < y.primary.scale j ∧ 1 ≤ ε * y.primary.scale j ∧ ⌊((R j).outer : ℝ) * (span d ρ c c' φ ψ).1⌋₊ < ⌊((R j).outer : ℝ) * (span d ρ c c' φ ψ).2⌋₊ ∧ ⌊((R j).outer : ℝ) * (span d ρ c c' φ ψ).2⌋₊ ≤ (R j).outer ∧
      ψ * y.primary.scale j + 5 * (ε * y.primary.scale j) ≤ (hi j : ℝ) - lo j ∧ ∀ o : ℕ,
        ((⌊((R j).outer : ℝ) * (span d ρ c c' φ ψ).1⌋₊ : ℝ) ≤ o → (o : ℝ) ≤ ⌊((R j).outer : ℝ) * (span d ρ c c' φ ψ).2⌋₊ →
          φ * y.primary.scale j - 3 * (ε * y.primary.scale j) ≤ place d (lo j) (hi j) o ∧ place d (lo j) (hi j) o ≤ ψ * y.primary.scale j + 3 * (ε * y.primary.scale j)) ∧
        (φ * y.primary.scale j - ε * y.primary.scale j ≤ place d (lo j) (hi j) o → place d (lo j) (hi j) o ≤ ψ * y.primary.scale j + ε * y.primary.scale j →
          (⌊((R j).outer : ℝ) * (span d ρ c c' φ ψ).1⌋₊ : ℝ) - 4 * (ε * y.primary.scale j) ≤ o ∧ (o : ℝ) ≤ ⌊((R j).outer : ℝ) * (span d ρ c c' φ ψ).2⌋₊ + 4 * (ε * y.primary.scale j)) := by
  have hρ := H.pos
  have x1 : φ / ρ < ψ / ρ := by gcongr
  have x0 : 0 ≤ φ / ρ := by positivity
  have x2 : ψ / ρ < c' - c := by rw [div_lt_iff₀ hρ]; linarith
  have r1 : φ / ρ * ρ = φ := div_mul_cancel₀ _ hρ.ne'
  have r2 : ψ / ρ * ρ = ψ := div_mul_cancel₀ _ hρ.ne'
  set u := (span d ρ c c' φ ψ).1 with hu
  set w := (span d ρ c c' φ ψ).2 with hw
  have s : 0 ≤ u ∧ u < w ∧ w ≤ 1 := by
    rw [hu, hw]; unfold span
    cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨s0, s1, s2⟩ := s
  have hP := H.scale
  filter_upwards [near_of hP (over_scale H h1) hε, near_of hP (over_scale H h2) hε, near_of hP H.outer hε, hP.eventually_ge_atTop (1 / ε), hP.eventually_gt_atTop 0] with j k1 k2 k3 k4 k5
  set P := y.primary.scale j
  set O : ℝ := ((R j).outer : ℝ) with hO
  have hO0 : 0 ≤ O := Nat.cast_nonneg _
  have k4 : 1 ≤ ε * P := by rw [div_le_iff₀ hε] at k4; linarith
  set Q := ε * P with hQ
  have fl : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → |(⌊O * a⌋₊ : ℝ) - a * ρ * P| ≤ 2 * Q := fun a a0 a1 => by
    have f1 := Nat.floor_le (mul_nonneg hO0 a0)
    have f2 := Nat.lt_floor_add_one (O * a)
    have f3 : |a * (O - ρ * P)| ≤ Q := by
      rw [abs_mul, abs_of_nonneg a0]
      exact (mul_le_of_le_one_left (abs_nonneg _) a1).trans k3
    have e : a * (O - ρ * P) = O * a - a * ρ * P := by ring
    rw [e, abs_le] at f3
    rw [abs_le]
    constructor <;> linarith [f3.1, f3.2]
  have f1 := abs_le.1 (fl u s0 (s1.le.trans s2))
  have f2 := abs_le.1 (fl w (s0.trans s1.le) s2)
  rw [abs_le] at k1 k2
  have eφ : φ * P = φ / ρ * ρ * P := by rw [r1]
  have eψ : ψ * P = ψ / ρ * ρ * P := by rw [r2]
  have p1 : 10 * Q ≤ ψ * P - φ * P := by rw [hQ]; nlinarith [mul_le_mul_of_nonneg_right e1 k5.le]
  have p2 : 10 * Q ≤ c' * ρ * P - c * ρ * P - ψ * P := by rw [hQ]; nlinarith [mul_le_mul_of_nonneg_right e2 k5.le]
  have uw : (d = true → u * ρ * P = c * ρ * P + φ * P ∧ w * ρ * P = c * ρ * P + ψ * P) ∧ (d = false → u * ρ * P = c' * ρ * P - ψ * P ∧ w * ρ * P = c' * ρ * P - φ * P) := by
    constructor <;> rintro rfl <;> simp only [hu, hw, span, Bool.false_eq_true, ite_false, ite_true] <;> rw [eφ, eψ] <;> constructor <;> ring
  refine ⟨k5, k4, ?_, ?_, by linarith [k1.2, k2.1], fun o => ?_⟩
  · have : (⌊O * u⌋₊ : ℝ) < ⌊O * w⌋₊ := by
      cases d
      · obtain ⟨g1, g2⟩ := uw.2 rfl; linarith [f1.2, f2.1]
      · obtain ⟨g1, g2⟩ := uw.1 rfl; linarith [f1.2, f2.1]
    exact_mod_cast this
  · exact Nat.floor_le_of_le (mul_le_of_le_one_right hO0 s2)
  · cases d
    · obtain ⟨g1, g2⟩ := uw.2 rfl
      simp only [place, Bool.false_eq_true, ite_false]
      refine ⟨fun q1 q2 => ⟨?_, ?_⟩, fun q1 q2 => ⟨?_, ?_⟩⟩ <;> linarith [k2.1, k2.2, f1.1, f1.2, f2.1, f2.2]
    · obtain ⟨g1, g2⟩ := uw.1 rfl
      simp only [place, ite_true]
      refine ⟨fun q1 q2 => ⟨?_, ?_⟩, fun q1 q2 => ⟨?_, ?_⟩⟩ <;> linarith [k1.1, k1.2, f1.1, f1.2, f2.1, f2.2]

/-- **The part of an interface between two lengths converges to the arc between the corresponding fractions.** -/
theorem Seated.show_eq {D : K13.Data} {V : S12.Address → K13.Visit} (S : P1860.Fit y ω) (S' : Seen y.primary ω) (T : Toured (surfaceInput y ω) D V) (H : RingRun y.primary ω b (turned (surfaceInput y ω) b) ρ R)
    (K : Seated y ω R F lo hi d) (h1 : Tendsto (fun j => (lo j : ℝ) / (R j).outer) atTop (𝓝 c)) (h2 : Tendsto (fun j => (hi j : ℝ) / (R j).outer) atTop (𝓝 c')) (hc : 0 ≤ c) (hc' : c' ≤ 1)
    (h0 : 0 ≤ φ) (h3 : φ < ψ) (h4 : ψ < ρ * (c' - c)) :
    Show y ω F φ ψ = ringPath (surfaceInput y ω) D V b '' Icc (span d ρ c c' φ ψ).1 (span d ρ c c' φ ψ).2 := by
  have hρ := H.pos
  have s : 0 ≤ (span d ρ c c' φ ψ).1 ∧ (span d ρ c c' φ ψ).1 < (span d ρ c c' φ ψ).2 ∧ (span d ρ c c' φ ψ).2 ≤ 1 := by
    have x1 : φ / ρ < ψ / ρ := by gcongr
    have x0 : 0 ≤ φ / ρ := by positivity
    have x2 : ψ / ρ < c' - c := by rw [div_lt_iff₀ hρ]; linarith
    unfold span
    cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨s0, s1, s2⟩ := s
  have key := P2137.run_set S S' T H (P2137.floor_end H.outer_top s0) (P2137.floor_end H.outer_top (s0.trans s1.le)) s0 (s1.trans_le s2) s1 (A := fun j => (R j).slice ⌊((R j).outer : ℝ) * (span d ρ c c' φ ψ).1⌋₊ ⌊((R j).outer : ℝ) * (span d ρ c c' φ ψ).2⌋₊) (.of_forall fun _ => rfl)
  rw [min_eq_left s2] at key
  rw [← key]
  -- constants
  have main : ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ 10 * ε ≤ ψ - φ ∧ 10 * ε ≤ ρ * (c' - c) - ψ ∧ ∀ᶠ j in atTop, ∀ o o' : ℕ, |(o : ℝ) - o'| ≤ 8 * (ε * y.primary.scale j) → 1 ≤ ε * y.primary.scale j →
      ∀ z ∈ (R j).slice o (o + 1), ∀ z' ∈ (R j).slice o' (o' + 1), dist (gaugePlacement .marks y ω j z) (gaugePlacement .marks y ω j z') < η := by
    intro η hη
    obtain ⟨δ, hδ, hg⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (gaugeMap .marks (y.sphere ω).1).continuous) η hη
    obtain ⟨t, ht, hm⟩ := H.mesh δ hδ
    refine ⟨min (t / 9) (min ((ψ - φ) / 10) ((ρ * (c' - c) - ψ) / 10)), lt_min (by positivity) (lt_min (by linarith) (by linarith)), ?_, ?_, ?_⟩
    · linarith [(min_le_right (t / 9) (min ((ψ - φ) / 10) ((ρ * (c' - c) - ψ) / 10))).trans (min_le_left _ _)]
    · linarith [(min_le_right (t / 9) (min ((ψ - φ) / 10) ((ρ * (c' - c) - ψ) / 10))).trans (min_le_right _ _)]
    set ε := min (t / 9) (min ((ψ - φ) / 10) ((ρ * (c' - c) - ψ) / 10))
    have hε : ε ≤ t / 9 := min_le_left _ _
    filter_upwards [hm, H.scale.eventually_gt_atTop 0] with j j1 j2 o o' j3 j4 z hz z' hz'
    have j5 : 9 * (ε * y.primary.scale j) ≤ t * y.primary.scale j := by nlinarith [mul_le_mul_of_nonneg_right hε j2.le]
    refine hg (j1 (min o o') (max o o' + 1) ?_ _ (mem_image_of_mem _ (P1480.slice_mono (min_le_left _ _) (by omega) hz)) _ (mem_image_of_mem _ (P1480.slice_mono (min_le_right _ _) (by omega) hz')))
    push_cast
    rcases le_total (o : ℝ) o' with k | k
    · rw [min_eq_left k, max_eq_right k]; rw [abs_of_nonpos (by linarith)] at j3; linarith
    · rw [min_eq_right k, max_eq_left k]; rw [abs_of_nonneg (by linarith)] at j3; linarith
  refine Subset.antisymm (upper_sub fun η hη => ?_) (upper_sub fun η hη => ?_)
  · obtain ⟨ε, hε, e1, e2, hm⟩ := main η hη
    filter_upwards [hm, places_ev (d := d) H h1 h2 hc hc' h0 h3 h4 hε e1 e2, K.sits ε hε, K.bases] with j j1 ⟨p0, p1, p2, p3, p4, p5⟩ j3 j4
    intro w hw
    obtain ⟨a, ⟨a1, a2, a3⟩, z, hz, rfl⟩ := mem_iUnion₂.1 hw
    obtain ⟨o, o1, o2, -⟩ := j3 a a1
    rw [abs_le] at o1
    obtain ⟨q1, q2⟩ := (p5 o).2 (by linarith [o1.1]) (by linarith [o1.2])
    set lo' := ⌊((R j).outer : ℝ) * (span d ρ c c' φ ψ).1⌋₊
    set hi' := ⌊((R j).outer : ℝ) * (span d ρ c c' φ ψ).2⌋₊
    set o' := max lo' (min o (hi' - 1)) with ho'
    have g1 : lo' ≤ o' ∧ o' < hi' ∧ (o' = o ∨ (o' = lo' ∧ o ≤ lo') ∨ (o' + 1 = hi' ∧ hi' ≤ o + 1)) := by omega
    obtain ⟨g1, g2, g3⟩ := g1
    obtain ⟨z', hz'⟩ := j4 o' (by omega)
    refine ⟨_, mem_image_of_mem _ (P1480.slice_mono g1 (Nat.succ_le_of_lt g2) hz'), j1 o o' ?_ p1 z (o2 hz) z' hz'⟩
    rw [abs_le]
    rcases g3 with g3 | ⟨g3, g4⟩ | ⟨g3, g4⟩
    · rw [g3]; constructor <;> linarith
    · have : (o : ℝ) ≤ lo' := by exact_mod_cast g4
      rw [g3]; constructor <;> linarith
    · have : (hi' : ℝ) ≤ o + 1 := by exact_mod_cast g4
      have g3 : (o' : ℝ) + 1 = hi' := by exact_mod_cast g3
      constructor <;> linarith
  · obtain ⟨ε, hε, e1, e2, hm⟩ := main η hη
    filter_upwards [hm, places_ev (d := d) H h1 h2 hc hc' h0 h3 h4 hε e1 e2, K.sits ε hε, K.full ε hε] with j j1 ⟨p0, p1, p2, p3, p4, p5⟩ j3 j4
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨o, o1, o2, hz⟩ := P1480.slice_point hz
    obtain ⟨q1, q2⟩ := (p5 o).1 (by exact_mod_cast o1) (by exact_mod_cast o2.le)
    set P := y.primary.scale j
    set Q := ε * P with hQ
    have g0 : 10 * Q ≤ ψ * P - φ * P := by rw [hQ]; nlinarith [mul_le_mul_of_nonneg_right e1 p0.le]
    have φ0 : 0 ≤ φ * P := mul_nonneg h0 p0.le
    set r := max (φ * P + 2 * Q) (min (place d (lo j) (hi j) o) (ψ * P - 2 * Q)) with hr
    have r1 : φ * P + 2 * Q ≤ r := le_max_left _ _
    have r2 : r ≤ ψ * P - 2 * Q := max_le (by linarith) (min_le_right _ _)
    have r3 : |r - place d (lo j) (hi j) o| ≤ 5 * Q := by
      rw [abs_le, hr]
      rcases le_total (place d (lo j) (hi j) o) (ψ * P - 2 * Q) with k | k
      · rw [min_eq_left k]
        rcases le_total (φ * P + 2 * Q) (place d (lo j) (hi j) o) with k' | k'
        · rw [max_eq_right k']; constructor <;> linarith
        · rw [max_eq_left k']; constructor <;> linarith
      · rw [min_eq_right k, max_eq_right (by linarith)]; constructor <;> linarith
    have n1 := Nat.floor_le (show 0 ≤ r by linarith)
    have n2 := Nat.lt_floor_add_one r
    obtain ⟨a, a1, a2⟩ := j4 ⌊r⌋₊ (by
      have : (⌊r⌋₊ : ℝ) + lo j < hi j := by linarith
      exact_mod_cast this)
    obtain ⟨o', b1, b2, z', hz'⟩ := j3 a a1
    rw [abs_le] at a2 b1 r3
    refine ⟨_, mem_iUnion₂.2 ⟨a, ⟨a1, by linarith [a2.1], by linarith [a2.2]⟩, mem_image_of_mem _ hz'⟩, j1 o o' ?_ p1 z hz z' (b2 hz')⟩
    rw [place_dist d (lo j) (hi j), abs_le]
    constructor <;> linarith [a2.1, a2.2, b1.1, b1.2, r3.1, r3.2]

/-- **The length of an interface.** -/
theorem Seated.reach (H : RingRun y.primary ω b left ρ R) (K : Seated y ω R F lo hi d) (h1 : Tendsto (fun j => (lo j : ℝ) / (R j).outer) atTop (𝓝 c)) (h2 : Tendsto (fun j => (hi j : ℝ) / (R j).outer) atTop (𝓝 c'))
    (h : c < c') : Tendsto (fun j => ((F j).length : ℝ) / y.primary.scale j) atTop (𝓝 (ρ * (c' - c))) := by
  have hP := H.scale
  refine P1311.tendsto_of_close fun ε hε => ?_
  have hpos : 0 < ρ * (c' - c) := mul_pos H.pos (sub_pos.2 h)
  have hε' : 0 < min (ε / 3) (ρ * (c' - c) / 3) := lt_min (by positivity) (by positivity)
  filter_upwards [near_of hP (over_scale H h1) hε', near_of hP (over_scale H h2) hε', K.size _ hε', hP.eventually_gt_atTop 0] with j k1 k2 k3 k4
  set P := y.primary.scale j
  have m1 : min (ε / 3) (ρ * (c' - c) / 3) * P ≤ ε / 3 * P := mul_le_mul_of_nonneg_right (min_le_left _ _) k4.le
  have m2 : min (ε / 3) (ρ * (c' - c) / 3) * P ≤ ρ * (c' - c) / 3 * P := mul_le_mul_of_nonneg_right (min_le_right _ _) k4.le
  have m3 : 0 < ρ * (c' - c) * P := mul_pos hpos k4
  rw [abs_le] at k1 k2 k3
  have hle : lo j ≤ hi j := by
    have : (lo j : ℝ) ≤ hi j := by nlinarith [k1.2, k2.1]
    exact_mod_cast this
  rw [Nat.cast_sub hle] at k3
  have e : ((F j).length : ℝ) / P - ρ * (c' - c) = (((F j).length : ℝ) - ρ * (c' - c) * P) / P := by field_simp
  rw [e, abs_div, abs_of_pos k4, div_le_iff₀ k4, abs_le]
  constructor <;> nlinarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]

end CriticalFK.P2223
#print axioms CriticalFK.P2223.Seated.show_eq
#print axioms CriticalFK.P2223.Seated.reach
