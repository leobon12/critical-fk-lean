import CriticalFK.P591Reading

/-! P2146, part 1 (the sphere only): the union O of rational balls around K. Its radii are chosen after a finite family of closed sets (the large rings): a set of the family which misses O stays away from the closure of O. Every point of O lies in a ball
inside of O which is connected and not small. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P2146
open I01
open IGBlueprint.Lib.CurveBorel (sdist_eq sarg sarg_nonneg sarg_le_one sdist_le_pi)

local notation "Sph" => ST1.Sphere

theorem dist_arc (x y : Sph) : dist x y = 2 * Real.arcsin (sarg x y) := sdist_eq x y

/-- Angles and chords. -/
theorem dist_lt {x y : Sph} {s : ℝ} (hs : 0 < s) (h : s ≤ Real.pi) : dist x y < s ↔ sarg x y < Real.sin (s / 2) := by
  rw [dist_arc, ← Real.arcsin_lt_iff_lt_sin ⟨by linarith [sarg_nonneg x y], sarg_le_one x y⟩ ⟨by linarith [Real.pi_pos], by linarith⟩]
  constructor <;> intro h <;> linarith

/-- A ball which stays away from the point at infinity is connected: it is a convex set in the plane. -/
theorem ball_conn {c : ℂ} {r : ℝ} (hr : 0 < r) (h : r ≤ dist (pt c : Sph) (OnePoint.infty : Sph)) : IsPreconnected (Metric.ball (pt c : Sph) r) := by
  have hc : 0 < 1 + ‖c‖ ^ 2 := by positivity
  have hpi : r ≤ Real.pi := h.trans (sdist_le_pi _ _)
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sin (r / 2) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have h' : s ≤ 1 / Real.sqrt (1 + ‖c‖ ^ 2) := by
    rw [hs]; exact not_lt.1 fun hn => h.not_gt ((dist_lt hr hpi).2 hn)
  have hD : s ^ 2 * (1 + ‖c‖ ^ 2) ≤ 1 := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hc)] at h'
    have := pow_le_pow_left₀ (by positivity) h' 2
    rw [mul_pow, Real.sq_sqrt hc.le] at this
    linarith
  have e : Metric.ball (pt c : Sph) r = pt '' {w : ℂ | ‖w - c‖ ^ 2 < s ^ 2 * (1 + ‖c‖ ^ 2) * (1 + ‖w‖ ^ 2)} := by
    ext y
    induction y using OnePoint.rec with
    | infty =>
      constructor
      · intro hy
        rw [Metric.mem_ball, dist_comm] at hy
        exact absurd hy h.not_gt
      · rintro ⟨w, -, hw⟩; exact absurd hw (OnePoint.coe_ne_infty w)
    | coe w =>
      have hw : 0 < 1 + ‖w‖ ^ 2 := by positivity
      have key : (pt w : Sph) ∈ Metric.ball (pt c : Sph) r ↔ ‖w - c‖ ^ 2 < s ^ 2 * (1 + ‖c‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
        rw [Metric.mem_ball, dist_lt hr hpi, ← hs, show sarg (pt w) (pt c) = ‖w - c‖ / (Real.sqrt (1 + ‖w‖ ^ 2) * Real.sqrt (1 + ‖c‖ ^ 2)) from rfl, div_lt_iff₀ (by positivity),
          ← pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, mul_pow, Real.sq_sqrt hw.le, Real.sq_sqrt hc.le]
        constructor <;> intro h <;> linarith
      constructor
      · intro hy; exact ⟨w, key.1 hy, rfl⟩
      · rintro ⟨w', hw', he⟩
        obtain rfl : w' = w := OnePoint.coe_injective he
        exact key.2 hw'
  rw [e]
  refine (Convex.isPreconnected ?_).image _ OnePoint.continuous_coe.continuousOn
  intro w hw w' hw' a b ha hb hab
  simp only [mem_ofPred_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hw hw' hD ⊢
  obtain rfl : b = 1 - a := by linarith
  set D := s ^ 2 * (1 + (c.re * c.re + c.im * c.im))
  have h1 : 0 ≤ (1 - D) * (a * (1 - a) * ((w.re - w'.re) ^ 2 + (w.im - w'.im) ^ 2)) := by have := sub_nonneg.2 hD; positivity
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hw'
  · have h2 := mul_lt_mul_of_pos_left hw ha
    have h3 := mul_le_mul_of_nonneg_left hw'.le hb
    nlinarith

theorem closure_union (c : RegionCode) : closure (ballUnion (Encodable.encode c)) ⊆ ⋃ v ∈ c, Metric.closedBall (rationalCenter v) (v.2.2 : ℝ) := by
  rw [P591.ballUnion_code]
  refine closure_minimal (iUnion₂_mono fun v hv => ?_) ((List.finite_toSet c).isClosed_biUnion fun v _ => Metric.isClosed_closedBall)
  rw [add_zero]; exact Metric.ball_subset_closedBall

/-- **The union of balls.** -/
theorem exists_balls {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ R : Set (Set Sph), R.Finite → (∀ L ∈ R, IsClosed L) → ∃ n,
    pt '' K ⊆ ballUnion n ∧ closure (ballUnion n) ⊆ pt '' W ∧ (∀ L ∈ R, Disjoint L (ballUnion n) → Disjoint L (closure (ballUnion n))) ∧
    ∀ z ∈ ballUnion n, ∃ S ⊆ ballUnion n, IsPreconnected S ∧ z ∈ S ∧ ∃ p ∈ S, ∃ q ∈ S, r₀ ≤ dist p q := by
  have hC : IsCompact (pt '' K : Set Sph) := hK.image OnePoint.continuous_coe
  have hU : IsOpen (pt '' W : Set Sph) := OnePoint.isOpenEmbedding_coe.isOpenMap W hW
  obtain ⟨δ, hδ, hsub⟩ := hC.exists_cthickening_subset_open hU (image_mono hKW)
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show δ / 4 < δ / 3 by linarith)
  have hr0 : (0 : ℝ) < r := lt_trans (by positivity) hr
  refine ⟨r, hr0, fun R hR hcl => ?_⟩
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun v : {v : ℚ × ℚ // ∃ k ∈ (pt '' K : Set Sph), dist k (rationalCenter (v.1, v.2, 0)) < r} => Metric.ball (rationalCenter (v.1.1, v.1.2, 0)) (r : ℝ)) (fun _ => Metric.isOpen_ball) fun k hk => by
      obtain ⟨v, hv⟩ := P591.center_dense.exists_dist_lt k hr0
      exact mem_iUnion.2 ⟨⟨(v.1, v.2.1), k, hk, hv⟩, hv⟩
  -- the radii
  have hs : ∀ v : ℚ × ℚ, ∃ s : ℚ, (r : ℝ) < s ∧ (s : ℝ) < 2 * r ∧ ∀ L ∈ R, (s : ℝ) ≠ Metric.infDist (rationalCenter (v.1, v.2, 0)) L := fun v => by
    have hinf : (((fun s : ℚ => (s : ℝ)) '' (Ioo r (2 * r))) \ ((fun L => Metric.infDist (rationalCenter (v.1, v.2, 0)) L) '' R)).Nonempty := by
      refine (((Ioo_infinite ?_).image (Rat.cast_injective.injOn)).sdiff (hR.image _)).nonempty
      have : (0 : ℚ) < r := by exact_mod_cast hr0
      linarith
    obtain ⟨_, ⟨s, ⟨s1, s2⟩, rfl⟩, h2⟩ := hinf
    exact ⟨s, by exact_mod_cast s1, by exact_mod_cast s2, fun L hL e => h2 ⟨L, hL, e.symm⟩⟩
  choose s s1 s2 s3 using hs
  let f : {v : ℚ × ℚ // ∃ k ∈ (pt '' K : Set Sph), dist k (rationalCenter (v.1, v.2, 0)) < r} → RationalBall := fun v => (v.1.1, v.1.2, s v.1)
  have big : ∀ v, Metric.closedBall (rationalCenter (f v)) ((f v).2.2 : ℝ) ⊆ pt '' W := fun v y hy => by
    obtain ⟨k, hk, hkv⟩ := v.2
    refine hsub (Metric.mem_cthickening_of_dist_le y k δ _ hk ?_)
    have h1 : dist y (rationalCenter (f v)) ≤ s v.1 := hy
    have h2 : dist (rationalCenter (f v)) k < r := by rw [dist_comm]; exact hkv
    linarith [dist_triangle y (rationalCenter (f v)) k, s2 v.1]
  have mem : ∀ {y : Sph}, y ∈ ballUnion (Encodable.encode (t.toList.map f)) ↔ ∃ v ∈ t, y ∈ Metric.ball (rationalCenter (f v)) ((f v).2.2 : ℝ) := fun {y} => by
    rw [P591.ballUnion_code]
    constructor
    · intro h
      obtain ⟨_, hw, hy⟩ := mem_iUnion₂.1 h
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
      exact ⟨v, Finset.mem_toList.1 hv, by simpa using hy⟩
    · rintro ⟨v, hv, hy⟩
      exact mem_iUnion₂.2 ⟨f v, List.mem_map.2 ⟨v, Finset.mem_toList.2 hv, rfl⟩, by simpa using hy⟩
  have clo : ∀ {y : Sph}, y ∈ closure (ballUnion (Encodable.encode (t.toList.map f))) → ∃ v ∈ t, y ∈ Metric.closedBall (rationalCenter (f v)) ((f v).2.2 : ℝ) := fun {y} hy => by
    obtain ⟨_, hw, hy⟩ := mem_iUnion₂.1 (closure_union _ hy)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    exact ⟨v, Finset.mem_toList.1 hv, hy⟩
  refine ⟨Encodable.encode (t.toList.map f), fun k hk => ?_, fun y hy => ?_, fun L hL hd => disjoint_left.2 fun y hy hy' => ?_, fun z hz => ?_⟩
  · obtain ⟨v, hv, h⟩ := mem_iUnion₂.1 (ht hk)
    exact mem.2 ⟨v, hv, lt_trans (show dist k (rationalCenter (v.1.1, v.1.2, 0)) < r from h) (s1 v.1)⟩
  · obtain ⟨v, -, h⟩ := clo hy; exact big v h
  · obtain ⟨v, hv, h⟩ := clo hy'
    have h1 : Metric.infDist (rationalCenter (f v)) L ≤ s v.1 := (Metric.infDist_le_dist_of_mem hy).trans (by rw [dist_comm]; exact h)
    obtain ⟨y', h2, h3⟩ := (Metric.infDist_lt_iff ⟨y, hy⟩).1 (h1.lt_of_ne fun e => s3 v.1 L hL e.symm)
    exact disjoint_left.1 hd h2 (mem.2 ⟨v, hv, by rw [Metric.mem_ball, dist_comm]; exact h3⟩)
  · obtain ⟨v, hv, h⟩ := mem.1 hz
    have hsv : (0 : ℝ) < s v.1 := hr0.trans (s1 v.1)
    have hinf : (s v.1 : ℝ) < dist (rationalCenter (f v)) (OnePoint.infty : Sph) := by
      by_contra hn
      obtain ⟨w, -, hw⟩ := big v (show (OnePoint.infty : Sph) ∈ Metric.closedBall (rationalCenter (f v)) (s v.1 : ℝ) by rw [Metric.mem_closedBall, dist_comm]; exact not_lt.1 hn)
      exact OnePoint.coe_ne_infty w hw
    refine ⟨Metric.ball (rationalCenter (f v)) ((f v).2.2 : ℝ), fun y hy => mem.2 ⟨v, hv, hy⟩, ball_conn hsv hinf.le, h, rationalCenter (f v), Metric.mem_ball_self hsv, ?_⟩
    obtain ⟨q, hq⟩ : (r : ℝ) ∈ range fun q : Sph => dist (rationalCenter (f v)) q :=
      mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨rationalCenter (f v), by simpa using hr0.le⟩ ⟨OnePoint.infty, ((s1 v.1).trans hinf).le⟩
    exact ⟨q, by rw [Metric.mem_ball, dist_comm]; exact hq.trans_lt (s1 v.1), hq.ge⟩

end CriticalFK.P2146
