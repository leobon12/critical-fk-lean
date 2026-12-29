import CriticalFK.P1877Claims
import CriticalFK.P377Charge
import Mathlib.Analysis.Normed.Module.Connected

/-! P1877: arrivals at the circle of radius 2. A point of a finite net with the smallest distance to p is near an almost optimal
arrival (`select`); a visit of the hole costs `2 lo 0 w` (`visit_cost`); so the two arrivals are far apart (`separated`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1877
open I01 P567 H20

theorem sphere_zone : Metric.sphere (0:ℂ) 2 ⊆ zone := fun w hw => by
  have : ‖w‖ = 2 := by simpa using hw
  exact ⟨by linarith, by linarith⟩

/-- A finite net of the circle. -/
theorem net {h : ℝ} (hh : 0 < h) : ∃ (n : ℕ) (Z : Fin (n+1) → ℂ), (∀ i, ‖Z i‖ = 2) ∧ ∀ w : ℂ, ‖w‖ = 2 → ∃ i, dist w (Z i) ≤ h := by
  obtain ⟨S, hS, hfin, hcov⟩ := (isCompact_sphere (0:ℂ) 2).finite_cover_balls hh
  have hne : S.Nonempty := by
    have h2 : (2:ℂ) ∈ Metric.sphere (0:ℂ) 2 := by simp
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 (hcov h2)
    exact ⟨i, hi⟩
  obtain ⟨n, f, hf⟩ : ∃ (n : ℕ) (f : Fin (n+1) → ℂ), range f = S := by
    have h1 : 0 < hfin.toFinset.card := Finset.card_pos.2 (by simpa using hne)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h1.ne'
    let e := (hfin.toFinset.equivFinOfCardEq hn).symm
    refine ⟨n, fun i => (e i).1, ?_⟩
    ext w
    constructor
    · rintro ⟨i, rfl⟩; exact hfin.mem_toFinset.1 (e i).2
    · intro hw; exact ⟨e.symm ⟨w, hfin.mem_toFinset.2 hw⟩, by simp⟩
  refine ⟨n, f, fun i => by simpa using hS (hf ▸ mem_range_self i), fun w hw => ?_⟩
  obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.1 (hcov (by simpa using hw : w ∈ Metric.sphere (0:ℂ) 2))
  obtain ⟨i, rfl⟩ := hf.symm ▸ hv
  exact ⟨i, (Metric.mem_ball.1 hwv).le⟩

variable {lo hi : ℕ → ℝ} {s : S15.Shell} {w : ℝ} {m : P02.Distance Chart} {V : Set Chart} {p : Chart}

theorem entry_le {z : Chart} (hz : ‖coord s z‖ = 2) : entry s m V p ≤ P02.internalDistance m V p z := iInf₂_le z hz

/-- Close points of the ring are joined in V. -/
theorem join_in (hf : Fits lo hi s w m) (hV : coord s ⁻¹' Metric.ball 0 4 ⊆ V) {n : ℕ} {y z : Chart} (hy : coord s y ∈ zone)
    (hz : dist (coord s y) (coord s z) ≤ hi n) : P02.internalDistance m V y z ≤ ENNReal.ofReal (rad n * w) := by
  refine (internal_mono hV _ _).trans (hf.join hy hz fun v hv => ?_)
  have h1 := Metric.mem_ball.1 hv
  have h2 := hy.2
  have h3 := rad_le n
  rw [mem_ball_zero_iff]
  have := norm_le_norm_add_norm_sub' v (coord s y)
  rw [← dist_eq_norm, dist_comm] at this
  rw [dist_comm] at h1
  linarith

theorem length_ge_dist (hm : P02.IsLocalLengthMetric m) (q : C(unitInterval, Chart)) : m (q 0, q 1) ≤ P02.curveLength m q :=
  P02.distance_le_curveLength_from_start m hm q 1

/-- The first arrival of a path from outside in the closed disk of radius R. -/
theorem first_in (q : C(unitInterval, Chart)) {R : ℝ} (h0 : R < ‖coord s (q 0)‖) (h1 : ∃ t, ‖coord s (q t)‖ ≤ R) :
    ∃ T : unitInterval, ‖coord s (q T)‖ = R ∧ ∀ t < T, R < ‖coord s (q t)‖ := by
  have hc : Continuous fun t => ‖coord s (q t)‖ := ((coord_continuous s).comp q.continuous).norm
  obtain ⟨T, hT, hmin⟩ := (isClosed_le hc continuous_const).isCompact.exists_isLeast h1
  have hlt : ∀ t < T, R < ‖coord s (q t)‖ := fun t ht => by
    by_contra hh
    exact absurd (hmin (not_lt.1 hh)) (not_le.2 ht)
  refine ⟨T, le_antisymm hT ?_, hlt⟩
  by_contra hh
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' (unitInterval.nonneg' (t := T)) hc.continuousOn
    (show R ∈ Icc _ _ from ⟨(not_le.1 hh).le, h0.le⟩)
  have h2 : T ≤ u := hmin (show ‖coord s (q u)‖ ≤ R from hu'.le)
  have h3 : u = T := le_antisymm hu.2 h2
  rw [h3] at hu'
  exact hh hu'.ge

theorem piece_time (q : C(unitInterval, Chart)) {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) (t : unitInterval) :
    ∃ h : a + (b - a) * t.1 ∈ unitInterval, P569.piece q a b t = q ⟨_, h⟩ := by
  have h2 : a + (b - a) * t.1 ∈ Icc a b := by
    have := t.2.1; have := t.2.2; constructor <;> nlinarith [sub_nonneg.2 hab]
  refine ⟨⟨h0.trans h2.1, h2.2.trans h1⟩, ?_⟩
  exact P569.extend_eq q ⟨_, h0.trans h2.1, h2.2.trans h1⟩

theorem piece_zero (q : C(unitInterval, Chart)) {a : unitInterval} {b : ℝ} : P569.piece q a.1 b 0 = q a := by
  have : P569.piece q a.1 b 0 = P02.extendCurve q (a.1 + (b - a.1) * (0:unitInterval).1) := rfl
  rw [this]; simp [P569.extend_eq q a]

theorem piece_one (q : C(unitInterval, Chart)) {a : ℝ} {b : unitInterval} : P569.piece q a b.1 1 = q b := by
  have : P569.piece q a b.1 1 = P02.extendCurve q (a + (b.1 - a) * (1:unitInterval).1) := rfl
  rw [this]; simp [P569.extend_eq q b]

/-- A point of the net with the smallest distance to p is within d of an almost optimal arrival. -/
theorem select (hmod : Moduli lo hi) {d τ : ℝ} (hd : 0 < d) (hτ : 0 < τ) :
    ∃ (n : ℕ) (Z : Fin (n+1) → ℂ), (∀ i, ‖Z i‖ = 2) ∧ ∀ (s : S15.Shell) (w : ℝ) (m : P02.Distance Chart) (V : Set Chart) (p : Chart)
      (z : Fin (n+1) → Chart), 0 < w → P02.IsLocalLengthMetric m → Fits lo hi s w m → coord s ⁻¹' Metric.ball 0 4 ⊆ V →
      2 < ‖coord s p‖ → entry s m V p ≠ ∞ → (∀ i, coord s (z i) = Z i) → ∀ i,
      (∀ k, P02.internalDistance m V p (z i) ≤ P02.internalDistance m V p (z k)) → Hit s m V p (Z i) d (τ * w) := by
  obtain ⟨n₃, h3⟩ := exists_rad hd
  have hl := (hmod n₃).1
  set κ := min τ (lo n₃) / 4 with hκ
  have hκ0 : 0 < κ := by have := lt_min hτ hl; positivity
  have k1 : 4 * κ ≤ τ := by rw [hκ]; linarith [min_le_left τ (lo n₃)]
  have k2 : 4 * κ ≤ lo n₃ := by rw [hκ]; linarith [min_le_right τ (lo n₃)]
  obtain ⟨n₄, h4⟩ := exists_rad hκ0
  obtain ⟨n, Z, hZ, hnet⟩ := net (hmod n₄).2
  refine ⟨n, Z, hZ, fun s w m V p z hw hm hf hV hp hfin hz i hi' => ?_⟩
  have hκw : 0 < κ * w := by positivity
  have ofR (c : ℝ) (hc : 0 < c) : entry s m V p < entry s m V p + ENNReal.ofReal c :=
    ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.2 hc).ne'
  -- the distance to the chosen point
  have h1 : P02.internalDistance m V p (z i) ≤ entry s m V p + ENNReal.ofReal (2 * (κ * w)) := by
    obtain ⟨y, hy, hy'⟩ : ∃ y : Chart, ‖coord s y‖ = 2 ∧ P02.internalDistance m V p y < entry s m V p + ENNReal.ofReal (κ * w) := by
      have h := ofR _ hκw
      conv_lhs at h => unfold entry
      simp only [iInf_lt_iff] at h
      obtain ⟨y, hy, h⟩ := h
      exact ⟨y, hy, h⟩
    obtain ⟨k, hk⟩ := hnet _ hy
    refine (hi' k).trans ((P46.internalDistance_triangle m hm V p y (z k)).trans ?_)
    rw [two_mul, ENNReal.ofReal_add hκw.le hκw.le, ← add_assoc]
    refine add_le_add hy'.le ((join_in hf hV ⟨by linarith, by linarith⟩ (by rw [hz]; exact hk)).trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right h4 hw.le
  obtain ⟨q, q0, q1, qV, ql⟩ := exists_curve (h1.trans_lt (show entry s m V p + ENNReal.ofReal (2 * (κ * w)) <
      entry s m V p + ENNReal.ofReal (3 * (κ * w)) from
    (ENNReal.add_lt_add_iff_left hfin).2 ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))))
  obtain ⟨T, hT, hbefore⟩ := first_in (s := s) q (R := 2) (by rw [q0]; exact hp) ⟨1, by rw [q1, hz, hZ]⟩
  have hsum := P569.pieces_le hm q T.2.1 (le_refl T.1) T.2.2
  have e1 : P569.piece q 0 T.1 1 = q T := piece_one q
  have e0 : P569.piece q 0 T.1 0 = p := by
    have : P569.piece q ((0:unitInterval) : ℝ) T.1 0 = q 0 := piece_zero q
    rw [← q0, ← this]; rfl
  have inV : ∀ t, P569.piece q 0 T.1 t ∈ V := fun t => by
    obtain ⟨h, e⟩ := piece_time q le_rfl T.2.1 T.2.2 t; rw [e]; exact qV _
  refine ⟨P569.piece q 0 T.1, e0, by rw [e1]; exact hT, ?_, inV, fun t ht => ?_, ?_⟩
  · rw [e1]
    by_contra hfar
    have hfar := not_le.1 hfar
    have a1 : ENNReal.ofReal (lo n₃ * w) ≤ m (q T, z i) :=
      (hf n₃ (q T) ⟨by linarith, by linarith⟩ (z i)).1 (by rw [hz]; linarith)
    have a2 : m (q T, z i) ≤ P02.curveLength m (P569.piece q T.1 1) := by
      have h := length_ge_dist hm (P569.piece q T.1 1)
      rw [piece_zero q] at h
      have : P569.piece q T.1 ((1:unitInterval):ℝ) 1 = q 1 := piece_one q
      rw [show P569.piece q T.1 1 1 = q 1 from this, q1] at h
      exact h
    have a3 : entry s m V p ≤ P02.curveLength m (P569.piece q 0 T.1) := by
      have h := internal_le (d := m) _ inV
      rw [e0, e1] at h
      exact (entry_le hT).trans h
    have a4 : entry s m V p + ENNReal.ofReal (lo n₃ * w) < entry s m V p + ENNReal.ofReal (3 * (κ * w)) :=
      (add_le_add a3 (a1.trans a2)).trans_lt (hsum.trans_lt ql)
    have a5 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 ((ENNReal.add_lt_add_iff_left hfin).1 a4)
    nlinarith
  · obtain ⟨h, e⟩ := piece_time q le_rfl T.2.1 T.2.2 t
    rw [e]
    refine hbefore _ ?_
    change (0:ℝ) + (T.1 - 0) * t.1 < T.1
    have hT0 : 0 < T.1 := by
      rcases T.2.1.eq_or_lt with h0 | h0
      · have : T = 0 := Subtype.ext h0.symm
        rw [this, q0] at hT; linarith
      · exact h0
    have : t.1 < 1 := ht
    nlinarith
  · refine (le_self_add.trans hsum).trans (ql.le.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _))
    nlinarith

/-- A shortest path which visits the hole pays twice for the way between circle and hole. -/
theorem visit_cost (hs : 0 < s.radius) (hmod : Moduli lo hi) (hw : 0 < w) (hm : P02.IsLocalLengthMetric m) (hf : Fits lo hi s w m)
    {p₀ p₁ : Chart} (h0 : 2 < ‖coord s p₀‖) (h1 : 2 < ‖coord s p₁‖) {L : ℝ} {γ : C(ℝ, Chart)} (hγ : S18.ArcGeodesic m V p₀ p₁ L γ)
    (hv : ∃ t ∈ Icc 0 L, ‖coord s (γ t)‖ ≤ 3/4) :
    entry s m V p₀ ≠ ∞ ∧ entry s m V p₁ ≠ ∞ ∧
      entry s m V p₀ + entry s m V p₁ + ENNReal.ofReal (2 * lo 0 * w) ≤ P02.internalDistance m V p₀ p₁ := by
  have key := P377.E9_7_geometric_of m V s.center (2 * s.radius) (3/4 * s.radius) (lo 0) w L p₀ p₁ γ hm (by positivity)
    (by linarith) (hmod 0).1 hw (by rw [coord_norm hs]; nlinarith) (by rw [coord_norm hs]; nlinarith) hγ
    (by obtain ⟨t, ht, h⟩ := hv; exact ⟨t, ht, by rw [coord_norm hs]; nlinarith⟩)
    (fun x y hx hy => by
      rw [coord_norm hs] at hx hy
      have hx' : ‖coord s x‖ = 2 := by nlinarith
      have hy' : ‖coord s y‖ ≤ 3/4 := by
        by_contra hc; nlinarith [not_le.1 hc]
      refine le_trans ?_ (P02.distance_le_internalDistance m hm V x y)
      refine (hf 0 x ⟨by linarith, by linarith⟩ y).1 ?_
      have := norm_sub_norm_le (coord s x) (coord s y)
      rw [← dist_eq_norm] at this
      linarith [rad_le 0])
  have e : {z : Chart | dist z.1 s.center = 2 * s.radius} = {z : Chart | ‖coord s z‖ = 2} := by
    ext z
    change dist z.1 s.center = 2 * s.radius ↔ ‖coord s z‖ = 2
    rw [coord_norm hs]
    constructor <;> intro h <;> nlinarith
  obtain ⟨a, b, c, -⟩ := key
  rw [e] at a b c
  exact ⟨a.ne, b.ne, by rw [hγ.2.2.2.2.2.2.2]; exact c⟩

/-- The two arrivals are far apart: otherwise the path could avoid the hole. -/
theorem separated (hm : P02.IsLocalLengthMetric m) (hf : Fits lo hi s w m) (hV : coord s ⁻¹' Metric.ball 0 4 ⊆ V)
    (hw : 0 < w) {d τ : ℝ} {n : ℕ} (hmod : Moduli lo hi) (h1 : 0 < τ) (h2 : 2 * τ + rad n < 2 * lo 0) (h3 : 10 * d ≤ hi n)
    {p : Fin 2 → Chart} {x : Fin 2 → ℂ} (hH : ∀ j, Hit s m V (p j) (x j) d (τ * w)) (hfin : ∀ j, entry s m V (p j) ≠ ∞)
    (hold : entry s m V (p 0) + entry s m V (p 1) + ENNReal.ofReal (2 * lo 0 * w) ≤ P02.internalDistance m V (p 0) (p 1)) :
    8 * d ≤ dist (x 0) (x 1) := by
  by_contra hc
  have hc := not_le.1 hc
  obtain ⟨η₀, a0, a1, a2, a3, -, a5⟩ := hH 0
  obtain ⟨η₁, b0, b1, b2, b3, -, b5⟩ := hH 1
  have hj : P02.internalDistance m V (η₀ 1) (η₁ 1) ≤ ENNReal.ofReal (rad n * w) := by
    refine join_in hf hV ⟨by linarith, by linarith⟩ (le_trans ?_ h3)
    have t1 := dist_triangle4 (coord s (η₀ 1)) (x 0) (x 1) (coord s (η₁ 1))
    have t2 : dist (x 1) (coord s (η₁ 1)) ≤ d := by rw [dist_comm]; exact b2
    linarith
  have l0 : P02.internalDistance m V (p 0) (η₀ 1) ≤ entry s m V (p 0) + ENNReal.ofReal (τ * w) := by
    have h := internal_le (d := m) η₀ a3; rw [a0] at h; exact h.trans a5
  have l1 : P02.internalDistance m V (η₁ 1) (p 1) ≤ entry s m V (p 1) + ENNReal.ofReal (τ * w) := by
    have h := internal_le (d := m) η₁ b3; rw [b0] at h; rw [internal_symm hm]; exact h.trans b5
  have hl := (hmod 0).1
  have rn := rad_pos n
  have h5 : entry s m V (p 0) + entry s m V (p 1) + ENNReal.ofReal (2 * lo 0 * w) ≤
      entry s m V (p 0) + entry s m V (p 1) + ENNReal.ofReal ((2 * τ + rad n) * w) := by
    refine hold.trans ((P46.internalDistance_triangle m hm V _ (η₀ 1) _).trans ((add_le_add l0
      ((P46.internalDistance_triangle m hm V _ (η₁ 1) _).trans (add_le_add hj l1))).trans (le_of_eq ?_)))
    rw [show (2 * τ + rad n) * w = τ * w + (rad n * w + τ * w) by ring, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    ring
  have h6 := (ENNReal.add_le_add_iff_left (ENNReal.add_ne_top.2 ⟨hfin 0, hfin 1⟩)).1 h5
  have h7 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h6
  nlinarith

end CriticalFK.P1877
