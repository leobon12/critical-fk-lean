import CriticalFK.P1438Ring
import CriticalFK.P1438Follow
import CriticalFK.P1438Length
import CriticalFK.P525Plan

/-! P1438: `P525.Gap5`. A short collar is followed by a walk which goes a little more than once around, and a
short transverse walk crosses both ends; the edges of the two walks are the barrier. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1438
open I01

theorem pt_continuous : Continuous (IGBlueprint.pt : ℂ → ST1.Sphere) := OnePoint.continuous_coe

/-- No ball of radius one is the whole sphere. -/
theorem exists_far_point (z : ST1.Sphere) : ∃ y, 1 ≤ ST1.rho z y := by
  have h : ST1.rho (IGBlueprint.pt 0) OnePoint.infty = Real.pi := by
    change 2 * Real.arcsin (1 / Real.sqrt (1 + ‖(0 : ℂ)‖ ^ 2)) = _
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one, div_one,
      Real.arcsin_one]
    ring
  by_contra hc
  push Not at hc
  have h1 : ST1.rho (IGBlueprint.pt 0) OnePoint.infty ≤ ST1.rho z (IGBlueprint.pt 0) + ST1.rho z OnePoint.infty :=
    dist_triangle_left (IGBlueprint.pt 0 : ST1.Sphere) OnePoint.infty z
  linarith [hc (IGBlueprint.pt 0), hc OnePoint.infty, Real.pi_gt_three]

/-- The boundary of an open set with an exterior point has a point near which there are exterior points. -/
theorem exists_accessible {O : Set ST1.Sphere} (hO : O.Nonempty) (ho : IsOpen O) {y : ST1.Sphere}
    (hy : y ∉ closure O) : ∃ x ∈ frontier O, x ∈ closure (closure O)ᶜ := by
  by_contra hno
  push Not at hno
  have hcl : IsClosed (closure O)ᶜ := by
    refine isClosed_of_closure_subset fun w hw hwO => ?_
    by_cases h : w ∈ O
    · obtain ⟨v, h1, h2⟩ := mem_closure_iff.mp hw O ho h
      exact h2 (subset_closure h1)
    · exact hno w ⟨hwO, by rwa [ho.interior_eq]⟩ hw
  have hclopen : IsClopen (closure O)ᶜ := ⟨hcl, isClosed_closure.isOpen_compl⟩
  have := hclopen.eq_univ ⟨y, hy⟩
  obtain ⟨w, hw⟩ := hO
  exact (this ▸ mem_univ w : w ∈ (closure O)ᶜ) (subset_closure hw)

/-- A curve of the sphere which avoids infinity, in the plane. -/
theorem planar {X : Type*} [TopologicalSpace X] {c : X → ST1.Sphere} (hc : Continuous c)
    (h : ∀ u, c u ≠ OnePoint.infty) : ∃ q : X → ℂ, Continuous q ∧ ∀ u, IGBlueprint.pt (q u) = c u := by
  have h' : ∀ u, ∃ w : ℂ, IGBlueprint.pt w = c u := fun u => OnePoint.ne_infty_iff_exists.mp (h u)
  choose q hq using h'
  refine ⟨q, (OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.continuous_iff).mpr ?_, hq⟩
  have : (OnePoint.some ∘ q : X → ST1.Sphere) = c := funext hq
  rw [this]; exact hc

theorem punctured_ne_infty {w : ST1.Sphere} (h : w ∈ ST2.punctured) : w ≠ OnePoint.infty := by
  rintro rfl; exact h ⟨2, rfl⟩

/-- Distance between a compact planar curve and a closed set of the sphere. -/
theorem exists_gap {g : ℝ → ℂ} (hK : IsCompact (range g)) {Z : Set ST1.Sphere} (hZ : IsClosed Z)
    (hd : ∀ t, IGBlueprint.pt (g t) ∉ Z) : ∃ η > 0, ∀ c, IGBlueprint.pt c ∈ Z → ∀ t, η ≤ ‖g t - c‖ := by
  obtain ⟨η, hη, h⟩ := hK.exists_thickening_subset_open (hZ.preimage pt_continuous).isOpen_compl
    (by rintro _ ⟨t, rfl⟩; exact hd t)
  refine ⟨η, hη, fun c hc t => ?_⟩
  by_contra hlt
  refine h (Metric.mem_thickening_iff.mpr ⟨g t, ⟨t, rfl⟩, ?_⟩) hc
  rw [dist_comm, dist_eq_norm]; exact not_le.mp hlt

variable {Ω : Type} [MeasurableSpace Ω]

/-- The collar with a base point near which there are exterior points, as a periodic planar curve. -/
theorem ring_of_collar {O : Set ST1.Sphere} {γ : C(unitInterval, ST1.Sphere)} (hO : IsOpen O)
    (hf : frontier O = range γ) (h01 : γ 0 = γ 1) (hinj : InjOn γ (Iio 1)) (hγ : ∀ t, γ t ≠ OnePoint.infty)
    (t₀ : ℝ) : ∃ g : ℝ → ℂ, Ring g O ∧ ∀ t, IGBlueprint.pt (g t) = turn γ (t + t₀) := by
  obtain ⟨g, hg, hgt⟩ := planar (c := fun t : ℝ => turn γ (t + t₀))
    ((turn_continuous γ.continuous h01).comp (by fun_prop)) (fun t => hγ _)
  refine ⟨g, ⟨hg, fun t => ?_, ?_, hO, ?_⟩, hgt⟩
  · refine OnePoint.coe_injective ((hgt _).trans (Eq.trans ?_ (hgt t).symm))
    change turn γ (t + 1 + t₀) = turn γ (t + t₀)
    have := turn_add_int γ (t + t₀) 1
    rw [← this]; congr 1; push_cast; ring
  · intro s hs t ht hst
    have h1 : turn γ (s + t₀) = turn γ (t + t₀) := by rw [← hgt, ← hgt, hst]
    have h2 : (⟨Int.fract (s + t₀), _⟩ : unitInterval) = ⟨Int.fract (t + t₀), _⟩ :=
      hinj (show (_ : unitInterval) < 1 from Int.fract_lt_one (s + t₀))
        (show (_ : unitInterval) < 1 from Int.fract_lt_one (t + t₀)) h1
    obtain ⟨n, hn⟩ := Int.fract_eq_fract.mp (congrArg Subtype.val h2)
    have h3 : s - t = n := by linarith
    have h4 : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h5 : (-1 : ℝ) < n := by linarith [hs.1, ht.2]
    have h6 : n = 0 := by
      have : n < 1 := by exact_mod_cast h4
      have : -1 < n := by exact_mod_cast h5
      omega
    rw [h6] at h3; push_cast at h3; linarith
  · rw [hf]
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨g (u - t₀), ⟨_, rfl⟩, ?_⟩
      rw [hgt, sub_add_cancel, turn_of_mem h01 u.2]
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      rw [hgt]; exact ⟨_, rfl⟩

/-- The barrier on one outcome. -/
theorem barriers_of {x : SpatialData Ω} {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} {c : ℝ≥0} {ω : Ω}
    {E : Finset ST1.Sphere} (hE : ∀ i, ST2.standardMarks i ∈ E)
    (hm : P525.MetricCollars (ST2.criticalMetric D (x.state ω).1) E)
    (hl : ∀ p ∈ ST2.punctured, ∀ q ∈ ST2.punctured, ST2.internalDistance (ST2.criticalMetric D (x.state ω).1)
      ST2.punctured p q = ENNReal.ofReal (ST2.criticalMetric D (x.state ω).1 (p, q)))
    (hread : P526.ChartRead ξ D (x.state ω)) (hr : P526.ChartsRigid x ξ D c ω) (z : ST1.Sphere) {R : ℝ}
    (hR : 0 < R) (hR1 : R < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∀ᶠ j in atTop, ∃ w : List (S19.FiniteDart (x.index j)),
      P525.Barrier (n := x.index j) (x.finite j ω).1 w z r {y | ST1.rho z y < R} ∧
        (w.length : ℝ) ≤ ε * b (x.index j) := by
  have hd := hm.1
  have hrho : ∀ y, ST1.rho z y = dist y z := fun y => dist_comm z y
  set V : Set ST1.Sphere := {y | ST1.rho z y < R} with hVdef
  have hVball : V = Metric.ball z R := by ext y; change ST1.rho z y < R ↔ dist y z < R; rw [hrho]
  have hV : IsOpen V := hVball ▸ Metric.isOpen_ball
  have hzV : z ∈ V := hVball ▸ Metric.mem_ball_self hR
  have hc0 : (0 : ℝ) ≤ c := c.coe_nonneg
  set ε₁ : ℝ := ε / (20 * (c + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hcε : (c : ℝ) * ε₁ ≤ ε / 20 := by
    rw [hε₁, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨O, γ, hO, hOc, hzO, hOV, hfr, h01, hinj, havoid, hlen, -⟩ := hm.2 z V hV hzV ε₁ hε₁0
  have hγp : ∀ t, γ t ∈ ST2.punctured := fun t => by
    rintro ⟨i, hi⟩; exact havoid t (hi ▸ hE i)
  obtain ⟨y₀, hy₀⟩ := exists_far_point z
  have hy₀O : y₀ ∉ closure O := fun h => by
    have : ST1.rho z y₀ < R := hOV h
    linarith
  obtain ⟨x₀, hx₀f, hx₀⟩ := exists_accessible hOc.nonempty hO hy₀O
  obtain ⟨t₀, rfl⟩ : x₀ ∈ range γ := hfr ▸ hx₀f
  obtain ⟨g, hg, hgt⟩ := ring_of_collar hO hfr h01 hinj (fun t => punctured_ne_infty (hγp t)) t₀
  have hg0 : IGBlueprint.pt (g 0) = γ t₀ := by rw [hgt, zero_add, turn_of_mem h01 t₀.2]
  -- the ball about `z` and the outside of `V` stay away from the collar
  obtain ⟨r', hr', hr'O⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hzO)
  set r : ℝ := min r' (R / 2) with hrdef
  have hr0 : 0 < r := lt_min hr' (by linarith)
  have hrR : r < R := (min_le_right _ _).trans_lt (by linarith)
  set Z : Set ST1.Sphere := Metric.closedBall z r ∪ Vᶜ with hZdef
  have hZ : IsClosed Z := Metric.isClosed_closedBall.union hV.isClosed_compl
  have hballO : Metric.closedBall z r ⊆ O := (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hr'O
  have hgZ : ∀ t, IGBlueprint.pt (g t) ∉ Z := fun t => by
    rintro (h | h)
    · exact hg.off_in (hballO h) t rfl
    · exact hg.off_out (fun h' => h (hOV h')) t rfl
  obtain ⟨η, hη, hηZ⟩ := exists_gap hg.compact hZ hgZ
  set ρ₁ : ℝ := η / 9 with hρ₁
  have hρ₁0 : 0 < ρ₁ := by positivity
  -- the overlap
  obtain ⟨a, ha, ha', hga⟩ : ∃ a > 0, a ≤ 1 / 2 ∧ ∀ t ∈ Icc (-a) a, ‖g t - g 0‖ ≤ ρ₁ := by
    obtain ⟨a, ha, h⟩ := Metric.continuousAt_iff.mp (hg.cont.continuousAt (x := 0)) ρ₁ hρ₁0
    refine ⟨min (a / 2) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _, fun t ht => ?_⟩
    rw [← dist_eq_norm]
    refine (h ?_).le
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.mpr ht).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  -- the rest of the collar is away from the base point
  obtain ⟨κ, hκ, hgκ⟩ : ∃ κ > 0, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), a / 2 ≤ |t| → κ ≤ ‖g t - g 0‖ := by
    have hS : IsCompact (Icc (-(1 / 2) : ℝ) (1 / 2) ∩ {t | a / 2 ≤ |t|}) :=
      isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
    have hne : (Icc (-(1 / 2) : ℝ) (1 / 2) ∩ {t | a / 2 ≤ |t|}).Nonempty :=
      ⟨1 / 2, ⟨by norm_num, le_rfl⟩, by change a / 2 ≤ |1 / 2|; rw [abs_of_pos (by norm_num)]; linarith⟩
    obtain ⟨s, ⟨hs1, hs2⟩, hmin⟩ := hS.exists_isMinOn hne ((hg.cont.sub continuous_const).norm.continuousOn
      (f := fun t => ‖g t - g 0‖))
    refine ⟨‖g s - g 0‖, norm_pos_iff.mpr (sub_ne_zero.mpr fun e => ?_), fun t h1 h2 => hmin ⟨h1, h2⟩⟩
    have hs0 : s ≠ 0 := by
      rintro rfl
      change a / 2 ≤ |0| at hs2
      rw [abs_zero] at hs2; linarith
    rcases lt_or_gt_of_ne hs0 with h | h
    · have := hg.inj (x₁ := s + 1) (x₂ := 0) ⟨by linarith [hs1.1], by linarith⟩ ⟨le_rfl, one_pos⟩
        ((hg.period s).trans e)
      linarith [hs1.1]
    · exact hs0 (hg.inj ⟨h.le, by linarith [hs1.2]⟩ ⟨le_rfl, one_pos⟩ e)
  set ρ : ℝ := min ρ₁ (κ / 2) with hρdef
  have hρ0 : 0 < ρ := lt_min hρ₁0 (by linarith)
  -- the transverse curve
  have hU : IsOpen (IGBlueprint.pt '' Metric.ball (g 0) (ρ / 2) : Set ST1.Sphere) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  obtain ⟨T, hT0, hT1, hTU, hTlen⟩ := short_transverse hd hl hO isClosed_closure.isOpen_compl hU
    (x₀ := γ t₀) ⟨g 0, Metric.mem_ball_self (by linarith), hg0⟩ hx₀f.1 hx₀ hε₁0
  obtain ⟨qT, hqTc, hqT⟩ := planar T.continuous fun t => punctured_ne_infty (hTU t).2
  have hqTb : ∀ v, ‖qT v - g 0‖ < ρ / 2 := fun v => by
    obtain ⟨w, hw, e⟩ := (hTU v).1
    have : w = qT v := OnePoint.coe_injective (e.trans (hqT v).symm)
    rw [← this, ← dist_eq_norm]; exact hw
  have hq0 : IGBlueprint.pt (qT 0) ∈ O := (hqT 0).symm ▸ hT0
  have hq1 : IGBlueprint.pt (qT 1) ∈ (closure O)ᶜ := (hqT 1).symm ▸ hT1
  obtain ⟨η₀, hη₀, hη₀O⟩ := Metric.isOpen_iff.mp (hO.preimage pt_continuous) (qT 0) hq0
  obtain ⟨η₁, hη₁, hη₁O⟩ := Metric.isOpen_iff.mp (isClosed_closure.isOpen_compl.preimage pt_continuous) (qT 1) hq1
  -- points of these two disks are off the collar, so their centres are far from it
  have far0 : ∀ t, η₀ ≤ ‖g t - qT 0‖ := fun t => by
    by_contra h
    exact hg.off_in (hη₀O (show g t ∈ Metric.ball _ _ by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.mp h)) t rfl
  have far1 : ∀ t, η₁ ≤ ‖g t - qT 1‖ := fun t => by
    by_contra h
    exact hg.off_out (hη₁O (show g t ∈ Metric.ball _ _ by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.mp h)) t rfl
  have hq01 : qT 0 ≠ qT 1 := fun e => hq1 (e ▸ subset_closure hq0)
  set δ : ℝ := min (ρ / 2) (min (η₀ / 16) (min (η₁ / 16) (‖qT 0 - qT 1‖ / 2))) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith)
    (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hq01)))))
  have d1 : δ ≤ ρ / 2 := min_le_left _ _
  have d2 : δ ≤ η₀ / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ η₁ / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have d4 : δ ≤ ‖qT 0 - qT 1‖ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have r1 : ρ ≤ ρ₁ := min_le_left _ _
  have r2 : ρ ≤ κ / 2 := min_le_right _ _
  -- the turn with overlap
  have hτ : (0 : ℝ) < 1 + 2 * a := by linarith
  let q : C(unitInterval, ℂ) := ⟨fun u => g (-a + (1 + 2 * a) * u), hg.cont.comp (by fun_prop)⟩
  let cW : C(unitInterval, ST2.Sphere) := ⟨fun u => IGBlueprint.pt (q u), pt_continuous.comp q.continuous⟩
  have hcW : ∀ u : unitInterval, cW u = turn γ ((t₀ - a) + (1 + 2 * a) * u) := fun u => by
    change IGBlueprint.pt (g _) = _
    rw [hgt]; congr 1; ring
  have hcWlen : ST2.curveLength (ST2.criticalMetric D (x.state ω).1) cW ≤ ENNReal.ofReal (4 * ε₁) := by
    refine (turn_length hd γ cW h01 (by linarith [t₀.2.1]) hτ.le (by linarith [t₀.2.2]) hcW).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact mul_le_mul_right hlen.le _
  have hparam : ∀ t ∈ Icc (-a) (1 + a), (t + a) / (1 + 2 * a) ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨div_nonneg (by linarith [ht.1]) hτ.le, (div_le_one hτ).mpr (by linarith [ht.2])⟩
  have hqt : ∀ (t : ℝ) (ht : t ∈ Icc (-a) (1 + a)), q ⟨_, hparam t ht⟩ = g t := fun t ht => by
    change g (-a + (1 + 2 * a) * ((t + a) / (1 + 2 * a))) = g t
    rw [mul_div_cancel₀ _ hτ.ne']; congr 1; ring
  have hWne : ∃ s t, 2 * δ ≤ ‖q s - q t‖ := by
    have m1 : (1 / 2 : ℝ) ∈ Icc (-a) (1 + a) := ⟨by linarith, by linarith⟩
    have m2 : (0 : ℝ) ∈ Icc (-a) (1 + a) := ⟨by linarith, by linarith⟩
    refine ⟨⟨_, hparam _ m1⟩, ⟨_, hparam _ m2⟩, ?_⟩
    rw [hqt _ m1, hqt _ m2]
    have := hgκ (1 / 2) ⟨by norm_num, le_rfl⟩ (by rw [abs_of_pos (by norm_num)]; linarith)
    linarith
  have hε4 : 0 < ε / 4 := by linarith
  refine ⟨r, hr0, hrR, ?_⟩
  filter_upwards [upper_curve hd hread hr cW (fun u => hcW u ▸ hγp _) q (fun _ => rfl) hδ hWne
      (by linarith) hcWlen hε4,
    upper_curve hd hread hr T (fun t => (hTU t).2) ⟨qT, hqTc⟩ hqT hδ ⟨0, 1, by
      change 2 * δ ≤ ‖qT 0 - qT 1‖; linarith⟩ hε₁0.le hTlen hε4] with j hW hS
  obtain ⟨w₁, α, hα, htr₁, hl₁⟩ := hW
  obtain ⟨w₂, S, hS, htr₂, hl₂⟩ := hS
  have hS' : ∀ v, ‖S v - qT v‖ < δ := hS
  have hSb : ∀ v, ‖S v - g 0‖ < ρ := fun v => by
    have := norm_sub_le_norm_sub_add_norm_sub (S v) (qT v) (g 0)
    linarith [hS' v, hqTb v]
  have htr : S19.circuitTrace (n := x.index j) (x.finite j ω).1 (w₁ ++ w₂) =
      IGBlueprint.pt '' (range α ∪ range S) := by
    rw [image_union, ← htr₁, ← htr₂]
    ext y
    simp only [S19.circuitTrace, mem_iUnion, List.mem_append, mem_union, exists_prop]
    constructor
    · rintro ⟨d, h | h, hy⟩
      · exact Or.inl ⟨d, h, hy⟩
      · exact Or.inr ⟨d, h, hy⟩
    · rintro (⟨d, h, hy⟩ | ⟨d, h, hy⟩)
      · exact ⟨d, Or.inl h, hy⟩
      · exact ⟨d, Or.inr h, hy⟩
  have htZ : ∀ y ∈ S19.circuitTrace (n := x.index j) (x.finite j ω).1 (w₁ ++ w₂), y ∉ Z := by
    rw [htr]
    rintro _ ⟨u, hu | hu, rfl⟩ hy
    · obtain ⟨s, rfl⟩ := hu
      have h1 := hηZ _ hy (-a + (1 + 2 * a) * s)
      have h2 : ‖α s - g (-a + (1 + 2 * a) * s)‖ < δ := hα s
      rw [norm_sub_rev] at h2
      linarith
    · obtain ⟨v, rfl⟩ := hu
      have h1 := hηZ _ hy 0
      have h2 := hSb v
      rw [norm_sub_rev] at h2
      linarith
  refine ⟨w₁ ++ w₂, ⟨fun y hy => ?_, ?_, fun p hp0 hp1 => ?_⟩, ?_⟩
  · by_contra h
    exact htZ y hy (Or.inr h)
  · refine disjoint_left.mpr fun y hy hyt => htZ y hyt (Or.inl ?_)
    have : ST1.rho z y < r := hy
    rw [hrho] at this; exact this.le
  · have hp0Z : p 0 ∈ Metric.closedBall z r := by rw [hrho] at hp0; exact hp0.le
    have hsmall : ∀ (v : unitInterval) {θ : ℝ}, (∀ t, θ ≤ ‖g t - qT v‖) → δ ≤ θ / 16 →
        Far g (IGBlueprint.pt (S v)) (8 * δ) := fun v θ h1 h2 c' hc' t => by
      have e : S v = c' := OnePoint.coe_injective hc'
      rw [← e]
      have := norm_sub_le_norm_sub_add_norm_sub (g t) (S v) (qT v)
      linarith [h1 t, hS' v]
    have hfarZ : ∀ y ∈ Z, Far g y (8 * ρ₁) := fun y hy c' hc' t => by
      have := hηZ c' (hc' ▸ hy) t
      linarith
    let α' : ℝ → ℂ := fun t => α (projIcc 0 1 zero_le_one ((t + a) / (1 + 2 * a)))
    obtain ⟨s, hs⟩ := hg.separates (α := α') (α.continuous.comp (continuous_projIcc.comp (by fun_prop))) ha ha'
      hδ.le (fun t ht => by
        change ‖α (projIcc 0 1 zero_le_one ((t + a) / (1 + 2 * a))) - g t‖ ≤ δ
        rw [projIcc_of_mem zero_le_one (hparam t ht), ← hqt t ht]
        exact (hα _).le)
      S hSb (fun t h1 h2 => by linarith [hgκ t h1 h2])
      (hη₀O (by rw [Metric.mem_ball, dist_eq_norm]; linarith [hS' 0]))
      (hη₁O (by rw [Metric.mem_ball, dist_eq_norm]; linarith [hS' 1]))
      (hsmall 0 far0 d2) (hsmall 1 far1 d3) r1 (by linarith) hga p (hballO hp0Z) (fun h => hp1 (hOV h))
      (hfarZ _ (Or.inl hp0Z)) (hfarZ _ (Or.inr hp1))
    refine ⟨s, ?_⟩
    rw [htr]
    refine image_mono (union_subset_union_left _ ?_) hs
    rintro _ ⟨t, -, rfl⟩
    exact ⟨_, rfl⟩
  · have hb := b_pos (x.index j)
    rw [List.length_append]; push_cast
    have : ((c : ℝ) * (4 * ε₁) + ε / 4) + (c * ε₁ + ε / 4) ≤ ε := by linarith
    calc (w₁.length : ℝ) + w₂.length ≤ (c * (4 * ε₁) + ε / 4) * b (x.index j) + (c * ε₁ + ε / 4) * b (x.index j) :=
          add_le_add hl₁ hl₂
      _ = (((c : ℝ) * (4 * ε₁) + ε / 4) + (c * ε₁ + ε / 4)) * b (x.index j) := by ring
      _ ≤ ε * b (x.index j) := mul_le_mul_of_nonneg_right this hb.le

/-- **Gap5 of the plan of P525.** -/
theorem Gap5_of : P525.Gap5 := by
  intro _ hM Ω _ x hx ξ D hD c _ hr hm
  have hR := hM.1 ξ D hD
  filter_upwards [hm, P526.chartsRigid_ae hr, P526.state_ae x hx (P526.chartRead_ae hM ξ D hD),
    P526.state_ae x hx hR.intrinsic, P526.state_ae x hx hR.length] with ω h1 h2 h3 h4 h5 z R hR0 hR1 ε hε
  refine barriers_of (E := (jointExtraction x D c).excluded ω) (fun i => ?_) h1
    (fun p hp q hq => (h5 p hp q hq).symm.trans (h4 p hp q hq).symm) h3 h2 z hR0 hR1 hε
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

end CriticalFK.P1438
