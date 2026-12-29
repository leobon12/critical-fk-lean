import CriticalFK.P542Volume
import CriticalFK.P541Rings
import CriticalFK.P541Trans
import CriticalFK.P46CoordinateGroup

/-! P1384: rings of all sizes in all Möbius charts, and the countable tests. A bound on rings which depends on the
ratio only passes to the limits of the tests (`Rings.liminf`) and back (`rings_of_lower`); it gives the density budgets
(`budgets_of_rings`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1384
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P542

/-- The pictures under h of the curves through the ring with centre x and radii u r, v r. -/
def rf (h : ST1.Sphere ≃ₜ ST1.Sphere) (x : ℂ) (r u v : ℝ) : Set (Curve ST1.Sphere) :=
  {γ | ∃ p ∈ (RoundRing.mk x r u v).through, ∀ t, γ t = h (pt (p t))}

/-- Every ring, in every Möbius chart, has from some stage on a length bounded below by the ratio only. -/
def Rings (c : ℝ → ℝ) (f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere) : Prop :=
  ∀ χ : ST1.Sphere ≃ₜ ST1.Sphere, ST2.IsMobius χ → ∀ (x : ℂ) (r u v : ℝ), 0 < r → 0 < u → u < v →
    ∀ᶠ j in atTop, ENNReal.ofReal (c (v / u)) ≤ extremalLength roundArea (rf (χ.trans (f j)) x r u v)

/-- Every curve which the test accepts runs through the ring of the chart χ. -/
def Cuts (q k : ℕ) (χ : ST1.Sphere ≃ₜ ST1.Sphere) (x : ℂ) (r u v : ℝ) : Prop :=
  ∀ β : Curve ST1.Sphere, (tests q k).Accepts (S12.curveRead β) →
    ∃ g : C(Time, Time), (Monotone g ∨ Antitone g) ∧ ∃ p ∈ (RoundRing.mk x r u v).through, ∀ t, β (g t) = χ (pt (p t))

/-- The bound which the rings give for a test. -/
def low (c : ℝ → ℝ) (q k : ℕ) : ℝ≥0∞ :=
  ⨆ (a : (ST1.Sphere ≃ₜ ST1.Sphere) × ℂ × ℝ × ℝ × ℝ) (_ : ST2.IsMobius a.1 ∧ 0 < a.2.2.1 ∧ 0 < a.2.2.2.1 ∧
    a.2.2.2.1 < a.2.2.2.2 ∧ Cuts q k a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2), ENNReal.ofReal (c (a.2.2.2.2 / a.2.2.2.1))

/-- A subcrossing: a curve near the inner circle and outside the outer one, in the chart h. -/
theorem sub_of (h : ST1.Sphere ≃ₜ ST1.Sphere) (γ : Curve ST1.Sphere) (a b : Time) {x : ℂ} {r u v : ℝ} (hr : 0 < r)
    (huv : u < v) (ha : h.symm (γ a) ∈ pt '' Metric.ball x (u * r))
    (hb : h.symm (γ b) ∉ pt '' Metric.closedBall x (v * r)) :
    ∃ g : C(Time, Time), (Monotone g ∨ Antitone g) ∧ ∃ p ∈ (RoundRing.mk x r u v).through,
      ∀ t, γ (g t) = h (pt (p t)) := by
  obtain ⟨g, hg, p, hp, he⟩ := crossing_sub ((⟨h.symm, h.symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp γ)
    a b hr huv ha hb
  exact ⟨g, hg, p, hp, fun t => by rw [← he t]; exact (h.apply_symm_apply _).symm⟩

/-- A ring inside another one has a smaller length. -/
theorem rf_mono (h : ST1.Sphere ≃ₜ ST1.Sphere) {x : ℂ} {r u v u' v' : ℝ} (hr : 0 < r) (h1 : u < u') (h2 : u' < v')
    (h3 : v' < v) : extremalLength roundArea (rf h x r u' v') ≤ extremalLength roundArea (rf h x r u v) := by
  refine P30.comparison' roundArea fun γ ⟨p, hp, he⟩ => ?_
  have h0 : dist (p ⟨0, by norm_num⟩) x = u * r := hp.1
  have h1' : dist (p ⟨1, by norm_num⟩) x = v * r := hp.2.1
  obtain ⟨g, hg, p', hp', he'⟩ := sub_of h γ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ hr h2
    ⟨p ⟨0, by norm_num⟩, by rw [Metric.mem_ball, h0]; exact mul_lt_mul_of_pos_right h1 hr,
      by rw [he, h.symm_apply_apply]⟩
    (by
      rintro ⟨w, hw, e⟩
      rw [he, h.symm_apply_apply] at e
      rw [OnePoint.coe_injective e, Metric.mem_closedBall, h1'] at hw
      exact absurd hw (not_le.2 (mul_lt_mul_of_pos_right h3 hr)))
  exact ⟨γ.comp g, ⟨p', hp', he'⟩, g, hg, rfl⟩

theorem rf_le_test {f χ : ST1.Sphere ≃ₜ ST1.Sphere} {q k : ℕ} {x : ℂ} {r u v : ℝ} (h : Cuts q k χ x r u v) :
    extremalLength roundArea (rf (χ.trans f) x r u v) ≤ extremalLength roundArea (testFam f q k) := by
  refine P30.comparison' roundArea fun γ hγ => ?_
  obtain ⟨g, hg, p, hp, he⟩ := h _ hγ
  exact ⟨γ.comp g, ⟨p, hp, fun t => ((f.symm_apply_eq).1 (he t))⟩, g, hg, rfl⟩

/-- From the rings to the tests. -/
theorem Rings.liminf {c : ℝ → ℝ} {f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere} (h : Rings c f) (q k : ℕ) :
    low c q k ≤ liminf (fun j => extremalLength roundArea (testFam (f j) q k)) atTop := by
  refine iSup₂_le fun a ⟨h1, h2, h3, h4, h5⟩ => le_liminf_of_le (by isBoundedDefault) ?_
  exact (h a.1 h1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 h2 h3 h4).mono fun j hj => hj.trans (rf_le_test h5)

/-- A test between a closed ring which avoids infinity and a narrower ring. -/
theorem exists_test' (χ : ST1.Sphere ≃ₜ ST1.Sphere) (x : ℂ) {r u u' v' v : ℝ} (hr : 0 < r) (h1 : u < u')
    (h2 : u' < v') (h3 : v' < v) (hp : ∀ w, u * r ≤ dist w x → dist w x ≤ v * r → χ (pt w) ≠ pole) :
    ∃ q k₀ : ℕ, (∀ k, ∀ p ∈ (RoundRing.mk x r u v).through, ∀ β : Curve ST1.Sphere, (∀ t, β t = χ (pt (p t))) →
      (tests q k).Accepts (S12.curveRead β)) ∧ Cuts q k₀ χ x r u' v' ∧ ∃ R, testSupport q ⊆ Metric.closedBall 0 R := by
  have hcpt : Continuous (pt : ℂ → ST1.Sphere) := P30.isOpenEmbedding_pt.continuous
  have ho : ∀ {U : Set ℂ}, IsOpen U → IsOpen (χ '' (pt '' U) : Set ST1.Sphere) :=
    fun h => χ.isOpenMap _ (P30.isOpenEmbedding_pt.isOpenMap _ h)
  have hc : ∀ {K : Set ℂ}, IsCompact K → IsCompact (χ '' (pt '' K) : Set ST1.Sphere) :=
    fun h => (h.image hcpt).image χ.continuous
  have hr1 := mul_lt_mul_of_pos_right h1 hr
  have hr2 := mul_lt_mul_of_pos_right h2 hr
  have hr3 := mul_lt_mul_of_pos_right h3 hr
  let A : Set ℂ := Metric.closedBall x (v * r) ∩ {w | u * r ≤ dist w x}
  have hA : IsCompact A := (isCompact_closedBall x _).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  obtain ⟨R, hR⟩ : ∃ R : ℝ, χ '' (pt '' A) ⊆ pt '' Metric.ball (0 : ℂ) R := by
    have hu : χ '' (pt '' A) ⊆ ⋃ n : ℕ, (pt '' Metric.ball (0 : ℂ) n : Set ST1.Sphere) := by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have h4 := hp w hw.2 hw.1
      obtain ⟨n, hn⟩ := exists_nat_gt ‖P30.val (χ (pt w))‖
      exact mem_iUnion.2 ⟨n, P30.val (χ (pt w)), by simpa using hn, P30.pt_val h4⟩
    obtain ⟨n, hn⟩ := (hc hA).elim_directed_cover _ (fun n => P30.isOpenEmbedding_pt.isOpenMap _ Metric.isOpen_ball) hu
      (directed_of_isDirected_le fun a b hab => image_mono (Metric.ball_subset_ball (by exact_mod_cast hab)))
    exact ⟨n, hn⟩
  obtain ⟨c₀, k₁, a0, a0'⟩ := P571.exists_code (hc (isCompact_sphere x (u * r)))
    (ho (Metric.isOpen_ball (x := x) (ε := u' * r)))
    (image_mono (image_mono fun w hw => by rw [mem_sphere_iff_norm, ← dist_eq_norm] at hw; rwa [Metric.mem_ball, hw]))
  obtain ⟨c₁, k₂, a1, a1'⟩ := P571.exists_code (hc (isCompact_sphere x (v * r)))
    (ho ((Metric.isClosed_closedBall (x := x) (ε := v' * r)).isOpen_compl))
    (image_mono (image_mono fun w hw => by
      rw [mem_sphere_iff_norm, ← dist_eq_norm] at hw
      rwa [mem_compl_iff, Metric.mem_closedBall, hw, not_le]))
  obtain ⟨c, k₃, a2, a2'⟩ := P571.exists_code (hc hA) (P30.isOpenEmbedding_pt.isOpenMap _ Metric.isOpen_ball) hR
  have hsl : ∀ k : ℕ, (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := fun k => by positivity
  refine ⟨P571.portTest c₀ c₁ c, max k₁ k₂, ?_, ?_, R, ?_⟩
  · intro k p hp β hβ
    have hb := through_bounds (r := ⟨x, r, u, v⟩) (hr1.trans (hr2.trans hr3)).le hp
    refine P571.accepts_of ?_ ?_ fun t => ?_
    · exact P571.region_mono _ (hsl k) (a0 ⟨_, ⟨_, hb.1, rfl⟩, (hβ _).symm⟩)
    · exact P571.region_mono _ (hsl k) (a1 ⟨_, ⟨_, hb.2.1, rfl⟩, (hβ _).symm⟩)
    · exact P571.region_mono _ (hsl k) (a2 ⟨_, ⟨_, ⟨(hb.2.2 t).2, (hb.2.2 t).1⟩, rfl⟩, (hβ _).symm⟩)
  · intro β hβ
    obtain ⟨t₁, t₂, -, ha, hb, -⟩ := P571.of_accepts hβ
    refine sub_of χ β t₁ t₂ hr h2 ?_ ?_
    · obtain ⟨y, hy, e⟩ := a0' _ (le_max_left _ _) ha
      rwa [← e, χ.symm_apply_apply]
    · obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := a1' _ (le_max_right _ _) hb
      rw [← e, χ.symm_apply_apply]
      rintro ⟨w', hw', e'⟩
      exact hw (OnePoint.coe_injective e' ▸ hw')
  · refine (iInter_subset _ k₃).trans ?_
    have hconf : (tests (P571.portTest c₀ c₁ c) k₃).confinement = region c (1 / ((k₃ : ℝ) + 1)) := by
      rw [tests, P571.portTest_code]; rfl
    rw [hconf]
    refine (closure_mono ?_).trans Metric.closure_ball_subset_closedBall
    intro w hw
    obtain ⟨w', hw', he⟩ := a2' k₃ le_rfl hw
    exact OnePoint.coe_injective he ▸ hw'

theorem test_le_rf {f χ : ST1.Sphere ≃ₜ ST1.Sphere} {q k : ℕ} {x : ℂ} {r u v : ℝ}
    (h : ∀ p ∈ (RoundRing.mk x r u v).through, ∀ β : Curve ST1.Sphere, (∀ t, β t = χ (pt (p t))) →
      (tests q k).Accepts (S12.curveRead β)) :
    extremalLength roundArea (testFam f q k) ≤ extremalLength roundArea (rf (χ.trans f) x r u v) := by
  refine P30.comparison' roundArea fun γ ⟨p, hp, he⟩ => ⟨γ, ?_, ContinuousMap.id _, Or.inl monotone_id, rfl⟩
  exact h p hp _ fun t => (f.symm_apply_eq).2 (he t)

/-- The ratio of the narrow ring which remains after two steps. -/
def shrink (q : ℝ) : ℝ := q ^ (1 / 9 : ℝ)

/-- The constant which remains. -/
def half (c : ℝ → ℝ) (q : ℝ) : ℝ := c (shrink q) / 2

theorem half_pos' {c : ℝ → ℝ} (h : ∀ q, 1 < q → 0 < c q) : ∀ q, 1 < q → 0 < half c q := fun q hq => by
  have := h _ (Real.one_lt_rpow hq (show (0 : ℝ) < 1 / 9 by norm_num)); unfold half shrink; linarith

/-- From the tests with bounded support to all rings. A ring which contains the pole of the chart is replaced by one
of two disjoint rings inside. -/
theorem rings_of_lower {c : ℝ → ℝ} (hc : ∀ q, 1 < q → 0 < c q) {f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere}
    (h : ∀ q k, (∃ R, testSupport q ⊆ Metric.closedBall 0 R) → low c q k ≤ lower f q) : Rings (half c) f := by
  intro χ hχ x r u v hr hu huv
  set τ := shrink (v / u) with hτ
  have hq : 1 < v / u := (one_lt_div hu).2 huv
  have hτ1 : 1 < τ := Real.one_lt_rpow hq (by norm_num)
  have hτ0 : 0 < τ := by linarith
  have hτ9 : τ ^ 9 = v / u := by
    rw [hτ, shrink, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hv : u * τ ^ 9 = v := by rw [hτ9]; field_simp
  have hm : ∀ {a b : ℕ}, a < b → u * τ ^ a < u * τ ^ b := fun hab =>
    mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hτ1 hab) hu
  -- one closed ring with exponents i, i + 3 avoids the pole
  obtain ⟨i, hi0, hi1, hp⟩ : ∃ i : ℕ, 0 < i ∧ i + 3 < 9 ∧ ∀ w, u * τ ^ i * r ≤ dist w x → dist w x ≤ u * τ ^ (i + 3) * r →
      χ (pt w) ≠ pole := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w, -, a, e⟩ := hcon 1 (by norm_num) (by norm_num)
    obtain ⟨w', b, -, e'⟩ := hcon 5 (by norm_num) (by norm_num)
    have : w = w' := OnePoint.coe_injective (χ.injective (e.trans e'.symm))
    rw [← this] at b
    have := mul_lt_mul_of_pos_right (hm (show 1 + 3 < 5 by norm_num)) hr
    linarith
  obtain ⟨q, k₀, a1, a2, a3⟩ := exists_test' χ x hr (hm (show i < i + 1 by omega)) (hm (show i + 1 < i + 2 by omega))
    (hm (show i + 2 < i + 3 by omega)) hp
  have hcτ := hc τ hτ1
  have h1 : ENNReal.ofReal (c τ) ≤ low c q k₀ := by
    refine le_iSup₂_of_le (χ, x, r, u * τ ^ (i + 1), u * τ ^ (i + 2)) ⟨hχ, hr, by positivity, hm (by omega), a2⟩ ?_
    refine le_of_eq (congrArg (fun y => ENNReal.ofReal (c y)) ?_)
    change τ = u * τ ^ (i + 2) / (u * τ ^ (i + 1))
    field_simp; ring
  have h2 : ENNReal.ofReal (half c (v / u)) < lower f q :=
    ((ENNReal.ofReal_lt_ofReal_iff hcτ).2 (by unfold half; rw [← hτ]; linarith)).trans_le (h1.trans (h q k₀ a3))
  obtain ⟨k, h3⟩ := lt_iSup_iff.1 h2
  filter_upwards [eventually_lt_of_lt_liminf h3] with j hj
  refine hj.le.trans ((test_le_rf (a1 k)).trans ?_)
  refine rf_mono _ hr ?_ (hm (by omega)) ?_
  · simpa using hm hi0
  · rw [← hv]; exact hm hi1

end CriticalFK.P1384
