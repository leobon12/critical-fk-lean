import CriticalFK.P541Plan
import CriticalFK.P542Repair

/-! P1440: `P541.Gap1`, the budgets of the exact charts on compact sets of the plane (pp. 147--148). Every crossing of
the ring (x, r, 2r) meets a circle of radius 1.4 r, 1.5 r or 1.6 r which keeps the distance r/40 from 0 and from 1, and there it
crosses one of finitely many rings (z, r/250, 2r/250) which are allowed in `C8_4b`; their number is fixed. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1440
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P542

/-- One of three radii keeps its distance from two given numbers. -/
theorem exists_radius (r a b : ℝ) (hr : 0 < r) : ∃ ρ, 7 / 5 * r ≤ ρ ∧ ρ ≤ 8 / 5 * r ∧
    r / 40 ≤ |ρ - a| ∧ r / 40 ≤ |ρ - b| := by
  by_contra hcon
  push Not at hcon
  have h : ∀ ρ, 7 / 5 * r ≤ ρ → ρ ≤ 8 / 5 * r → |ρ - a| < r / 40 ∨ |ρ - b| < r / 40 := fun ρ h1 h2 => by
    by_cases h3 : r / 40 ≤ |ρ - a|
    · exact Or.inr (hcon ρ h1 h2 h3)
    · exact Or.inl (not_le.1 h3)
  have h1 := h (7 / 5 * r) le_rfl (by linarith)
  have h2 := h (3 / 2 * r) (by linarith) (by linarith)
  have h3 := h (8 / 5 * r) (by linarith) le_rfl
  simp only [abs_lt] at h1 h2 h3
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- A crossing of (x, r, 2r) crosses a small allowed ring whose centre is x + r v, v in a fixed finite net. -/
theorem small_ring {t : Set ℂ} (ht : Metric.closedBall (0 : ℂ) 2 ⊆ ⋃ v ∈ t, Metric.ball v (1 / 250))
    {f : ST1.Sphere ≃ₜ ST1.Sphere} {R : ℝ} {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hR : Metric.closedBall x (2 * r) ⊆ Metric.ball 0 R) {γ : Curve ST1.Sphere} {p : Curve ℂ}
    (h0 : dist (p ⟨0, by norm_num⟩) x = r) (h1 : dist (p ⟨1, by norm_num⟩) x = 2 * r)
    (he : ∀ u, γ u = f (pt (p u))) :
    ∃ v ∈ t, Allowed R (x + r * v) (r / 250) ∧ ∃ g : C(Time, Time), (Monotone g ∨ Antitone g) ∧
      γ.comp g ∈ ringFam f R ⟨x + r * v, r / 250, 1, 2⟩ := by
  obtain ⟨ρ, hρ1, hρ2, ha, hb⟩ := exists_radius r (dist 0 x) (dist 1 x) hr
  obtain ⟨u, hu⟩ : ∃ u : Time, dist (p u) x = ρ := by
    have hc : Continuous fun u : Time => dist (p u) x := p.continuous.dist continuous_const
    exact mem_range_of_exists_le_of_exists_ge hc ⟨⟨0, by norm_num⟩, by rw [h0]; linarith⟩
      ⟨⟨1, by norm_num⟩, by rw [h1]; linarith⟩
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hq : (p u - x) / r ∈ Metric.closedBall (0 : ℂ) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      ← dist_eq_norm, hu, div_le_iff₀ hr]
    linarith
  obtain ⟨v, hvt, hv⟩ := mem_iUnion₂.1 (ht hq)
  set z : ℂ := x + r * v with hz
  have hd : dist (p u) z < r / 250 := by
    have e : p u - z = r * ((p u - x) / r - v) := by rw [hz]; field_simp; ring
    rw [Metric.mem_ball, dist_eq_norm] at hv
    rw [dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    calc r * _ < r * (1 / 250) := mul_lt_mul_of_pos_left hv hr
      _ = _ := by ring
  have hs : 0 < r / 250 := by positivity
  have hnear : ∀ y ∈ Metric.closedBall z (4 * (r / 250)), dist y (p u) < r / 40 := fun y hy => by
    have := dist_triangle_right y (p u) z
    rw [Metric.mem_closedBall] at hy
    linarith
  have hoff : ∀ y : ℂ, r / 40 ≤ |ρ - dist y x| → y ∉ Metric.closedBall z (4 * (r / 250)) := fun y hy hyz => by
    have h2 := abs_dist_sub_le (p u) y x
    rw [hu, dist_comm (p u) y] at h2
    linarith [hnear y hyz]
  have hall : Allowed R z (r / 250) := by
    refine ⟨hs, fun y hy => hR ?_, hoff 0 ha, hoff 1 hb⟩
    have h2 := dist_triangle y (p u) x
    rw [Metric.mem_closedBall]
    linarith [hnear y hy]
  have hβ : ∀ w, f.symm (γ w) = pt (p w) := fun w => by rw [he, f.symm_apply_apply]
  let β : Curve ST1.Sphere := (⟨f.symm, f.symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp γ
  obtain ⟨g, hg, q, hqr, hge⟩ := crossing_sub β u ⟨0, by norm_num⟩ (z := z) (u := 1) (v := 2) hs one_lt_two
    ⟨p u, by simpa using hd, (hβ u).symm⟩ (by
      rintro ⟨y, hy, hye⟩
      have e : y = p ⟨0, by norm_num⟩ := OnePoint.coe_injective (hye.trans (hβ _))
      rw [Metric.mem_closedBall, e] at hy
      have h2 := dist_triangle (p u) (p ⟨0, by norm_num⟩) x
      have h3 := dist_triangle_right (p u) (p ⟨0, by norm_num⟩) z
      rw [hu, h0] at h2
      linarith)
  refine ⟨v, hvt, hall, g, hg, ringFam_of (by change 1 * (r / 250) ≤ 2 * (r / 250); linarith) ?_ hqr hge⟩
  exact (Metric.closedBall_subset_closedBall (by change 2 * (r / 250) ≤ _; linarith)).trans hall.2.1

theorem empty_EL (c : ℝ≥0∞) : c ≤ extremalLength (X := ST1.Sphere) roundArea ∅ := by
  have : P571.mod (X := ST1.Sphere) roundArea ∅ = 0 :=
    le_antisymm ((P571.mod_le (ρ := fun _ => 0) measurable_const (by simp)).trans (by simp)) bot_le
  rw [P571.extremalLength_eq P30.exists_density_round, this]; simp

/-- Both budgets for one sample from the rings of `C8_4b` in all balls. -/
theorem planeBudgets_of_rings {f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere}
    (h : ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ z s, Allowed n z s →
      ∀ᶠ j in atTop, ENNReal.ofReal c ≤ extremalLength roundArea (ringFam (f j) n ⟨z, s, 1, 2⟩)) :
    P541.PlaneBudgets f := by
  classical
  have hEL : ∀ j Γ, S16.imageEL (f j) Γ = extremalLength (X := ST2.Sphere) roundArea (S16.mappedFamily (f j) Γ) :=
    fun j Γ => P703.EL_metric _ _
  refine ⟨fun δ hδ => ?_, fun K hK => ?_⟩
  · obtain ⟨c, hc, h1⟩ := advance_of_rings h hδ
    refine ⟨ENNReal.ofReal c, by simpa using hc, h1.mono fun j hj => hj.trans ?_⟩
    rw [hEL]
    refine P30.comparison' (X := ST2.Sphere) roundArea ?_
    rintro _ ⟨γ, ⟨a, b, hab⟩, rfl⟩
    refine ⟨_, ⟨a, b, ?_⟩, ContinuousMap.id _, Or.inl monotone_id, rfl⟩
    change δ ≤ dist ((f j).symm (f j (γ a))) ((f j).symm (f j (γ b)))
    rw [(f j).symm_apply_apply, (f j).symm_apply_apply]
    exact le_trans hab (IGBlueprint.Lib.CurveBorel.dist_le_sdist _ _)
  · obtain ⟨M, hM⟩ := hK.isBounded.subset_ball 0
    obtain ⟨n, hn⟩ := exists_nat_ge M
    obtain ⟨c, hc, hring⟩ := h n
    obtain ⟨t, -, htf, ht⟩ := (isCompact_closedBall (0 : ℂ) 2).finite_cover_balls (e := 1 / 250) (by norm_num)
    let F := htf.toFinset
    have hF : F.Nonempty := by
      obtain ⟨v, hv, -⟩ := mem_iUnion₂.1 (ht (Metric.mem_closedBall_self (by norm_num)))
      exact ⟨v, htf.mem_toFinset.2 hv⟩
    have hcard : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
    refine ⟨ENNReal.ofReal (c / F.card), by simpa using div_pos hc hcard, fun x r hr hx => ?_⟩
    let Γ : ℕ → ℂ → Set (Curve ST1.Sphere) := fun j v =>
      if Allowed n (x + r * v) (r / 250) then ringFam (f j) n ⟨x + r * v, r / 250, 1, 2⟩ else ∅
    have h1 : ∀ᶠ j in atTop, ∀ v ∈ F, ENNReal.ofReal c ≤ extremalLength roundArea (Γ j v) := by
      refine (Filter.eventually_all_finset F).2 fun v _ => ?_
      by_cases hv : Allowed n (x + r * v) (r / 250)
      · simpa only [Γ, ite_eq_left hv] using hring _ _ hv
      · exact Eventually.of_forall fun j => by simpa only [Γ, ite_eq_right hv] using empty_EL _
    filter_upwards [h1] with j hj
    refine (extremalLength_biUnion P30.exists_density_round F hF _ hc hj).trans ?_
    rw [hEL]
    refine P30.comparison' (X := ST2.Sphere) roundArea ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have hγ' : γ ∈ crossingFamily (X := ST2.Sphere) (pt '' {z | r < dist z x ∧ dist z x < 2 * r})
      (pt '' Metric.sphere x r) (pt '' Metric.sphere x (2 * r)) := hγ
    rw [P541.crossing_lift] at hγ'
    obtain ⟨p, ⟨h0, h2, -⟩, rfl⟩ := hγ'
    obtain ⟨v, hv, hall, g, hg, hm⟩ := small_ring (f := f j) ht hr
      (hx.trans (hM.trans (Metric.ball_subset_ball hn))) h0 h2
      (γ := (⟨f j, (f j).continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp
        ((⟨pt, P30.isOpenEmbedding_pt.continuous⟩ : C(ℂ, ST1.Sphere)).comp p)) fun u => rfl
    refine ⟨_, mem_iUnion₂.2 ⟨v, htf.mem_toFinset.2 hv, ?_⟩, g, hg, rfl⟩
    simp only [Γ, ite_eq_left hall]
    exact hm

/-- **Gap1 of P541.** -/
theorem Gap1_of : P541.Gap1 := by
  intro hv Ω _ x T hT hx
  have h1 : ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂x.law, ∀ z s, Allowed n z s →
      ∀ᶠ j in atTop, ENNReal.ofReal c ≤ extremalLength roundArea (ringFam (x.coordinate ω j) n ⟨z, s, 1, 2⟩) := by
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · refine ⟨1, one_pos, Eventually.of_forall fun ω z s hz => ?_⟩
      have := hz.2.1 (Metric.mem_closedBall_self (by linarith [hz.1]))
      simp at this
    · exact (c84b_iff (P := x.law) (F := x.coordinate) _).1 (hv Ω x T hT hx n (by exact_mod_cast hn)).2
  choose c hc h1 using h1
  filter_upwards [ae_all_iff.2 h1] with ω hω
  exact planeBudgets_of_rings fun n => ⟨c n, hc n, hω n⟩

end CriticalFK.P1440

#print axioms CriticalFK.P1440.Gap1_of
