import CriticalFK.P191Seam
import CriticalFK.P180Topology
import IGBlueprint.Lib.N36_3Pair
import IGBlueprint.Lib.N33_1FinBase

/-! The closed unit disc and its closed outside on the round sphere: comparison of distances, uniform lifts of
the outside, and the radial extension of a map of the disc which is near the identity on the circle. -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P482
open IGBlueprint.Lib.CurveBorel

theorem dist_coe_le (z w : ℂ) : dist (OnePoint.some z : ST3.Sphere) (OnePoint.some w) ≤ 4 * dist z w := by
  refine (sdist_le_pi_mul (OnePoint.some z) (OnePoint.some w)).trans ?_
  have e : sarg (OnePoint.some z) (OnePoint.some w) =
      ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) := rfl
  have h (u : ℂ) : 1 ≤ Real.sqrt (1 + ‖u‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖u‖])
  have h1 : sarg (OnePoint.some z) (OnePoint.some w) ≤ ‖z - w‖ := by
    rw [e]
    exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (h z) (h w))
  rw [dist_eq_norm]
  exact mul_le_mul Real.pi_lt_four.le h1 (sarg_nonneg _ _) (by norm_num)

theorem dist_le_coe {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    dist z w ≤ dist (OnePoint.some z : ST3.Sphere) (OnePoint.some w) := by
  have h := two_sarg_le_sdist (OnePoint.some z) (OnePoint.some w)
  have e : sarg (OnePoint.some z) (OnePoint.some w) =
      ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) := rfl
  refine le_trans ?_ h
  have k (u : ℂ) (hu : ‖u‖ ≤ 1) : Real.sqrt (1 + ‖u‖ ^ 2) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by nlinarith [norm_nonneg u])
  have hp (u : ℂ) : 0 < Real.sqrt (1 + ‖u‖ ^ 2) := by positivity
  have h2 : Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2) ≤ 2 := by
    calc _ ≤ Real.sqrt 2 * Real.sqrt 2 := mul_le_mul (k z hz) (k w hw) (hp w).le (by positivity)
      _ = 2 := Real.mul_self_sqrt (by norm_num)
  rw [e, dist_eq_norm, mul_div_assoc', le_div_iff₀ (mul_pos (hp z) (hp w))]
  nlinarith [norm_nonneg (z - w)]

/-- The closed outside of the unit circle. -/
def outer : Set ST3.Sphere := {x | ∀ z : ℂ, x = OnePoint.some z → 1 ≤ ‖z‖}

theorem coe_mem_outer {z : ℂ} : (OnePoint.some z : ST3.Sphere) ∈ outer ↔ 1 ≤ ‖z‖ :=
  ⟨fun h => h z rfl, fun h _ e => OnePoint.coe_injective e ▸ h⟩

theorem mem_disc_or_outer (x : ST3.Sphere) :
    (∃ z ∈ closedBall (0 : ℂ) 1, x = OnePoint.some z) ∨ x ∈ outer := by
  cases x using OnePoint.rec with
  | infty => exact Or.inr fun z h => absurd h.symm (OnePoint.coe_ne_infty z)
  | coe z =>
    rcases le_total ‖z‖ 1 with h | h
    · exact Or.inl ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩
    · exact Or.inr (coe_mem_outer.2 h)

/-- The exchange of 0 and infinity. -/
abbrev inv : ST3.Sphere ≃ₜ ST3.Sphere := IGBlueprint.Lib.N36_3.exchangeHomeo

theorem inv_coe {z : ℂ} (hz : z ≠ 0) : inv (OnePoint.some z) = OnePoint.some (-z⁻¹) :=
  IGBlueprint.Lib.N33_1Fin.exchange_pt hz
theorem inv_zero' : inv (OnePoint.some 0) = OnePoint.infty := IGBlueprint.Lib.N33_1Fin.exchange_zero
theorem inv_infty : inv OnePoint.infty = OnePoint.some 0 := IGBlueprint.Lib.N33_1Fin.exchange_pole

theorem inv_disc {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : inv (OnePoint.some z) ∈ outer := by
  rw [mem_closedBall_zero_iff] at hz
  by_cases h0 : z = 0
  · rw [h0, inv_zero']
    exact fun w h => absurd h.symm (OnePoint.coe_ne_infty w)
  · rw [inv_coe h0, coe_mem_outer, norm_neg, norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.2 h0)).2 hz

theorem inv_outer {x : ST3.Sphere} (hx : x ∈ outer) :
    ∃ z ∈ closedBall (0 : ℂ) 1, x = inv (OnePoint.some z) := by
  cases x using OnePoint.rec with
  | infty => exact ⟨0, by simp, inv_zero'.symm⟩
  | coe z =>
    have h := coe_mem_outer.1 hx
    have h0 : z ≠ 0 := fun h0 => by simp [h0] at h; linarith
    refine ⟨-z⁻¹, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_neg, norm_inv]
      exact inv_le_one_of_one_le₀ h
    · rw [inv_coe (neg_ne_zero.2 (inv_ne_zero h0))]
      simp

theorem outer_eq : outer = inv '' (OnePoint.some '' closedBall (0 : ℂ) 1) := by
  ext x
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := inv_outer h
    exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact inv_disc hz

theorem disc_compact : IsCompact (OnePoint.some '' closedBall (0 : ℂ) 1 : Set ST3.Sphere) :=
  (isCompact_closedBall _ _).image OnePoint.continuous_coe

theorem outer_compact : IsCompact outer := outer_eq ▸ disc_compact.image inv.continuous

/-- Uniform lifts of the identity on the outside. -/
theorem outer_lift {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x ∈ outer, ∀ y ∈ outer, dist x y < δ →
    ∃ p : Path x y, ∀ t, p t ∈ outer ∧ dist (p t) x < ε := by
  obtain ⟨a, ha, h1⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous inv.continuous) ε hε
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous inv.symm.continuous) (a / 4) (by linarith)
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  obtain ⟨z, hz, rfl⟩ := inv_outer hx
  obtain ⟨w, hw, rfl⟩ := inv_outer hy
  have h3 := h2 hxy
  rw [inv.symm_apply_apply, inv.symm_apply_apply] at h3
  have h4 := (dist_le_coe (mem_closedBall_zero_iff.1 hz) (mem_closedBall_zero_iff.1 hw)).trans_lt h3
  let q : Path z w := ⟨⟨fun t => AffineMap.lineMap z w (t : ℝ), by fun_prop⟩, by simp, by simp⟩
  have hq (t) : q t ∈ segment ℝ z w := by
    rw [segment_eq_image_lineMap]; exact ⟨t, t.2, rfl⟩
  have hqb (t) : q t ∈ closedBall (0 : ℂ) 1 := (convex_closedBall (0 : ℂ) 1).segment_subset hz hw (hq t)
  refine ⟨q.map (inv.continuous.comp OnePoint.continuous_coe), fun t => ⟨inv_disc (hqb t), h1 ?_⟩⟩
  refine (dist_coe_le _ _).trans_lt ?_
  have h5 : dist (q t) z ≤ dist z w := by
    change dist (AffineMap.lineMap z w (t : ℝ)) z ≤ _
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact mul_le_of_le_one_left dist_nonneg t.2.2
  linarith

/-- A point of the outside which is near the disc is near the circle. -/
theorem outer_near_circle {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ x ∈ outer,
    dist (OnePoint.some w) x < δ → ∃ u ∈ sphere (0 : ℂ) 1, dist (OnePoint.some u) x < ε := by
  let C : Set ST3.Sphere := OnePoint.some '' sphere (0 : ℂ) 1
  let K : Set ST3.Sphere := outer ∩ (thickening ε C)ᶜ
  have hK : IsCompact K := outer_compact.inter_right isOpen_thickening.isClosed_compl
  have hd : Disjoint K (OnePoint.some '' closedBall (0 : ℂ) 1) := by
    rw [disjoint_left]
    rintro _ ⟨h1, h2⟩ ⟨z, hz, rfl⟩
    refine h2 (self_subset_thickening hε C ⟨z, ?_, rfl⟩)
    exact mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hz) (coe_mem_outer.1 h1))
  obtain ⟨δ, hδ, h⟩ := hd.exists_thickenings hK disc_compact.isClosed
  refine ⟨δ, hδ, fun w hw x hx hwx => ?_⟩
  by_contra hcon
  push Not at hcon
  have hxK : x ∈ K := ⟨hx, fun hxt => by
    obtain ⟨_, ⟨u, hu, rfl⟩, h3⟩ := mem_thickening_iff.1 hxt
    rw [dist_comm] at h3
    exact absurd h3 (not_lt.2 (hcon u hu))⟩
  exact disjoint_left.1 h (self_subset_thickening hδ _ hxK)
    (mem_thickening_iff.2 ⟨_, ⟨w, hw, rfl⟩, by rwa [dist_comm]⟩)

/-- Points near the disc are finite, and the plane distance is controlled. -/
theorem plane_near {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ x : ST3.Sphere,
    dist x (OnePoint.some w) < δ → x ≠ OnePoint.infty ∧ dist (P192.planeValue x) w < ε := by
  have hu := disc_compact.uniformContinuousAt_of_continuousAt P192.planeValue
    (fun z hz => P192.planeValue_continuousAt (by
      obtain ⟨t, -, rfl⟩ := hz; exact OnePoint.coe_ne_infty _)) (dist_mem_uniformity hε)
  obtain ⟨a, ha, h1⟩ := Metric.mem_uniformity_dist.1 hu
  have hd : Disjoint ({OnePoint.infty} : Set ST3.Sphere) (OnePoint.some '' closedBall (0 : ℂ) 1) := by
    rw [disjoint_left]
    rintro _ rfl ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  obtain ⟨b, hb, h2⟩ := hd.exists_thickenings isCompact_singleton disc_compact.isClosed
  refine ⟨min a b, lt_min ha hb, fun w hw x hx => ⟨?_, ?_⟩⟩
  · rintro rfl
    exact disjoint_left.1 h2 (self_subset_thickening hb _ rfl)
      (mem_thickening_iff.2 ⟨_, ⟨w, hw, rfl⟩, hx.trans_le (min_le_right _ _)⟩)
  · rw [dist_comm]
    have h3 : dist (OnePoint.some w : ST3.Sphere) x < a := (dist_comm _ _).trans_lt (hx.trans_le (min_le_left _ _))
    exact h1 h3 ⟨w, hw, rfl⟩

/-! The extension of a map of the disc. -/

def extend (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then G z else z + ((max (2 - ‖z‖) 0 : ℝ) : ℂ) * (G (z / (‖z‖ : ℝ)) - z / (‖z‖ : ℝ))

theorem extend_disc {G : ℂ → ℂ} {z : ℂ} (hz : ‖z‖ ≤ 1) : extend G z = G z := ite_eq_left hz

theorem extend_near {G : ℂ → ℂ} {η : ℝ} (h : ∀ u ∈ sphere (0 : ℂ) 1, dist (G u) u ≤ η) {z : ℂ}
    (hz : 1 ≤ ‖z‖) : dist (extend G z) z ≤ η := by
  have h0 : z ≠ 0 := fun h0 => by simp [h0] at hz; linarith
  have hu := InteractingSLE.Foundations.Schoenflies.div_norm_mem_sphere h0
  rcases hz.eq_or_lt with h1 | h1
  · rw [extend_disc h1.ge]; exact h z (mem_sphere_zero_iff_norm.2 h1.symm)
  · rw [extend, ite_eq_right h1.not_ge, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), ← dist_eq_norm]
    calc _ ≤ 1 * η := mul_le_mul (max_le (by linarith) zero_le_one) (h _ hu) dist_nonneg zero_le_one
      _ = η := one_mul η

theorem extend_continuous {G : ℂ → ℂ} (hG : ContinuousOn G (closedBall 0 1)) : Continuous (extend G) := by
  refine continuous_if_le continuous_norm continuous_const (hG.mono fun z hz => mem_closedBall_zero_iff.2 hz) ?_ ?_
  · have h0 (z : ℂ) (hz : z ∈ {z : ℂ | 1 ≤ ‖z‖}) : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by
      have : (1 : ℝ) ≤ ‖z‖ := hz
      exact_mod_cast (by linarith : ‖z‖ ≠ 0)
    have h1 : ContinuousOn (fun z : ℂ => z / ((‖z‖ : ℝ) : ℂ)) {z : ℂ | 1 ≤ ‖z‖} :=
      continuousOn_id.div (by fun_prop) h0
    have h2 : ContinuousOn (fun z : ℂ => G (z / ((‖z‖ : ℝ) : ℂ))) {z : ℂ | 1 ≤ ‖z‖} :=
      hG.comp h1 fun z hz => sphere_subset_closedBall
        (InteractingSLE.Foundations.Schoenflies.div_norm_mem_sphere fun e => h0 z hz (by simp [e]))
    have h3 : Continuous fun z : ℂ => ((max (2 - ‖z‖) 0 : ℝ) : ℂ) := by fun_prop
    exact continuousOn_id.add (h3.continuousOn.mul (h2.sub h1))
  · intro z hz
    simp only [hz, Complex.ofReal_one, div_one]
    norm_num

/-- The extension to the sphere. -/
def outMap (G : ℂ → ℂ) : ST3.Sphere → ST3.Sphere := OnePoint.map (extend G)

theorem outMap_coe (G : ℂ → ℂ) (z : ℂ) : outMap G (OnePoint.some z) = OnePoint.some (extend G z) := rfl

theorem outMap_continuous {G : ℂ → ℂ} (hG : ContinuousOn G (closedBall 0 1)) : Continuous (outMap G) := by
  refine OnePoint.continuous_map (extend_continuous hG) ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  refine tendsto_id.congr' ?_
  have : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, 2 ≤ ‖z‖ := tendsto_norm_cobounded_atTop.eventually_ge_atTop 2
  filter_upwards [this] with z hz
  rw [extend, ite_eq_right (by linarith), max_eq_right (by linarith)]
  simp

theorem outMap_near {G : ℂ → ℂ} {η : ℝ} (hη : 0 ≤ η) (h : ∀ u ∈ sphere (0 : ℂ) 1, dist (G u) u ≤ η)
    {x : ST3.Sphere} (hx : x ∈ outer) : dist (outMap G x) x ≤ 4 * η := by
  cases x using OnePoint.rec with
  | infty => simp [outMap, hη]
  | coe z =>
    rw [outMap_coe]
    exact (dist_coe_le _ _).trans (by linarith [extend_near h (coe_mem_outer.1 hx)])

end CriticalFK.P482
