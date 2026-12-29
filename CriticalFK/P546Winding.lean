import CriticalFK.P546Reads
import CriticalFK.S17DefsBudgets
import Mathlib.Analysis.Normed.Module.Connected

/-! P546: a path which stays in a band around z is a winding passage of a test (closed, and it separates a region in the
hole from a region outside) exactly if it surrounds the hole as in `S17.Surrounds`. This is the source of `Gap7`. -/
noncomputable section
open Set Topology
open IGBlueprint (pt Window)
namespace CriticalFK.P546

theorem pt_continuous : Continuous (pt : ℂ → OnePoint ℂ) := OnePoint.continuous_coe

theorem plane_outside_connected (z : ℂ) {R : ℝ} (hR : 0 ≤ R) : IsConnected ((Metric.closedBall z R)ᶜ : Set ℂ) := by
  have h1 : IsConnected (Metric.sphere (0 : ℂ) 1 ×ˢ Ioi R) :=
    (isConnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) 0 zero_le_one).prod isConnected_Ioi
  convert h1.image (fun x : ℂ × ℝ => z + (x.2 : ℂ) * x.1) (by fun_prop) using 1
  ext w
  simp only [mem_compl_iff, Metric.mem_closedBall, not_le, mem_image, mem_prod, mem_sphere_zero_iff_norm, mem_Ioi,
    Prod.exists, dist_eq_norm]
  constructor
  · intro h
    have h0 : 0 < ‖w - z‖ := hR.trans_lt h
    refine ⟨(w - z) / ‖w - z‖, ‖w - z‖, ⟨by simp [h0.ne'], h⟩, ?_⟩
    have : ((‖w - z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp
    ring
  · rintro ⟨u, ρ, ⟨hu, hρ⟩, rfl⟩
    simpa [hu, abs_of_pos (hR.trans_lt hρ)] using hρ

/-- The sphere without a closed disk is path connected. -/
theorem outside_connected (z : ℂ) {R : ℝ} (hR : 0 ≤ R) : IsPathConnected ((pt '' Metric.closedBall z R)ᶜ : Set (OnePoint ℂ)) := by
  have hK : IsCompact (Metric.closedBall z R) := isCompact_closedBall z R
  have ho : IsOpen ((pt '' Metric.closedBall z R)ᶜ : Set (OnePoint ℂ)) := (hK.image pt_continuous).isClosed.isOpen_compl
  rw [← ho.isConnected_iff_isPathConnected]
  have h1 := plane_outside_connected z hR
  refine (h1.image pt pt_continuous.continuousOn).subset_closure ?_ fun w hw => ?_
  · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact hx (OnePoint.coe_injective he ▸ hy)
  · have hd : Dense (range (pt : ℂ → OnePoint ℂ)) := OnePoint.denseRange_coe
    refine mem_closure_iff.2 fun V hV hwV => ?_
    obtain ⟨_, ⟨hx1, hx2⟩, x, rfl⟩ := hd.inter_open_nonempty _ (hV.inter ho) ⟨w, hwV, hw⟩
    exact ⟨pt x, hx1, x, fun hx => hx2 ⟨x, hx, rfl⟩, rfl⟩

/-- From the test to the circuit. -/
theorem surrounds_of_encloses {O : Window} {γ : C(unitInterval, O)} {p : ℝ → OnePoint ℂ} {z : ℂ} {r R : ℝ}
    (hp : ∀ t : unitInterval, p t = pt (γ t)) (hr : 0 < r) (hrR : r < R)
    (hb : ∀ t, r < dist (γ t).1 z ∧ dist (γ t).1 z < R) {A B : Set (OnePoint ℂ)} (hA : A ⊆ pt '' Metric.ball z r)
    (hB : Disjoint B (pt '' Metric.closedBall z R)) (h : S12.Encloses p A B) : S17.Surrounds γ z r R := by
  obtain ⟨h0, a, ha, b, hb', h1⟩ := h
  have e0 := hp 0
  have e1 := hp 1
  rw [Icc.coe_zero] at e0
  rw [Icc.coe_one] at e1
  refine ⟨Subtype.ext (OnePoint.coe_injective (e0.symm.trans (h0.trans e1))), hr, hrR, hb, fun c hc0 hc1 => ?_⟩
  rw [separates_iff] at h1
  by_contra hc
  push Not at hc
  refine h1 ?_
  have hK : ∀ {x : ℂ}, (∀ t, x ≠ (γ t).1) → pt x ∈ (p '' Icc 0 1)ᶜ := by
    rintro x hx ⟨t, ht, he⟩
    exact hx ⟨t, ht⟩ (OnePoint.coe_injective (he.symm.trans (hp ⟨t, ht⟩)))
  obtain ⟨a, ha', rfl⟩ := hA ha
  have j1 : JoinedIn (p '' Icc 0 1)ᶜ (pt a) (pt (c 0)) :=
    ((((convex_ball z r).isPathConnected ⟨a, ha'⟩).image pt_continuous).joinedIn _ ⟨a, ha', rfl⟩ _ ⟨c 0, hc0, rfl⟩).mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact hK fun t ht => absurd (Metric.mem_ball.1 hx) (ht ▸ (hb t).1.not_gt))
  have j2 : JoinedIn (p '' Icc 0 1)ᶜ (pt (c 0)) (pt (c 1)) :=
    ⟨⟨⟨fun s => pt (c s), pt_continuous.comp c.continuous⟩, rfl, rfl⟩, fun s => hK fun t => hc s t⟩
  have j3 : JoinedIn (p '' Icc 0 1)ᶜ (pt (c 1)) b := by
    refine ((outside_connected z (hr.trans hrR).le).joinedIn _ ?_ _ fun hb => disjoint_left.1 hB hb' hb).mono ?_
    · rintro ⟨x, hx, he⟩
      rw [OnePoint.coe_injective he] at hx
      exact absurd (Metric.mem_closedBall.1 hx) (not_le.2 hc1)
    · rintro w hw ⟨t, ht, rfl⟩
      exact hw ⟨_, Metric.mem_closedBall.2 (hb ⟨t, ht⟩).2.le, (hp ⟨t, ht⟩).symm⟩
  exact (j1.trans j2).trans j3

/-- From the circuit to the test. -/
theorem encloses_of_surrounds {O : Window} {γ : C(unitInterval, O)} {p : ℝ → OnePoint ℂ} {z : ℂ} {r R : ℝ}
    (hp : ∀ t : unitInterval, p t = pt (γ t)) (h : S17.Surrounds γ z r R) {A B : Set (OnePoint ℂ)} {a b : ℂ}
    (ha : dist a z < r) (hb : R < dist b z) (haA : pt a ∈ A) (hbB : pt b ∈ B) : S12.Encloses p A B := by
  obtain ⟨h0, hr, hrR, hband, h1⟩ := h
  have e0 := hp 0
  have e1 := hp 1
  rw [Icc.coe_zero] at e0
  rw [Icc.coe_one] at e1
  refine ⟨by rw [e0, e1, h0], pt a, haA, pt b, hbB, fun c c0 c1 => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨R', hR1, hR2⟩ := exists_between hb
  -- the last time before the curve leaves the open disk of radius R'
  let U : Set (OnePoint ℂ) := pt '' Metric.ball z R'
  have hU : IsOpen U := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  let F : Set unitInterval := {s | c s ∉ U}
  have hF : IsClosed F := hU.isClosed_compl.preimage c.continuous
  have hF1 : (1 : unitInterval) ∈ F := by
    rintro ⟨x, hx, he⟩
    rw [OnePoint.coe_injective (he.trans c1)] at hx
    exact absurd (Metric.mem_ball.1 hx) hR2.le.not_gt
  obtain ⟨s, hs, hmin⟩ := hF.isCompact.exists_isLeast ⟨1, hF1⟩
  have hbefore : ∀ u < s, c u ∈ U := fun u hu => by
    by_contra hn
    exact absurd (hmin hn) (not_le.2 hu)
  have ha0 : c 0 ∈ U := c0 ▸ ⟨a, Metric.mem_ball.2 (by linarith), rfl⟩
  have hs0 : (0 : unitInterval) < s := lt_of_le_of_ne (unitInterval.nonneg s) fun h => hs (by rw [← h]; exact ha0)
  have hcl : c s ∈ pt '' Metric.closedBall z R' := by
    have hK : IsClosed (pt '' Metric.closedBall z R' : Set (OnePoint ℂ)) :=
      ((isCompact_closedBall z R').image pt_continuous).isClosed
    have hd : s ∈ closure (Iio s) := by
      rw [closure_Iio' (a := s) ⟨0, hs0⟩]; exact self_mem_Iic
    refine hK.closure_subset_iff.2 ?_ (image_closure_subset_closure_image c.continuous ⟨s, hd, rfl⟩)
    rintro _ ⟨u, hu, rfl⟩
    exact image_mono Metric.ball_subset_closedBall (hbefore u hu)
  have hin : ∀ u ≤ s, c u ∈ range (pt : ℂ → OnePoint ℂ) := fun u hu => by
    rcases hu.lt_or_eq with h | rfl
    · exact image_subset_range _ _ (hbefore u h)
    · exact image_subset_range _ _ hcl
  -- the part before that time is a curve in the plane
  let e := OnePoint.isOpenEmbedding_coe (X := ℂ)
  choose f hf using fun u : unitInterval => hin (s * u) (unitInterval.mul_le_left)
  have hfc : Continuous f := by
    rw [e.isInducing.continuous_iff]
    have : (fun u => pt (f u)) = fun u => c (s * u) := funext hf
    change Continuous fun u => pt (f u)
    rw [this]
    exact c.continuous.comp (continuous_const.mul continuous_id)
  obtain ⟨u, t, hut⟩ := h1 ⟨f, hfc⟩ (by
      have : f 0 = a := OnePoint.coe_injective ((hf 0).trans (by rw [show s * 0 = 0 from Subtype.ext (by simp), c0]; rfl))
      change dist (f 0) z < r
      rw [this]; exact ha) (by
      change R < dist (f 1) z
      have h2 := hf 1
      rw [show s * 1 = s from Subtype.ext (by simp)] at h2
      by_contra hn
      exact hs (h2 ▸ ⟨f 1, Metric.mem_ball.2 (lt_of_le_of_lt (not_lt.1 hn) hR1), rfl⟩))
  refine hc (s * u) ⟨t, t.2, ?_⟩
  rw [hp, ← hf u]
  exact congrArg pt hut.symm

end CriticalFK.P546
