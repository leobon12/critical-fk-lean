import CriticalFK.P30Box
import CriticalFK.S15DefsGeometry
import IGBlueprint.Lib.N11_4TfrDom
import IGBlueprint.Lib.N8_2Jordan

/-! P30: a Jordan quadrilateral of the plane is a Jordan domain; the normalized conformal map of
the disc, and the modulus by the four corners on the circle. -/

noncomputable section
open Set MeasureTheory Filter Topology Complex Metric
open scoped ENNReal NNReal ComplexConjugate ComplexOrder
namespace CriticalFK.P30
open CriticalFK.S15

/-- The open square. -/
def sqO : Set Square := {p | 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}

def th : ℝ := Real.pi / 4
theorem th_pos : 0 < th := by unfold th; positivity
theorem th_lt : th < Real.pi / 2 := by unfold th; linarith [Real.pi_pos]

/-- A homeomorphism of the closed disc onto the closed square. -/
def dsq (z : ℂ) : Square :=
  (projIcc 0 1 zero_le_one ((scF (cis (2 * th)) z).re / (2 * scA th) + 1 / 2),
    projIcc 0 1 zero_le_one ((scF (cis (2 * th)) z).im / (2 * scB th) + 1 / 2))

theorem unit_of {A x : ℝ} (hA : 0 < A) (h : -A ≤ x ∧ x ≤ A) : x / (2 * A) + 1 / 2 ∈ Icc (0 : ℝ) 1 := by
  constructor
  · have : -(1 / 2) ≤ x / (2 * A) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  · have : x / (2 * A) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith

theorem dsq_val {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ((dsq z).1 : ℝ) = (scF (cis (2 * th)) z).re / (2 * scA th) + 1 / 2 ∧
    ((dsq z).2 : ℝ) = (scF (cis (2 * th)) z).im / (2 * scB th) + 1 / 2 := by
  have h : scF (cis (2 * th)) z ∈ boxC (scA th) (scB th) := by
    rw [← F_closedBall th_pos th_lt]; exact mem_image_of_mem _ hz
  constructor
  · simp only [dsq]; rw [projIcc_of_mem _ (unit_of (scA_pos th_pos th_lt) h.1)]
  · simp only [dsq]; rw [projIcc_of_mem _ (unit_of (scB_pos th_pos th_lt) h.2)]

theorem continuousOn_dsq : ContinuousOn dsq (closedBall 0 1) := by
  have h := contF th_pos th_lt
  exact (continuous_projIcc.comp_continuousOn
    (((continuous_re.comp_continuousOn h).div_const _).add continuousOn_const)).prodMk
    (continuous_projIcc.comp_continuousOn
    (((continuous_im.comp_continuousOn h).div_const _).add continuousOn_const))

theorem injOn_dsq : InjOn dsq (closedBall 0 1) := by
  intro z hz w hw e
  have hA := scA_pos th_pos th_lt
  have hB := scB_pos th_pos th_lt
  have h1 := dsq_val hz; have h2 := dsq_val hw
  rw [e] at h1
  refine F_injOn th_pos th_lt hz hw (Complex.ext ?_ ?_)
  · have := h1.1.symm.trans h2.1
    exact (div_left_inj' (by positivity)).1 (add_right_cancel this)
  · have := h1.2.symm.trans h2.2
    exact (div_left_inj' (by positivity)).1 (add_right_cancel this)

theorem dsq_mem_iff {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    dsq z ∈ sqO ↔ scF (cis (2 * th)) z ∈ boxO (scA th) (scB th) := by
  have hA := scA_pos th_pos th_lt
  have hB := scB_pos th_pos th_lt
  obtain ⟨h1, h2⟩ := dsq_val hz
  have key : ∀ {A x : ℝ}, 0 < A → ((0 < x / (2 * A) + 1 / 2 ↔ -A < x) ∧
      (x / (2 * A) + 1 / 2 < 1 ↔ x < A)) := by
    intro A x hA
    have e : x = x / (2 * A) * (2 * A) := by field_simp
    generalize x / (2 * A) = y at e
    subst e
    constructor <;> constructor <;> intro h <;> nlinarith
  simp only [sqO, boxO, mem_ofPred_eq, h1, h2]
  rw [(key hA).1, (key hA).2, (key hB).1, (key hB).2, and_assoc]

theorem dsq_ball : dsq '' ball 0 1 = sqO := by
  have hA := scA_pos th_pos th_lt
  have hB := scB_pos th_pos th_lt
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    rw [dsq_mem_iff (ball_subset_closedBall hz), ← F_ball th_pos th_lt]
    exact mem_image_of_mem _ hz
  · intro s hs
    let w : ℂ := ⟨((s.1 : ℝ) - 1 / 2) * (2 * scA th), ((s.2 : ℝ) - 1 / 2) * (2 * scB th)⟩
    have hw : w ∈ boxO (scA th) (scB th) := by
      obtain ⟨a1, a2, a3, a4⟩ := hs
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [w] <;> nlinarith
    rw [← F_ball th_pos th_lt] at hw
    obtain ⟨z, hz, e⟩ := hw
    refine ⟨z, hz, ?_⟩
    obtain ⟨h1, h2⟩ := dsq_val (ball_subset_closedBall hz)
    rw [e] at h1 h2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [h1]; simp only [w]; field_simp; ring
    · rw [h2]; simp only [w]; field_simp; ring

theorem dsq_closedBall : dsq '' closedBall 0 1 = univ := by
  have hA := scA_pos th_pos th_lt
  have hB := scB_pos th_pos th_lt
  refine eq_univ_of_forall fun s => ?_
  let w : ℂ := ⟨((s.1 : ℝ) - 1 / 2) * (2 * scA th), ((s.2 : ℝ) - 1 / 2) * (2 * scB th)⟩
  have hw : w ∈ boxC (scA th) (scB th) := by
    have a1 := s.1.2.1; have a2 := s.1.2.2; have a3 := s.2.2.1; have a4 := s.2.2.2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [w] <;> nlinarith
  rw [← F_closedBall th_pos th_lt] at hw
  obtain ⟨z, hz, e⟩ := hw
  refine ⟨z, hz, ?_⟩
  obtain ⟨h1, h2⟩ := dsq_val hz
  rw [e] at h1 h2
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [h1]; simp only [w]; field_simp; ring
  · rw [h2]; simp only [w]; field_simp; ring

theorem dsq_sphere : dsq '' sphere 0 1 = sqOᶜ := by
  have h : sphere (0 : ℂ) 1 = closedBall 0 1 \ ball 0 1 := closedBall_diff_ball.symm
  rw [h, injOn_dsq.image_diff_subset ball_subset_closedBall, dsq_closedBall, dsq_ball,
    compl_eq_univ_diff]

variable {q : Quadrilateral ℂ}

theorem domain_eq (q : Quadrilateral ℂ) : q.domain = (fun z => q.map (dsq z)) '' ball 0 1 := by
  rw [← image_image q.map dsq, dsq_ball]; rfl

theorem cont_qd (q : Quadrilateral ℂ) : ContinuousOn (fun z => q.map (dsq z)) (closedBall 0 1) :=
  q.map.continuous.comp_continuousOn continuousOn_dsq

theorem inj_qd (hq : q.Jordan) : InjOn (fun z => q.map (dsq z)) (closedBall 0 1) :=
  fun _ hz _ hw e => injOn_dsq hz hw (hq e)

theorem isOpen_domain (hq : q.Jordan) : IsOpen q.domain := by
  rw [domain_eq]
  exact IGBlueprint.Lib.N11_4Tfr.isOpen_image isOpen_ball
    ((cont_qd q).mono ball_subset_closedBall) ((inj_qd hq).mono ball_subset_closedBall)

theorem isConnected_domain (q : Quadrilateral ℂ) : IsConnected q.domain := by
  rw [domain_eq]
  exact ⟨⟨_, mem_image_of_mem _ (mem_ball_self one_pos)⟩,
    ((convex_ball (0 : ℂ) 1).isPreconnected).image _ ((cont_qd q).mono ball_subset_closedBall)⟩

theorem closure_domain (q : Quadrilateral ℂ) : closure q.domain = range q.map := by
  have h1 : (fun z => q.map (dsq z)) '' closedBall 0 1 = range q.map := by
    rw [← image_image q.map dsq, dsq_closedBall, image_univ]
  apply Subset.antisymm
  · refine closure_minimal ?_ (isCompact_range q.map.continuous).isClosed
    rintro _ ⟨p, -, rfl⟩; exact mem_range_self p
  · rw [domain_eq, ← h1, ← closure_ball (0 : ℂ) one_ne_zero]
    exact ContinuousOn.image_closure (by rw [closure_ball _ one_ne_zero]; exact cont_qd q)

theorem frontier_domain (hq : q.Jordan) : frontier q.domain = q.map '' sqOᶜ := by
  rw [(isOpen_domain hq).frontier_eq, closure_domain, image_compl_eq_range_diff_image hq]; rfl

theorem frontier_domain' (hq : q.Jordan) :
    frontier q.domain = (fun z => q.map (dsq z)) '' sphere 0 1 := by
  rw [frontier_domain hq, ← dsq_sphere, image_image]

theorem isBounded_domain (q : Quadrilateral ℂ) : Bornology.IsBounded q.domain :=
  (isCompact_range q.map.continuous).isBounded.subset (by rintro _ ⟨p, -, rfl⟩; exact ⟨p, rfl⟩)

/-- A normalized conformal map onto the domain of a quadrilateral. -/
structure Unif (q : Quadrilateral ℂ) (w : ℂ) (Φ : ℂ → ℂ) : Prop where
  cont : ContinuousOn Φ (closedBall 0 1)
  inj : InjOn Φ (closedBall 0 1)
  diff : DifferentiableOn ℂ Φ (ball 0 1)
  zero : Φ 0 = w
  pos : 0 < deriv Φ 0
  ball : Φ '' ball 0 1 = q.domain
  sph : Φ '' sphere 0 1 = frontier q.domain

theorem exists_unif (hq : q.Jordan) {w : ℂ} (hw : w ∈ q.domain) : ∃ Φ, Unif q w Φ := by
  let U : Set ℂ := (fun z => z - w) '' q.domain
  let e : ℂ ≃ₜ ℂ := Homeomorph.subRight w
  have hU : U = e '' q.domain := rfl
  have hfr : frontier U = (fun z => q.map (dsq z) - w) '' sphere 0 1 := by
    rw [hU, ← e.image_frontier, frontier_domain' hq, image_image]; rfl
  have hsub := (inj_qd hq).mono sphere_subset_closedBall
  obtain ⟨φ, h1, h2, h3, h4, h5, h6, h7⟩ := IGBlueprint.Lib.N8_2Jordan.exists_normalized_jordan
    (U := U) (e.isOpenMap _ (isOpen_domain hq))
    ((isConnected_domain q).isPreconnected.image _ e.continuous.continuousOn)
    ⟨w, hw, sub_self w⟩
    (by
      obtain ⟨R, hR⟩ := (isBounded_domain q).subset_closedBall 0
      refine (isBounded_closedBall (x := (0 : ℂ)) (r := R + ‖w‖)).subset ?_
      rintro _ ⟨z, hz, rfl⟩
      have := hR hz
      rw [mem_closedBall_zero_iff] at this ⊢
      exact (norm_sub_le _ _).trans (by linarith))
    ⟨_, ((cont_qd q).mono sphere_subset_closedBall).sub continuousOn_const,
      fun z hz y hy h => hsub hz hy (sub_left_injective h), hfr.symm⟩
  have back : ∀ V : Set ℂ, (fun z => z + w) '' ((fun z => z - w) '' V) = V := fun V => by
    rw [image_image]; simp
  refine ⟨fun z => φ z + w, h1.add continuousOn_const, fun z hz y hy h => h2 hz hy
    (add_left_injective w h), h3.add_const w, by simp [h4], ?_, ?_, ?_⟩
  · rw [deriv_add_const]; exact h5
  · rw [← image_image (fun z => z + w) φ, h6]; exact back _
  · rw [← image_image (fun z => z + w) φ, h7, hU, ← e.image_frontier]; exact back _

end CriticalFK.P30
