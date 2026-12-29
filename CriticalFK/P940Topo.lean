import CriticalFK.P613NestedGeometry
import CriticalFK.P613Exterior

/-! P940: the chart of the outside of a loop, seen after `z ↦ 1/z`, extends to a homeomorphism of the closed disk which fixes 0. So a loop in the
chart surrounds 0 if and only if its image does, and the outside of the image is the image of the inside. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P940
open S49 ST3 InteractingSLE.WangWu
open LQGMetric.JordanMap (IsJordanCurve)

/-- Inside and outside of a Jordan curve around 0 change places under `z ↦ 1/z`. -/
theorem inv_in {J : Set ℂ} (hJ : IsJordanCurve J) (h0 : (0 : ℂ) ∈ jordanIn J) :
    jordanIn ((fun z : ℂ => z⁻¹) ⁻¹' J) = insert 0 ((fun z : ℂ => z⁻¹) ⁻¹' jordanOut J) := by
  have hcc := InteractingSLE.Foundations.ThetaCurve.connectedComponentIn_eq_jordanIn hJ h0
  obtain ⟨g, gc, gi, gd, gz, gb, gs⟩ := Lib.N28_2P5.exterior_disc hJ h0.1 h0.2
  have hside : Jᶜ \ connectedComponentIn Jᶜ 0 = jordanOut J := by
    rw [hcc, compl_eq_jordanIn_union_jordanOut]
    ext z
    exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, fun hi => h.2 hi.2⟩⟩
  have hinv : InteractingSLE.Foundations.Schoenflies.invAt 0 = fun z : ℂ => z⁻¹ := by
    funext z; exact zero_add _
  change g '' (ball 0 1 \ {0}) = InteractingSLE.Foundations.Schoenflies.invAt 0 ⁻¹' (Jᶜ \ connectedComponentIn Jᶜ 0) at gb
  change g '' sphere 0 1 = InteractingSLE.Foundations.Schoenflies.invAt 0 ⁻¹' J at gs
  rw [hside, hinv] at gb
  rw [hinv] at gs
  rw [← gs, ← gb, ← P615.cell_eq gc gi]
  have : ball (0 : ℂ) 1 = insert 0 (ball 0 1 \ {0}) := by
    rw [insert_sdiff_singleton, insert_eq_of_mem (mem_ball_self one_pos)]
  conv_lhs => rw [this]
  rw [image_insert_eq, gz]

theorem jordan_image {J : Set ℂ} (hJ : IsJordanCurve J) {g : ℂ → ℂ} (hc : ContinuousOn g J) (hi : InjOn g J) :
    IsJordanCurve (g '' J) := by
  obtain ⟨γ, h1, h2, rfl⟩ := hJ
  exact ⟨g ∘ γ, hc.comp h1 (mapsTo_image _ _), hi.comp h2 (mapsTo_image _ _), image_comp _ _ _⟩

theorem zero_off {W : Window} (hW : W = pWin ∨ W = deletedPlane) : (0 : ℂ) ∉ points W := by
  rcases hW with rfl | rfl
  · rw [P615.points_ringWin]; simp [ring]
  · show (0 : ℂ) ∉ interior (({0} : Set ℂ)ᶜ)
    rw [isOpen_compl_singleton.interior_eq]; simp

/-- Radial extension of a map of the circle `|u| = r`. -/
def rad (r : ℝ) (c : ℂ → ℂ) (u : ℂ) : ℂ := ((‖u‖ / r : ℝ) : ℂ) * (c (((r / ‖u‖ : ℝ) : ℂ) * u))⁻¹

theorem rad_point {r : ℝ} (r0 : 0 < r) {u : ℂ} (hu : u ≠ 0) : ((r / ‖u‖ : ℝ) : ℂ) * u ∈ sphere (0 : ℂ) r := by
  have := norm_pos_iff.2 hu
  rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  field_simp

theorem rad_norm {r : ℝ} (r0 : 0 < r) {c : ℂ → ℂ} (h : MapsTo c (sphere 0 r) (sphere 0 1)) (u : ℂ) : ‖rad r c u‖ = ‖u‖ / r := by
  by_cases hu : u = 0
  · simp [rad, hu]
  have := h (rad_point r0 hu)
  rw [mem_sphere_zero_iff_norm] at this
  rw [rad, norm_mul, norm_inv, this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; simp

theorem rad_cont {r : ℝ} (r0 : 0 < r) {c : ℂ → ℂ} (h : MapsTo c (sphere 0 r) (sphere 0 1)) (hc : ContinuousOn c (sphere 0 r)) :
    Continuous (rad r c) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    have e : rad r c 0 = 0 := by simp [rad]
    rw [ContinuousAt, e, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [rad_norm r0 h]
    have : Continuous fun u : ℂ => ‖u‖ / r := by fun_prop
    simpa using this.tendsto 0
  · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    have h1 : ContinuousAt (fun u : ℂ => ((r / ‖u‖ : ℝ) : ℂ) * u) u :=
      (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.div continuous_norm.continuousAt hn)).mul continuousAt_id
    have h2 : Tendsto (fun u : ℂ => ((r / ‖u‖ : ℝ) : ℂ) * u) (𝓝 u) (𝓝[sphere 0 r] (((r / ‖u‖ : ℝ) : ℂ) * u)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩
      filter_upwards [isOpen_ne.mem_nhds hu] with v hv using rad_point r0 hv
    have h3 : ContinuousAt (fun u : ℂ => c (((r / ‖u‖ : ℝ) : ℂ) * u)) u := (hc _ (rad_point r0 hu)).tendsto.comp h2
    refine ContinuousAt.mul ?_ (h3.inv₀ ?_)
    · exact (Complex.continuous_ofReal.comp (continuous_norm.div_const r)).continuousAt
    · intro h0
      have := h (rad_point r0 hu)
      rw [h0] at this; simp at this

theorem rad_edge {r : ℝ} (r0 : 0 < r) (c : ℂ → ℂ) {u : ℂ} (hu : ‖u‖ = r) : rad r c u = (c u)⁻¹ := by
  simp [rad, hu, div_self r0.ne']

/-- **The chart after `z ↦ 1/z` on the whole disk.** -/
theorem cap {W : Window} (hW : W = pWin ∨ W = deletedPlane) {L : Loop} (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points W)
    (h0 : S08.surroundsZero L) {r : ℝ} {p : ℂ} {a : ℂ → ℂ} (ha : RingChart r (outside W L) (flat L.trace) p a) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧ g 0 = 0 ∧ (∀ u ∈ ring r, g u = (a u)⁻¹) ∧
      ∀ u, ‖u‖ ≤ r → u ≠ 0 → (g u)⁻¹ ∉ points W := by
  have hp : pole ∉ L.trace := by
    intro h
    obtain ⟨z, -, hz⟩ := hsub h
    exact OnePoint.coe_ne_infty z hz
  have hpL : p ∈ flat L.trace := by
    rw [← ha.edge, ← ha.root]
    exact mem_image_of_mem a (by show ‖(1 : ℂ)‖ = 1; simp)
  have hJ : IsJordanCurve (flat L.trace) := P39.planeTrace_jordan hs hp
  have hz : (0 : ℂ) ∈ jordanIn (flat L.trace) := (P613.flat_inner_eq hs hp) ▸ h0
  have hU : (0 : ℂ) ∉ outside W L := fun h => zero_off hW h.1
  rcases hW with rfl | rfl
  · obtain ⟨s, c, hc⟩ := P615.exists_outer hs hsub h0 hpL
    have hi := P612.full_outer_inj hsub hc
    obtain ⟨hr, he⟩ := P615.chart_unique hc.toRingChart hc.full hi ha
    subst hr
    have r0 := hc.pos
    have r1 := ha.radius.2
    have hlow : ∀ u : ℂ, r < ‖u‖ → ‖u‖ ≤ 1 → c u ≠ 0 ∧ ‖c u‖ < 1 := by
      intro u h1 h2
      rcases (P615.mem_edge r1).2 ⟨h1, h2⟩ with h | h
      · have hm : c u ∈ outside pWin L := hc.image ▸ mem_image_of_mem c h
        have h3 := hm.1
        rw [P615.points_ringWin] at h3
        exact ⟨fun e => hU (e ▸ hm), h3.2⟩
      · have hm : c u ∈ flat L.trace := hc.edge ▸ mem_image_of_mem c h
        obtain ⟨w, hw, e⟩ := hsub hm
        have e' : w = c u := OnePoint.coe_injective e
        rw [P615.points_ringWin, e'] at hw
        exact ⟨fun e => hz.1 (e ▸ hm), hw.2⟩
    have hcs : ContinuousOn c (sphere 0 r) := hc.full.mono fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz; exact ⟨hz.ge, hz.le.trans r1.le⟩
    have hne : ∀ u ∈ P615.cring r, c u ≠ 0 := by
      intro u hu
      rcases hu.1.eq_or_lt with h | h
      · intro e
        have := hc.low.mapsTo (mem_sphere_zero_iff_norm.2 h.symm)
        rw [e] at this; simp at this
      · exact (hlow u h hu.2).1
    set g : ℂ → ℂ := fun u => if ‖u‖ ≤ r then rad r c u else (c u)⁻¹ with hg
    have g1 : ∀ u : ℂ, ‖u‖ ≤ r → g u = rad r c u := fun u h => ite_eq_left h
    have g2 : ∀ u : ℂ, r ≤ ‖u‖ → g u = (c u)⁻¹ := fun u h => by
      rcases h.eq_or_lt with h | h
      · rw [g1 u h.symm.le, rad_edge r0 c h.symm]
      · exact ite_eq_right (not_le.2 h)
    have n1 : ∀ u : ℂ, ‖u‖ ≤ r → ‖g u‖ = ‖u‖ / r := fun u h => by rw [g1 u h, rad_norm r0 hc.low.mapsTo]
    have n2 : ∀ u : ℂ, r < ‖u‖ → ‖u‖ ≤ 1 → 1 < ‖g u‖ := fun u h h' => by
      rw [g2 u h.le, norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.2 (hlow u h h').1)).2 (hlow u h h').2
    refine ⟨g, ?_, ?_, by rw [g1 0 (by simpa using r0.le)]; simp [rad], ?_, ?_⟩
    · have e : closedBall (0 : ℂ) 1 ⊆ closedBall 0 r ∪ P615.cring r := fun u hu => by
        rw [mem_closedBall_zero_iff] at hu
        rcases le_total ‖u‖ r with h | h
        · exact Or.inl (mem_closedBall_zero_iff.2 h)
        · exact Or.inr ⟨h, hu⟩
      refine ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedBall (P615.isCompact_cring r).isClosed) e
      · exact (rad_cont r0 hc.low.mapsTo hcs).continuousOn.congr fun u hu => g1 u (mem_closedBall_zero_iff.1 hu)
      · exact (hc.full.inv₀ hne).congr fun u hu => g2 u hu.1
    · intro u hu v hv e
      rw [mem_closedBall_zero_iff] at hu hv
      rcases le_or_gt ‖u‖ r with h | h <;> rcases le_or_gt ‖v‖ r with h' | h'
      · have hn : ‖u‖ = ‖v‖ := by
          have := congrArg norm e
          rw [n1 u h, n1 v h'] at this
          field_simp at this; exact this
        by_cases hu0 : u = 0
        · rw [hu0, norm_zero] at hn; rw [hu0, norm_eq_zero.1 hn.symm]
        have hv0 : v ≠ 0 := fun h => hu0 (by rw [h, norm_zero] at hn; exact norm_eq_zero.1 hn)
        have hun := norm_pos_iff.2 hu0
        rw [g1 u h, g1 v h', rad, rad, ← hn] at e
        have e1 := inv_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)) e)
        have e2 := hc.low.injOn (rad_point r0 hu0) (hn ▸ rad_point r0 hv0) e1
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)) e2
      · have := n2 v h' hv
        rw [← e, n1 u h, lt_div_iff₀ r0] at this; linarith
      · have := n2 u h hu
        rw [e, n1 v h', lt_div_iff₀ r0] at this; linarith
      · rw [g2 u h.le, g2 v h'.le] at e
        exact hi ⟨h.le, hu⟩ ⟨h'.le, hv⟩ (inv_injective e)
    · intro u hu
      rw [g2 u hu.1.le, he (Or.inl hu)]
    · intro u hu hu0 hm
      rw [P615.points_ringWin] at hm
      have h1 := hm.2
      have := norm_pos_iff.2 hu0
      rw [norm_inv, n1 u hu, inv_div, div_lt_one this] at h1
      linarith
  · obtain ⟨g, hg, hgc, hgi⟩ := P613.inverted_exterior_chart hs hp h0 hpL
    obtain ⟨hr, he⟩ := P615.chart_unique hg hgc hgi (P613.ringChart_inv ha hU hz.1)
    subst hr
    have ec : P615.cring 0 = closedBall (0 : ℂ) 1 := by
      ext z; simp [P615.cring, norm_nonneg]
    rw [ec] at hgc hgi
    refine ⟨g, hgc, hgi, ?_, fun u hu => (he (Or.inl hu)).symm, fun u hu hu0 => (hu0 (norm_le_zero_iff.1 hu)).elim⟩
    have h1 : (0 : ℂ) ∈ g '' ball 0 1 := by
      rw [P615.cell_eq hgc hgi, ← P615.circle_eq, hg.edge, inv_in hJ hz]; exact mem_insert _ _
    obtain ⟨u, hu, e⟩ := h1
    by_cases hu0 : u = 0
    · subst hu0; exact e
    have hur : u ∈ ring 0 := by rw [P615.ring_zero]; exact ⟨hu, hu0⟩
    have h2 : (a u)⁻¹ = g u := he (Or.inl hur)
    rw [e, inv_eq_zero] at h2
    exact (hU (h2 ▸ ha.image ▸ mem_image_of_mem a hur)).elim

/-- **A loop in the chart of the outside and its image.** -/
theorem image_loop {W : Window} (hW : W = pWin ∨ W = deletedPlane) {L : Loop} (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points W)
    (h0 : S08.surroundsZero L) {r : ℝ} {p : ℂ} {a : ℂ → ℂ} (ha : RingChart r (outside W L) (flat L.trace) p a)
    {M' M : Loop} (hs' : M'.IsSimple) (hsub' : M'.trace ⊆ pt '' ring r) (hsM : M.IsSimple) (hpM : pole ∉ M.trace)
    (he : flat M.trace = a '' flat M'.trace) :
    (S08.surroundsZero M' ↔ S08.surroundsZero M) ∧
      (S08.surroundsZero M → outside W M = a '' (ring r ∩ flat (loopInterior M'))) := by
  obtain ⟨g, gc, gi, g0, ga, gout⟩ := cap hW hs hsub h0 ha
  have hU : (0 : ℂ) ∉ outside W L := fun h => zero_off hW h.1
  have hr0 : ring r ⊆ ring 0 := fun z hz => ⟨ha.radius.1.trans_lt hz.1, hz.2⟩
  have hsubp : M'.trace ⊆ pt '' points pWin := by
    rw [P615.points_ringWin]; exact hsub'.trans (image_mono hr0)
  have hp' := P613.disk_trace_pole hsubp
  have hJ' : IsJordanCurve (flat M'.trace) := P39.planeTrace_jordan hs' hp'
  have hJ : IsJordanCurve (flat M.trace) := P39.planeTrace_jordan hsM hpM
  have hfr : flat M'.trace ⊆ ring r := fun z hz => by
    obtain ⟨w, hw, e⟩ := hsub' hz
    exact OnePoint.coe_injective e ▸ hw
  have hball := P613.disk_closure_inside hs' hsubp
  have hcl : closure (jordanIn (flat M'.trace)) ⊆ closedBall 0 1 := hball.trans ball_subset_closedBall
  have hrc : ring r ⊆ closedBall (0 : ℂ) 1 := fun z hz => mem_closedBall_zero_iff.2 hz.2.le
  have ha0 : ∀ u ∈ ring r, a u ≠ 0 := fun u hu e => hU (e ▸ ha.image ▸ mem_image_of_mem a hu)
  have hstar : (fun z : ℂ => z⁻¹) ⁻¹' flat M.trace = g '' flat M'.trace := by
    rw [he]; ext z; constructor
    · rintro ⟨u, hu, e⟩
      exact ⟨u, hu, by rw [ga u (hfr hu)]; change a u = z⁻¹ at e; rw [e, inv_inv]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, by change a u = (g u)⁻¹; rw [ga u (hfr hu), inv_inv]⟩
  have hJs : IsJordanCurve (g '' flat M'.trace) := jordan_image hJ' (gc.mono (hfr.trans hrc)) (gi.mono (hfr.trans hrc))
  have hin : g '' jordanIn (flat M'.trace) = jordanIn (g '' flat M'.trace) := by
    apply Lib.N64_8Fin.image_in hJ' hJs (gc.mono hcl)
    · exact Lib.N11_4Tfr.isOpen_image (isOpen_jordanIn hJ') (gc.mono (subset_closure.trans hcl)) (gi.mono (subset_closure.trans hcl))
    · apply disjoint_left.2
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
      exact hz.1 (gi (hrc (hfr hw)) (hcl (subset_closure hz)) e ▸ hw)
  have z1 : S08.surroundsZero M' ↔ (0 : ℂ) ∈ jordanIn (flat M'.trace) := by
    rw [← P613.flat_inner_eq hs' hp']; exact Iff.rfl
  have z2 : S08.surroundsZero M ↔ (0 : ℂ) ∈ jordanIn (flat M.trace) := by
    rw [← P613.flat_inner_eq hsM hpM]; exact Iff.rfl
  refine ⟨?_, ?_⟩
  · rw [z1, z2]
    constructor
    · intro h
      have h1 : (0 : ℂ) ∈ jordanIn (g '' flat M'.trace) := hin ▸ ⟨0, h, g0⟩
      have h2 := inv_in hJs h1
      rw [← hstar] at h2
      have e : (fun z : ℂ => z⁻¹) ⁻¹' ((fun z : ℂ => z⁻¹) ⁻¹' flat M.trace) = flat M.trace := by
        ext z; simp
      rw [e] at h2
      rw [h2]; exact mem_insert _ _
    · intro h
      have h1 : (0 : ℂ) ∈ jordanIn (g '' flat M'.trace) := by
        rw [← hstar, inv_in hJ h]; exact mem_insert _ _
      rw [← hin] at h1
      obtain ⟨u, hu, e⟩ := h1
      have : u = 0 := gi (hcl (subset_closure hu)) (by simp) (e.trans g0.symm)
      exact this ▸ hu
  · intro h
    have hI := inv_in hJ (z2.1 h)
    rw [hstar, ← hin] at hI
    rw [P613.flat_inner_eq hs' hp', outside, P613.flat_outer_eq hsM hpM]
    ext z; constructor
    · rintro ⟨hz, ho⟩
      have hz0 : z ≠ 0 := fun e => zero_off hW (e ▸ hz)
      have h1 : z⁻¹ ∈ g '' jordanIn (flat M'.trace) := by
        rw [hI]; exact Or.inr (show z⁻¹⁻¹ ∈ jordanOut (flat M.trace) by rwa [inv_inv])
      obtain ⟨u, hu, e⟩ := h1
      have hu0 : u ≠ 0 := fun h => inv_ne_zero hz0 (by rw [← e, h, g0])
      have hur : r < ‖u‖ := by
        by_contra hn
        exact gout u (not_lt.1 hn) hu0 (by rwa [e, inv_inv])
      have hr : u ∈ ring r := ⟨hur, mem_ball_zero_iff.1 (hball (subset_closure hu))⟩
      refine ⟨u, ⟨hr, hu⟩, ?_⟩
      rw [ga u hr] at e; exact inv_injective e
    · rintro ⟨u, ⟨hr, hu⟩, rfl⟩
      have hm : a u ∈ outside W L := ha.image ▸ mem_image_of_mem a hr
      refine ⟨hm.1, ?_⟩
      have h1 : (a u)⁻¹ ∈ g '' jordanIn (flat M'.trace) := ⟨u, hu, ga u hr⟩
      rw [hI] at h1
      rcases h1 with h1 | h1
      · exact (inv_ne_zero (ha0 u hr) h1).elim
      · have h2 : (a u)⁻¹⁻¹ ∈ jordanOut (flat M.trace) := h1
        rwa [inv_inv] at h2

#print axioms image_loop
end CriticalFK.P940
