import CriticalFK.P1132Cert
import IGBlueprint.Lib.N30_2FinCell

/-! A proper boundary component gives an arc of prime ends of one component
of the intersection, hence rational codes for which the countable test holds. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint Metric
open MoT.S05M2 (rpt Disky rmap rinv)
open MoT.S05M3 (circ)
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical
namespace CriticalFK.P1132

theorem disc_conf {f : SphereMap} {V : Set ℂ} (h : IsUniformization f disc (pt '' V)) :
    IsConformalBijection (localCoord f) (ball 0 1) V ∧
      ∀ z ∈ ball (0 : ℂ) 1, f (pt z) = pt (localCoord f z) := by
  have hval : ∀ v ∈ ball (0 : ℂ) 1, ∃ y ∈ V, pt y = f (pt v) := fun v hv =>
    h.2.2.1.mapsTo ⟨v, hv, rfl⟩
  have hpt : ∀ v ∈ ball (0 : ℂ) 1, f (pt v) = pt (localCoord f v) := fun v hv => by
    obtain ⟨y, -, he⟩ := hval v hv
    show _ = pt (value (f (pt v)))
    rw [← he]; rfl
  refine ⟨⟨fun v hv => (h.2.2.2.2 v ⟨v, hv, rfl⟩ (by
    rw [hpt v hv]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt, fun v hv => ?_,
    fun v hv w hw e => ?_, fun y hy => ?_⟩, hpt⟩
  · obtain ⟨y, hy, he⟩ := hval v hv
    rw [hpt v hv] at he
    exact OnePoint.coe_injective he ▸ hy
  · exact OnePoint.coe_injective (h.2.2.1.injOn ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ (by
      show f (pt v) = f (pt w)
      rw [hpt v hv, hpt w hw, e]))
  · obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := h.2.2.1.surjOn ⟨y, hy, rfl⟩
    refine ⟨v, hv, OnePoint.coe_injective (X := ℂ) ?_⟩
    exact (hpt v hv).symm.trans he

theorem simply {V : Window} (h : ∃ f, IsUniformization f disc (onSphere V)) :
    IsSimplyConnected (points V) := by
  obtain ⟨f, hf⟩ := h
  exact InteractingSLE.isSimplyConnected_of_isConformalBijection isOpen_ball (disc_conf hf).1
    (InteractingSLE.isSimplyConnected_ball 0 one_pos)

theorem disky_inter {U E : Window} (hU : IsSimplyConnected (points U))
    (hE : IsSimplyConnected (points E)) (hne : (points U)ᶜ.Nonempty) {c : ℂ}
    (hc : c ∈ points (U ⊓ E)) : Disky (U ⊓ E) c := by
  have hsub : ∀ O : Window, points (U ⊓ E) ⊆ points O → IsSimplyConnected (points O) →
      ∀ z ∉ points O, ¬ Bornology.IsBounded (connectedComponentIn (points (U ⊓ E))ᶜ z) := by
    intro O hO hs z hz hb
    exact InteractingSLE.not_isBounded_connectedComponentIn_compl_of_isSimplyConnected O.isOpen hs hz
      (hb.subset (connectedComponentIn_mono z (compl_subset_compl.2 hO)))
  obtain ⟨w, hw⟩ := hne
  refine ⟨hc, Lib.N30_2Fin.isSimplyConnected_component (U ⊓ E).isOpen ⟨w, fun h => hw h.1⟩
    (fun z hz => ?_) hc, fun h => ?_⟩
  · by_cases h : z ∈ points U
    · exact hsub E inter_subset_right hE z fun h' => hz ⟨h, h'⟩
    · exact hsub U inter_subset_left hU z h
  · exact hw (connectedComponentIn_subset _ _ (h.symm ▸ mem_univ w : w ∈ _)).1

/-- The physical boundary value of the Jordan chart in the angular coordinate. -/
theorem circ_lim {f : SphereMap} (hf : ContinuousOn f (closure disc)) {x : ℝ}
    (hx : f (pt (cis x)) ≠ pole) :
    ContinuousWithinAt (circ (localCoord f)) {z : ℂ | 0 ≤ z.im} (x : ℂ) ∧
      pt (circ (localCoord f) x) = f (pt (cis x)) := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hcl : ∀ z : ℂ, 0 ≤ z.im → pt (Complex.exp (z * Complex.I)) ∈ closure disc := fun z hz => by
    refine image_closure_subset_closure_image hpt ⟨_, ?_, rfl⟩
    show _ ∈ closure (ball (0 : ℂ) 1)
    rw [closure_ball _ one_ne_zero]
    exact MoT.S05M3.exp_closed hz
  have hval : ContinuousAt value (f (pt (cis x))) := by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hx
    rw [← hw]
    exact OnePoint.continuousAt_coe.2 continuousAt_id
  constructor
  · have h1 : ContinuousWithinAt (fun z : ℂ => pt (Complex.exp (z * Complex.I)))
        {z : ℂ | 0 ≤ z.im} (x : ℂ) :=
      (hpt.comp (by fun_prop : Continuous fun z : ℂ => Complex.exp (z * Complex.I))).continuousWithinAt
    have h2 : ContinuousWithinAt (fun z : ℂ => f (pt (Complex.exp (z * Complex.I))))
        {z : ℂ | 0 ≤ z.im} (x : ℂ) :=
      ContinuousWithinAt.comp (hf _ (hcl x (by simp))) h1 fun z hz => hcl z hz
    exact ContinuousAt.comp_continuousWithinAt (g := value) hval h2
  · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hx
    have hw : pt w = f (pt (cis x)) := hw
    show pt (value (f (pt (cis x)))) = _
    rw [← hw]; rfl

theorem frontier_value {U : Window} (hb : Bornology.IsBounded (points U)) {p : Sph}
    (hp : p ∈ frontier (onSphere U)) : p ≠ pole ∧ ∀ w, pt w = p → w ∉ points U := by
  rw [(P38.sphereWindow_isOpen U).frontier_eq] at hp
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hK : IsClosed (pt '' closure (points U)) := (hb.isCompact_closure.image hpt).isClosed
  obtain ⟨w, _, e⟩ := closure_minimal (image_mono subset_closure) hK hp.1
  refine ⟨fun h => OnePoint.coe_ne_infty w (e.trans h), fun v hv hvU => hp.2 ⟨v, hvU, hv⟩⟩

theorem halfball_conn (x s : ℝ) : IsPreconnected (H ∩ ball (x : ℂ) s) :=
  ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected

/-- **Rational codes exist on the whole geometric event.** -/
theorem exists_code {U E : Window} (hU : S43.BoundedDisk U)
    (h : P801.ProperBoundaryComponent (onSphere U) (onSphere E)) :
    ∃ (c : ℚ × ℚ) (θ : ℚ), Code U (U ⊓ E) c θ := by
  obtain ⟨f, hf, hinj, I, hIo, hIc, hIne, hIb, hIU, hIa, hIe, -⟩ := h
  set a := sInf I with ha
  set b := sSup I with hb
  have hIoo : Ioo a b ⊆ I := hIc.Ioo_csInf_csSup_subset hIb.bddBelow hIb.bddAbove
  have hab : a < b := by
    obtain ⟨x, hx⟩ := hIne
    obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.1 hIo x hx
    have h1 : x + δ / 2 ∈ I := hd (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact (csInf_le hIb.bddBelow hx).trans_lt
      ((by linarith : x < x + δ / 2).trans_le (le_csSup hIb.bddAbove h1))
  set V := U ⊓ E with hV
  set F := localCoord f with hF
  set q := circ F with hq
  obtain ⟨hFc, hFpt⟩ := disc_conf hf.1
  have hfin : ∀ x ∈ Icc a b, f (pt (cis x)) ≠ pole := by
    intro x hx
    rcases hx.1.eq_or_lt with e | h1
    · rw [← e]; exact (frontier_value hU.2 hIa).1
    rcases hx.2.eq_or_lt with e | h2
    · rw [e]; exact (frontier_value hU.2 hIe).1
    · obtain ⟨w, _, e⟩ := hIU x (hIoo ⟨h1, h2⟩)
      rw [← show pt w = f (pt (cis x)) from e]
      exact OnePoint.coe_ne_infty w
  have hbd := fun x hx => circ_lim hf.2 (hfin x hx)
  have hqU : ∀ x ∈ Ioo a b, q x ∈ points U := fun x hx => by
    obtain ⟨w, hw, e⟩ := hIU x (hIoo hx)
    have := (hbd x (Ioo_subset_Icc_self hx)).2.trans (show pt w = f (pt (cis x)) from e).symm
    have he : q x = w := OnePoint.coe_injective this
    rw [he]; exact hw
  have hqE : ∀ x ∈ Ioo a b, q x ∉ points E := fun x hx hE => by
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hf.1.2.2.1.surjOn (⟨_, hE, rfl⟩ : pt (q x) ∈ onSphere E)
    rw [(hbd x (Ioo_subset_Icc_self hx)).2] at e
    have hcis : pt (cis x) ∈ closure disc := by
      refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, ?_, rfl⟩
      show _ ∈ closure (ball (0 : ℂ) 1)
      rw [closure_ball _ one_ne_zero]
      exact sphere_subset_closedBall (MoT.S05M3.exp_sphere x)
    have h1 : z = cis x := OnePoint.coe_injective (hinj (subset_closure ⟨z, hz, rfl⟩) hcis e)
    have h2 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    rw [h1, norm_cis] at h2
    exact lt_irrefl _ h2
  have hqlim : ∀ x ∈ Icc a b, Tendsto q (𝓝[H] (x : ℂ)) (𝓝 (q x)) := fun x hx =>
    (hbd x hx).1.tendsto.mono_left (nhdsWithin_mono _ fun z hz => (show 0 < z.im from hz).le)
  have hqd : DifferentiableOn ℂ q H :=
    hFc.1.comp (by fun_prop) fun _ hz => MoT.S05M3.exp_ball hz
  have hqH : ∀ z ∈ H, q z ∈ points E := fun z hz => hFc.2.mapsTo (MoT.S05M3.exp_ball hz)
  -- half-balls on which `q` has values in `V`
  have hball : ∀ x ∈ Ioo a b, ∃ s > 0, s ≤ 1 ∧ (∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) s → y ∈ Ioo a b) ∧
      MapsTo q (H ∩ ball (x : ℂ) s) (points V) := by
    intro x hx
    obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.1
      ((hqlim x (Ioo_subset_Icc_self hx)).eventually (U.isOpen.mem_nhds (hqU x hx)))
    obtain ⟨η, hη, he⟩ := Metric.isOpen_iff.1 isOpen_Ioo x hx
    refine ⟨min (min δ η) 1, lt_min (lt_min hδ hη) one_pos, min_le_right _ _, fun y hy => he ?_,
      fun z hz => ⟨hd ⟨?_, hz.1⟩, hqH z hz.1⟩⟩
    · rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real] at hy
      exact mem_ball.2 (hy.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    · exact ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz.2
  have hhb : ∀ (y : ℝ) (x s : ℝ), (y : ℂ) ∈ ball (x : ℂ) s → ∀ᶠ z in 𝓝[H] (y : ℂ), z ∈ H ∩ ball (x : ℂ) s :=
    fun y x s hy => inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hy))
  have hneb : ∀ y : ℝ, (𝓝[H] (y : ℂ)).NeBot := fun y =>
    mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_H y)
  -- a rational point of the component at the arc
  obtain ⟨t0, ht0⟩ := nonempty_Ioo.2 hab
  obtain ⟨s0, hs0, -, -, hm0⟩ := hball t0 ht0
  obtain ⟨z0, hz0⟩ := (hhb t0 t0 s0 (mem_ball_self hs0)).exists
  obtain ⟨c, hc⟩ := MoT.S05M2.cpt V (q z0) |>.isOpen |> dense_rpt.exists_mem_open <|
    ⟨q z0, mem_connectedComponentIn (hm0 hz0)⟩
  have hcV : rpt c ∈ points V := connectedComponentIn_subset _ _ hc
  set W := MoT.S05M2.cpt V (rpt c) with hW
  have hWe : points W = connectedComponentIn (points V) (q z0) := (connectedComponentIn_eq hc).symm
  have hcomp : ∀ (x s : ℝ), MapsTo q (H ∩ ball (x : ℂ) s) (points V) →
      ∀ z ∈ H ∩ ball (x : ℂ) s, q z ∈ points W → MapsTo q (H ∩ ball (x : ℂ) s) (points W) := by
    intro x s hm z hz hzW w hw
    have h1 : IsPreconnected (q '' (H ∩ ball (x : ℂ) s)) :=
      (halfball_conn x s).image q (hqd.continuousOn.mono inter_subset_left)
    have h2 := h1.subset_connectedComponentIn ⟨z, hz, rfl⟩ hm.image_subset
    show q w ∈ connectedComponentIn (points V) (rpt c)
    rw [connectedComponentIn_eq (show q z ∈ connectedComponentIn (points V) (rpt c) from hzW)]
    exact h2 ⟨w, hw, rfl⟩
  have hall : ∀ x ∈ Ioo a b, ∀ᶠ z in 𝓝[H] (x : ℂ), q z ∈ points W := by
    intro x hx
    have hiff : (∀ᶠ z in 𝓝[H] (t0 : ℂ), q z ∈ points W) ↔ ∀ᶠ z in 𝓝[H] (x : ℂ), q z ∈ points W := by
      refine isPreconnected_Ioo.induction₂ (s := Ioo a b)
        (fun x y => (∀ᶠ z in 𝓝[H] (x : ℂ), q z ∈ points W) ↔ ∀ᶠ z in 𝓝[H] (y : ℂ), q z ∈ points W)
        ?_ (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h1 => h1.symm) ht0 hx
      intro y hy
      obtain ⟨s, hs, -, -, hm⟩ := hball y hy
      have h1 : ∀ᶠ y' : ℝ in 𝓝 y, (y' : ℂ) ∈ ball (y : ℂ) s :=
        (Complex.continuous_ofReal.tendsto y).eventually (ball_mem_nhds _ hs)
      have h2 : ∀ y1 y2 : ℝ, (y1 : ℂ) ∈ ball (y : ℂ) s → (y2 : ℂ) ∈ ball (y : ℂ) s →
          (∀ᶠ z in 𝓝[H] (y1 : ℂ), q z ∈ points W) → ∀ᶠ z in 𝓝[H] (y2 : ℂ), q z ∈ points W := by
        intro y1 y2 hy1 hy2 h3
        obtain ⟨z, hz, hzW⟩ := ((hhb y1 y s hy1).and h3).exists
        exact (hhb y2 y s hy2).mono fun w hw => hcomp y s hm z hz hzW hw
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1] with y' hy'
      exact ⟨h2 _ _ (mem_ball_self hs) hy', h2 _ _ hy' (mem_ball_self hs)⟩
    refine hiff.1 ?_
    exact (hhb t0 t0 s0 (mem_ball_self hs0)).mono fun w hw => hcomp t0 s0 hm0 z0 hz0
      (hWe ▸ mem_connectedComponentIn (hm0 hz0)) hw
  have hne : (points U)ᶜ.Nonempty :=
    ⟨q a, (frontier_value hU.2 hIa).2 _ (hbd a (left_mem_Icc.2 hab.le)).2⟩
  have hD : Disky V (rpt c) := disky_inter (simply hU.1) (simply ⟨f, hf.1⟩) hne hcV
  obtain ⟨hr1, hr2, hr3⟩ := MoT.S05M2.rinv_spec hD
  have hR := (MoT.S05M2.rmap_isNorm hD).1
  have hfree : ∀ x ∈ Ioo a b, ∃ s, (∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) s → y ∈ Ioo a b) ∧
      Free (points W) (rmap V (rpt c)) (rinv V (rpt c)) q x s := by
    intro x hx
    obtain ⟨s, hs, hs1, hsI, hm⟩ := hball x hx
    obtain ⟨z, hz, hzW⟩ := ((hhb x x s (mem_ball_self hs)).and (hall x hx)).exists
    refine ⟨s, hsI, hs, hR.1.continuousOn, hR.2.mapsTo, hr1.2.mapsTo, hr3, hr1.1,
      hqd.mono inter_subset_left, hcomp x s hm z hz hzW, fun z hz w hw e => ?_,
      fun y hy => hqlim y (Ioo_subset_Icc_self (hsI y hy)), fun y hy hyW =>
        hqE y (hsI y hy) (connectedComponentIn_subset _ _ hyW).2⟩
    refine MoT.S05M3.exp_inj (hFc.2.injOn (MoT.S05M3.exp_ball hz.1) (MoT.S05M3.exp_ball hw.1) e) ?_
    have h2 : ‖z - w‖ < 2 := by
      rw [← dist_eq_norm]
      calc dist z w ≤ dist z x + dist w x := dist_triangle_right _ _ _
        _ < 1 + 1 := add_lt_add ((mem_ball.1 hz.2).trans_le hs1) ((mem_ball.1 hw.2).trans_le hs1)
        _ = 2 := by norm_num
    have h3 := (Complex.abs_re_le_norm (z - w)).trans_lt h2
    rw [Complex.sub_re] at h3
    linarith [Real.pi_gt_three]
  have hpe : ContinuousOn (extendFrom H fun z => rinv V (rpt c) (q z)) (Complex.ofReal '' Ioo a b) := by
    refine continuousOn_extendFrom ?_ ?_
    · rintro _ ⟨x, _, rfl⟩; exact mem_closure_H x
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨s, _, hs⟩ := hfree x hx
      exact ⟨_, hs.prime.2.1⟩
  have harc : ArcData (points U) (rmap V (rpt c)) (pe (rinv V (rpt c)) q) (fun x => q x) a b :=
    { ab := hab
      open_U := U.isOpen
      ne := hne
      cont := hR.1.continuousOn
      sph := fun x hx => by obtain ⟨s, _, hs⟩ := hfree x hx; exact hs.prime.1
      cont_γ := hpe.comp Complex.continuous_ofReal.continuousOn fun x hx => ⟨x, hx, rfl⟩
      lim := fun x hx => by obtain ⟨s, _, hs⟩ := hfree x hx; exact hs.prime.2.2.1
      inU := hqU
      cont_q := fun x hx => ContinuousWithinAt.comp (g := q) (f := fun r : ℝ => (r : ℂ))
        (t := {z : ℂ | 0 ≤ z.im}) (hbd x hx).1
        Complex.continuous_ofReal.continuousWithinAt fun y _ => by
          show 0 ≤ (y : ℂ).im
          simp
      left := (frontier_value hU.2 hIa).2 _ (hbd a (left_mem_Icc.2 hab.le)).2
      right := (frontier_value hU.2 hIe).2 _ (hbd b (right_mem_Icc.2 hab.le)).2
      opn := fun x hx => by
        obtain ⟨s, hsI, hs⟩ := hfree x hx
        exact hs.prime.2.2.2.mono fun ζ ⟨y, hy, e⟩ => ⟨y, hsI y hy, e⟩ }
  obtain ⟨θ, h1, h2, h3⟩ := harc.exists_test
  exact ⟨c, θ, hD, ⟨h1, h2⟩, h3⟩

end CriticalFK.P1132
