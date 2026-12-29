import CriticalFK.P1132Geom
import CriticalFK.P208CutLayer
import CriticalFK.P201Dir

/-! Rational codes of an arc of prime ends when the second domain is a physical
side of a wall. The side may contain the pole; the chart is finite near the arc
because its boundary values there lie in the bounded parent. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint Metric
open MoT.S05M2 (rpt Disky rmap rinv)
open MoT.S05M3 (circ)
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical
namespace CriticalFK.P1184
open P1132

/-- The chart in the angular coordinate, with values on the sphere. -/
theorem sph_lim {f : SphereMap} (hf : ContinuousOn f (closure disc)) (x : ℝ) :
    Tendsto (fun z : ℂ => f (pt (Complex.exp (z * Complex.I)))) (𝓝[H] (x : ℂ))
      (𝓝 (f (pt (cis x)))) := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hcl : ∀ z : ℂ, 0 ≤ z.im → pt (Complex.exp (z * Complex.I)) ∈ closure disc := fun z hz => by
    refine image_closure_subset_closure_image hpt ⟨_, ?_, rfl⟩
    show _ ∈ closure (ball (0 : ℂ) 1)
    rw [closure_ball _ one_ne_zero]
    exact MoT.S05M3.exp_closed hz
  have h1 : ContinuousWithinAt (fun z : ℂ => pt (Complex.exp (z * Complex.I)))
      {z : ℂ | 0 ≤ z.im} (x : ℂ) :=
    (hpt.comp (by fun_prop : Continuous fun z : ℂ => Complex.exp (z * Complex.I))).continuousWithinAt
  have h2 : ContinuousWithinAt (fun z : ℂ => f (pt (Complex.exp (z * Complex.I))))
      {z : ℂ | 0 ≤ z.im} (x : ℂ) :=
    ContinuousWithinAt.comp (hf _ (hcl x (by simp))) h1 fun z hz => hcl z hz
  exact h2.tendsto.mono_left (nhdsWithin_mono _ fun z (hz : 0 < z.im) => hz.le)

/-- The complements of the two domains are connected and meet in the endpoint of
the arc, so every component of the intersection is simply connected. -/
theorem disky_side {U E : Window} (hU : S43.BoundedDisk U) (hEc : IsConnected (points E)ᶜ)
    {p : ℂ} {x : Sph} (hp : pt p = x) (hx : x ∈ frontier (onSphere U)) (hpE : p ∉ points E)
    {c : ℂ} (hc : c ∈ points (U ⊓ E)) : Disky (U ⊓ E) c := by
  have hpU : p ∉ points U := (frontier_value hU.2 hx).2 p hp
  have hUc : IsConnected (points U)ᶜ := (P201.dirichlet_iff1.1 hU).2.2
  have he : (points (U ⊓ E))ᶜ = (points U)ᶜ ∪ (points E)ᶜ := compl_inter _ _
  have hVc : IsPreconnected (points (U ⊓ E))ᶜ := by
    rw [he]; exact hUc.isPreconnected.union p hpU hpE hEc.isPreconnected
  refine ⟨hc, Lib.N30_2Fin.isSimplyConnected_component (U ⊓ E).isOpen ⟨p, fun h => hpU h.1⟩
    (fun z hz hb => ?_) hc, fun h => ?_⟩
  · replace hb : Bornology.IsBounded (connectedComponentIn (points (U ⊓ E))ᶜ z) := hb
    rw [hVc.connectedComponentIn hz] at hb
    have h1 : Bornology.IsBounded (points U)ᶜ := hb.subset (by rw [he]; exact subset_union_left)
    refine NormedSpace.unbounded_univ ℝ ℂ ?_
    rw [← union_compl_self (points U)]
    exact hU.2.union h1
  · exact hpU (connectedComponentIn_subset _ _ (h.symm ▸ mem_univ p : p ∈ _)).1

/-- **Rational codes exist for a physical side**, which may contain the pole. -/
theorem exists_code_side {U E : Window} {S : Set Sph} (hU : S43.BoundedDisk U)
    (hE : points E = pt ⁻¹' S) (hEc : IsConnected (points E)ᶜ)
    (h : P801.ProperBoundaryComponent (onSphere U) S) :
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
  have hqE : ∀ x ∈ Ioo a b, q x ∉ points E := fun x hx hxE => by
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hf.1.2.2.1.surjOn (hE.subset hxE : pt (q x) ∈ S)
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
  -- half-balls on which the chart has values in `U`; it is finite there
  have hball : ∀ x ∈ Ioo a b, ∃ s > 0, s ≤ 1 ∧ (∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) s → y ∈ Ioo a b) ∧
      MapsTo q (H ∩ ball (x : ℂ) s) (points V) ∧
      ∀ z ∈ H ∩ ball (x : ℂ) s, f (pt (Complex.exp (z * Complex.I))) = pt (q z) := by
    intro x hx
    have hUo : IsOpen (onSphere U) := P38.sphereWindow_isOpen U
    obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.1
      ((sph_lim hf.2 x).eventually (hUo.mem_nhds (hIU x (hIoo hx))))
    obtain ⟨η, hη, he⟩ := Metric.isOpen_iff.1 isOpen_Ioo x hx
    have key : ∀ z ∈ H ∩ ball (x : ℂ) (min (min δ η) 1),
        q z ∈ points U ∧ f (pt (Complex.exp (z * Complex.I))) = pt (q z) := by
      intro z hz
      obtain ⟨w, hw, e⟩ := hd ⟨ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz.2, hz.1⟩
      have e : pt w = f (pt (Complex.exp (z * Complex.I))) := e
      have h1 : q z = w := by
        show value (f (pt (Complex.exp (z * Complex.I)))) = w
        rw [← e]; rfl
      exact ⟨h1 ▸ hw, by rw [← e, h1]⟩
    refine ⟨min (min δ η) 1, lt_min (lt_min hδ hη) one_pos, min_le_right _ _, fun y hy => he ?_,
      fun z hz => ⟨(key z hz).1, hE.symm.subset ?_⟩, fun z hz => (key z hz).2⟩
    · rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real] at hy
      exact mem_ball.2 (hy.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    · show pt (q z) ∈ S
      rw [← (key z hz).2]
      exact hf.1.2.2.1.mapsTo ⟨_, MoT.S05M3.exp_ball hz.1, rfl⟩
  have hqd : ∀ (x s : ℝ), (∀ z ∈ H ∩ ball (x : ℂ) s,
      f (pt (Complex.exp (z * Complex.I))) = pt (q z)) → DifferentiableOn ℂ q (H ∩ ball (x : ℂ) s) := by
    intro x s hs z hz
    have h1 : DifferentiableAt ℂ F (Complex.exp (z * Complex.I)) :=
      hf.1.2.2.2.2 _ ⟨_, MoT.S05M3.exp_ball hz.1, rfl⟩ (by
        rw [hs z hz]; exact OnePoint.coe_ne_infty _)
    exact (h1.comp z (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (z * Complex.I)) z)).differentiableWithinAt
  have hhb : ∀ (y : ℝ) (x s : ℝ), (y : ℂ) ∈ ball (x : ℂ) s → ∀ᶠ z in 𝓝[H] (y : ℂ), z ∈ H ∩ ball (x : ℂ) s :=
    fun y x s hy => inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hy))
  have hneb : ∀ y : ℝ, (𝓝[H] (y : ℂ)).NeBot := fun y =>
    mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_H y)
  -- a rational point of the component at the arc
  obtain ⟨t0, ht0⟩ := nonempty_Ioo.2 hab
  obtain ⟨s0, hs0, -, -, hm0, hp0⟩ := hball t0 ht0
  obtain ⟨z0, hz0⟩ := (hhb t0 t0 s0 (mem_ball_self hs0)).exists
  obtain ⟨c, hc⟩ := MoT.S05M2.cpt V (q z0) |>.isOpen |> dense_rpt.exists_mem_open <|
    ⟨q z0, mem_connectedComponentIn (hm0 hz0)⟩
  have hcV : rpt c ∈ points V := connectedComponentIn_subset _ _ hc
  set W := MoT.S05M2.cpt V (rpt c) with hW
  have hWe : points W = connectedComponentIn (points V) (q z0) := (connectedComponentIn_eq hc).symm
  have hcomp : ∀ (x s : ℝ), MapsTo q (H ∩ ball (x : ℂ) s) (points V) →
      (∀ z ∈ H ∩ ball (x : ℂ) s, f (pt (Complex.exp (z * Complex.I))) = pt (q z)) →
      ∀ z ∈ H ∩ ball (x : ℂ) s, q z ∈ points W → MapsTo q (H ∩ ball (x : ℂ) s) (points W) := by
    intro x s hm hp z hz hzW w hw
    have h1 : IsPreconnected (q '' (H ∩ ball (x : ℂ) s)) :=
      (halfball_conn x s).image q (hqd x s hp).continuousOn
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
      obtain ⟨s, hs, -, -, hm, hp⟩ := hball y hy
      have h1 : ∀ᶠ y' : ℝ in 𝓝 y, (y' : ℂ) ∈ ball (y : ℂ) s :=
        (Complex.continuous_ofReal.tendsto y).eventually (ball_mem_nhds _ hs)
      have h2 : ∀ y1 y2 : ℝ, (y1 : ℂ) ∈ ball (y : ℂ) s → (y2 : ℂ) ∈ ball (y : ℂ) s →
          (∀ᶠ z in 𝓝[H] (y1 : ℂ), q z ∈ points W) → ∀ᶠ z in 𝓝[H] (y2 : ℂ), q z ∈ points W := by
        intro y1 y2 hy1 hy2 h3
        obtain ⟨z, hz, hzW⟩ := ((hhb y1 y s hy1).and h3).exists
        exact (hhb y2 y s hy2).mono fun w hw => hcomp y s hm hp z hz hzW hw
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1] with y' hy'
      exact ⟨h2 _ _ (mem_ball_self hs) hy', h2 _ _ hy' (mem_ball_self hs)⟩
    refine hiff.1 ?_
    exact (hhb t0 t0 s0 (mem_ball_self hs0)).mono fun w hw => hcomp t0 s0 hm0 hp0 z0 hz0
      (hWe ▸ mem_connectedComponentIn (hm0 hz0)) hw
  have hqa : q a ∉ points E := fun h => by
    have h1 : pt (q a) ∈ S := hE.subset h
    rw [(hbd a (left_mem_Icc.2 hab.le)).2] at h1
    exact P205.disc_out hf (norm_cis a) h1
  have hne : (points U)ᶜ.Nonempty :=
    ⟨q a, (frontier_value hU.2 hIa).2 _ (hbd a (left_mem_Icc.2 hab.le)).2⟩
  have hD : Disky V (rpt c) := disky_side hU hEc (hbd a (left_mem_Icc.2 hab.le)).2 hIa hqa hcV
  obtain ⟨hr1, hr2, hr3⟩ := MoT.S05M2.rinv_spec hD
  have hR := (MoT.S05M2.rmap_isNorm hD).1
  have hfree : ∀ x ∈ Ioo a b, ∃ s, (∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) s → y ∈ Ioo a b) ∧
      Free (points W) (rmap V (rpt c)) (rinv V (rpt c)) q x s := by
    intro x hx
    obtain ⟨s, hs, hs1, hsI, hm, hp⟩ := hball x hx
    obtain ⟨z, hz, hzW⟩ := ((hhb x x s (mem_ball_self hs)).and (hall x hx)).exists
    refine ⟨s, hsI, hs, hR.1.continuousOn, hR.2.mapsTo, hr1.2.mapsTo, hr3, hr1.1,
      hqd x s hp, hcomp x s hm hp z hz hzW, fun z hz w hw e => ?_,
      fun y hy => hqlim y (Ioo_subset_Icc_self (hsI y hy)), fun y hy hyW =>
        hqE y (hsI y hy) (connectedComponentIn_subset _ _ hyW).2⟩
    refine MoT.S05M3.exp_inj (OnePoint.coe_injective (hf.1.2.2.1.injOn
      ⟨_, MoT.S05M3.exp_ball hz.1, rfl⟩ ⟨_, MoT.S05M3.exp_ball hw.1, rfl⟩
      ((hp z hz).trans ((congrArg pt e).trans (hp w hw).symm)))) ?_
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

#print axioms exists_code_side
end CriticalFK.P1184
