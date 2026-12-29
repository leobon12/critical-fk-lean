import CriticalFK.P1992Rim
import CriticalFK.P1991Frame
import CriticalFK.P223Share

/-! P1992, **the central ring begins at the same place** (`P1622.SameStart`), deterministic part. The central loop lies in W, so it is the rim of both roots and the shared ends give source, all
targets and the touching point of each root; turns on the rim are the same by `rim_moved`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1992
open S10 S11 K13 P231 P1832 P1853 P1864 P1855 P1551
open S04 (DiskAut autMap boundaryCircle lengthTurn)
open P1998 (MovedEnds seen reframe)

variable {r r' : Tour}

/-- The roots go to the roots. -/
theorem root_match {f : Sph ≃ₜ Sph} (h : Sound r) (h' : Sound r') (hM : Matched f r r') {n n' : ℕ} {b : Bool} (hn : IsRoot r.2.1 b n) (hn' : IsRoot r'.2.1 b n') :
    region r' n' = f '' region r n := by
  obtain ⟨W, t, x1, x2, x3, x4, x5, x6⟩ := root_full h.fine.seen hn (centred h.fine.shown)
  obtain ⟨W', t', y1, y2, y3, y4, y5, y6⟩ := root_full h'.fine.seen hn' (centred h'.fine.shown)
  obtain ⟨X, z1, z2, z3⟩ := hM.carry h.fine.seen x1
  obtain rfl := wall_one h'.fine.seen z1 y1 (by rw [z2, x4, y4, hM.centre])
  have ht : t' = t := by
    refine ((P209.side_cases t t').resolve_right fun k => ?_)
    have q1 := P1827.zero4_opp y2 t
    rw [← k, y5, (z3 t).2, x5] at q1
    exact iff_not_self q1
  subst ht
  rw [y3, x3, (z3 _).1]

/-- The rim of a root is the central loop. -/
theorem root_rim (h : Rimmed r) {n : ℕ} {b : Bool} (hn : IsRoot r.2.1 b n) {v : ℂ} (hv : v ∈ boundaryCircle) : (quantum r.2.1 n).embed v ∈ centreOf r := by
  obtain ⟨W, t, x1, x2, x3, x4, -, -⟩ := root_full h.sound.fine.seen hn (centred h.sound.fine.shown)
  have hW := P202.valid_of (h.sound.fine.seen.nice.valid false) x1
  have hc := P1863.circle_closed hv
  have cB : closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  have h1 : (quantum r.2.1 n).embed v ∈ closure (region r n) := by
    have : (quantum r.2.1 n).embed v ∈ (quantum r.2.1 n).embed '' closure IGBlueprint.D := ⟨v, by rw [cB]; exact hc, rfl⟩
    exact image_closure_subset_closure_image (quantum r.2.1 n).continuous_embed this
  have h2 : (quantum r.2.1 n).embed v ∉ region r n := by
    rintro ⟨u, hu, e⟩
    have hu' : u ∈ Metric.ball (0 : ℂ) 1 := hu
    have := P1863.embed_inj h.tour.charts hn.1 (Metric.ball_subset_closedBall hu') hc e
    rw [this, mem_ball_zero_iff, show ‖v‖ = 1 from hv] at hu'
    exact lt_irrefl _ hu'
  rw [x3] at h1 h2
  rw [(P1964.side_frontier hW t).2, x4] at h1
  exact h1.resolve_left h2

/-- Same signed field, same number of the central wall: same roots. -/
theorem root_same {σ σ' : Slice} (h1 : σ'.1.1 = σ.1.1) (h2 : σ'.1.2.2.1 = σ.1.2.2.1) (b : Bool) : rootCaller σ' b = rootCaller σ b := by
  obtain ⟨⟨J, L, c, q⟩, e⟩ := σ
  obtain ⟨⟨J', L', c', q'⟩, e'⟩ := σ'
  dsimp only at h1 h2
  subst h1 h2
  rfl

/-- If all targets lie in V, the list in V is the list. -/
theorem localTarget_all {σ : P598.Slice} {n : ℕ} {V : Window} (h : ∀ i, S11.targetPoint (P598.alone σ) 0 n i ∈ onSphere V) (k : ℕ) :
    P598.localTarget σ n V k = some (S11.targetPoint (P598.alone σ) 0 n k) := by
  have e : ∀ i : ℕ, ((List.range i).filter fun l => decide (S11.targetPoint (P598.alone σ) 0 n l ∈ onSphere V)).length = i := fun i => by
    rw [List.filter_eq_self.2 fun l _ => by simp [h l], List.length_range]
  have hx : ∃ i, S11.targetPoint (P598.alone σ) 0 n i ∈ onSphere V ∧
      ((List.range i).filter fun l => decide (S11.targetPoint (P598.alone σ) 0 n l ∈ onSphere V)).length = k := ⟨k, h k, e k⟩
  unfold P598.localTarget
  rw [dite_eq_left hx]
  have := hx.choose_spec.2
  rw [e] at this
  rw [this]

/-- The label of a fresh visit at time 0. -/
theorem label_fresh (h : P1863.GoodTour r) {V : Visit} (m : Met r.2.1 V.caller) (hg : V.goal = 0) (h0 : V.start = 0) (i : ℕ) :
    V.label r.2.1 i = Int.fract (V.sourceNumber r.2.1 + lengthTurn (rim r.2.1 V.caller) (source r.2.1 V.caller) (target r.2.1 V.caller i)) := by
  obtain ⟨s, hs, H⟩ := h.length m
  obtain ⟨h1, h2⟩ := P1863.spot_start h m hg h0 hs H i
  unfold Visit.label
  rw [h1]
  simp only
  rw [h2, mul_div_cancel_left₀ _ hs.ne']

/-- **Ends of a root**: if the central loop lies in V, source and all targets are shared. -/
theorem root_ends {z a : ℂ} (ha : a ≠ 0) {V O : Window} {k : ℕ} (h : Rimmed r) (h' : Rimmed r') (E : MovedEnds z a V O k r.2 r'.2)
    (hM : Matched (P1991.move z a ha).symm r r') (hV : centreOf r' ⊆ onSphere V) {n n' : ℕ} {b : Bool} (hn : IsRoot r.2.1 b n) (hn' : IsRoot r'.2.1 b n')
    (en : n = rootCaller r.2.1 b) (en' : n' = rootCaller r'.2.1 b) :
    P1991.move z a ha ((quantum r'.2.1 n').embed (source r'.2.1 n')) = (quantum r.2.1 n).embed (source r.2.1 n) ∧
      ∀ i, P1991.move z a ha ((quantum r'.2.1 n').embed (target r'.2.1 n' i)) = (quantum r.2.1 n).embed (target r.2.1 n i) := by
  have hR := root_match h.sound h'.sound hM hn hn'
  have hP : P1998.Partner z a r.2 r'.2 n n' := by
    unfold P1998.Partner
    split_ifs with h0
    · have hr := E.root
      rw [ite_eq_left h0] at hr
      obtain ⟨rfl, rfl⟩ := h0
      have e2 : r'.2.1.1.1 = r.2.1.1.1 := E.field.trans (congrArg Prod.snd (P701.zoom_id (r.2.1.1.2.1,r.2.1.1.1) 0))
      rw [en, en']; exact root_same e2 hr b
    · refine ⟨true, ?_, ?_⟩
      · have := lead_zero h.sound.fine.seen hn.1 hn.2.1
        unfold Lead at this; rw [decide_eq_true hn.2.1] at this; exact this
      · have := lead_zero h'.sound.fine.seen hn'.1 hn'.2.1
        unfold Lead at this; rw [decide_eq_true hn'.2.1, hR, Homeomorph.image_symm, P1991.move_coe] at this; exact this
  have centre : ∀ x ∈ centreOf r, x ∈ onSphere (seen z a V) := fun x hx => by
    have h1 : (P1991.move z a ha).symm x ∈ onSphere V := hV (by rw [hM.centre]; exact ⟨x, hx, rfl⟩)
    obtain ⟨w, hw, e⟩ := h1
    refine ⟨z + a * w, ?_, ?_⟩
    · show a⁻¹ * (z + a * w - z) ∈ (V : Set ℂ)
      rw [add_sub_cancel_left, inv_mul_cancel_left₀ ha]; exact hw
    · have e2 := (P1991.move z a ha).symm_apply_eq.1 e.symm
      rw [e2, P1991.move_apply]; rfl
  have t1 : ∀ i, S11.targetPoint (P598.alone r.2.1) 0 n i ∈ onSphere (seen z a V) := fun i => centre _ (root_rim h hn (h.tour.target_mem hn.1 i))
  have t2 : ∀ i, S11.targetPoint (P598.alone r'.2.1) 0 n' i ∈ onSphere V := fun i => hV (root_rim h' hn' (h'.tour.target_mem hn'.1 i))
  have s1 : S11.sourcePoint (P598.alone r.2.1) 0 n ∈ onSphere (seen z a V) := centre _ (root_rim h hn (h.tour.source_mem hn.1))
  rw [P1991.move_coe]
  by_cases hI : S11.InternalCaller (caller r.2.1 n) (points (seen z a O))
  · exact E.inner n n' hn.1 hP hI
  · obtain ⟨w, hw, e⟩ := centre _ (root_rim h hn one_mem)
    have hf : w ∈ frontier (points (caller r.2.1 n).node.domain) :=
      P223.rim_point (P231.fits_slot (h.tour.charts.charts n hn.1)) (z := 1) one_mem e.symm
    have hX : S11.CrossingCaller (caller r.2.1 n) (points (seen z a V)) (points (seen z a O)) := by
      refine ⟨⟨w, .inl (.inl hf), hw⟩, ?_, hI⟩
      obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 (frontier_subset_closure hf) _ (seen z a V).isOpen hw
      exact ⟨y, y2, y1⟩
    obtain ⟨c1, c2⟩ := E.crossing n n' hn.1 hP hX
    refine ⟨c1 (.inl s1), fun i => ?_⟩
    have := c2 i
    rw [localTarget_all t1, localTarget_all t2] at this
    exact Option.some.inj this

/-- **The central ring begins at the same place.** -/
theorem start_match {z a : ℂ} (ha : a ≠ 0) {W V O U : Window} {k : ℕ} {τ : ℝ} (h : Rimmed r) (h' : Rimmed r') (hd : ST2.DistinctMarks r.1.2.1.1.1.2) (E : MovedEnds z a V O k r.2 r'.2)
    (hM : Matched (P1991.move z a ha).symm r r') (hWV : points W ⊆ points V) (hWU : points W ⊆ points U)
    (hL : restrictField U r'.2.1.1.2.1 = restrictField U (shift (MoT.S03F1.comp ⊤ (P1897.af z a) r.2.1.1.2.1) (2 * Real.log ‖a‖ + τ))) :
    P1622.SameStart (points W) (reframe z a r.1) r'.1 := by
  intro hW a' ha'
  have hC : centreOf r' ⊆ pt '' points W := by
    rw [hM.centre, centre_loop h.sound.fine.shown]
    refine Subset.trans (Eq.subset ?_) hW
    unfold I01.gaugeLoop
    rw [P38.loop_map_trace, P38.loop_map_trace, P1991.gauge_reframe ha r.1 hd]
    exact (image_comp (P1991.move z a ha).symm (I01.gaugeMap .marks r.1.2.1.1.1) _).symm
  have oV : centreOf r' ⊆ onSphere V := hC.trans (image_mono hWV)
  have oU : centreOf r' ⊆ onSphere U := hC.trans (image_mono hWU)
  obtain ⟨X, hX, hc⟩ := h.sound.fine.shown.tour
  obtain ⟨X', hX', hc'⟩ := h'.sound.fine.shown.tour
  -- both visits enter a root
  obtain ⟨b, p, u, u', e, e'⟩ : ∃ b p u u', (X a').Enters r.2.1 (rootCaller r.2.1 b) p u r.2.2 ∧ (X' a').Enters r'.2.1 (rootCaller r'.2.1 b) p u' r'.2.2 := by
    rcases ha' with rfl | rfl
    · exact ⟨true, _, _, _, hX.blue, hX'.blue⟩
    · exact ⟨false, _, _, _, hX.red, hX'.red⟩
  have hn : IsRoot r.2.1 b (X a').caller := e.caller ▸ hX.roots b
  have hn' : IsRoot r'.2.1 b (X' a').caller := e'.caller ▸ hX'.roots b
  obtain ⟨q1, q2⟩ := root_ends ha h h' E hM oV hn hn' e.caller e'.caller
  have hR := root_match h.sound h'.sound hM hn hn'
  rw [Homeomorph.image_symm] at hR
  obtain ⟨A, hA, hr⟩ := rim_moved h h' ha hn.1 hn'.1 hR hL fun v hv => oU (root_rim h' hn' hv)
  have o' : rim r'.2.1 (X' a').caller boundaryCircleᶜ = 0 := (h'.tour.charts.disks _ hn'.1).rim.1
  have turn : ∀ {x y : ℂ}, x ∈ boundaryCircle → y ∈ boundaryCircle →
      lengthTurn (rim r'.2.1 (X' a').caller) x y = lengthTurn (rim r.2.1 (X a').caller) (autMap A x) (autMap A y) := fun hx hy =>
    turn_moved (ENNReal.ofReal_pos.2 (Real.exp_pos τ)).ne' ENNReal.ofReal_ne_top hr o' hx hy
  have point : ∀ {x x' : ℂ}, x ∈ boundaryCircle → x' ∈ boundaryCircle →
      P1991.move z a ha ((quantum r'.2.1 (X' a').caller).embed x') = (quantum r.2.1 (X a').caller).embed x → autMap A x' = x := fun hx hx' hxx =>
    P1863.embed_inj h.tour.charts hn.1 (P1863.circle_closed (P88.autMap_circle A hx')) (P1863.circle_closed hx) ((hA _ (P1863.circle_closed hx')).symm.trans hxx)
  have m1 := h.tour.source_mem hn.1
  have m1' := h'.tour.source_mem hn'.1
  have ps := point m1 m1' q1
  have pt' := point e.circle e'.circle (by rw [e.caller, e'.caller, e.touch, e'.touch, P1991.move_apply]; exact E.spot)
  have hs : (X' a').sourceNumber r'.2.1 = (X a').sourceNumber r.2.1 := by
    unfold Visit.sourceNumber
    rw [ite_eq_left e.fresh, ite_eq_left e'.fresh, turn e'.circle m1', ps, pt']
  have hl : ∀ i, (X' a').label r'.2.1 i = (X a').label r.2.1 i := fun i => by
    rw [label_fresh h.tour hn.1 e.goal e.start, label_fresh h'.tour hn'.1 e'.goal e'.start, hs, turn m1' (h'.tour.target_mem hn'.1 i), ps,
      point (h.tour.target_mem hn.1 i) (h'.tour.target_mem hn'.1 i) (q2 i)]
  obtain ⟨⟨p, hp, S⟩, -⟩ := hc a'
  obtain ⟨⟨p', hp', S'⟩, -⟩ := hc' a'
  have g : P598.nodeAt (reframe z a r.1) a' = some p := hp
  have g' : P598.nodeAt r'.1 a' = some p' := hp'
  rw [g, g', Option.map_some, Option.map_some]
  refine congrArg some (Prod.ext (S'.source.trans (hs.trans S.source.symm)) (funext fun i => ?_))
  exact (S'.labels i).trans ((congrArg _ (hl i)).trans (S.labels i).symm)

end CriticalFK.P1992
