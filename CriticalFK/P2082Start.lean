import CriticalFK.P2082Side
import CriticalFK.P1996Match

/-! P2082, part 2 (deterministic): the first points of corresponding rings correspond. `kid_start`: the ring of a positive child begins where the trunk of its parent is at the birth; short passages of the
parent around the birth lie in W, so `Passages` carries them to y, and the child to the child with the same rim. `root_source`: the same for the start of the route of the root. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2082
open K13 P1832 P1855
open P598 (BornAt Passages SamePassage)
open P1996 (seenBy)
open P1998 (reframe)
open P2036 (nd)
open P2067 (Alive)
open P1552 (track life sideIx)

variable {r r' : Tour} {V V' : S12.Address → Visit}

/-! ### One surface -/

theorem trunk_mono {v : I01.SurfaceInput} {b : S12.Address} {s s' u u' : ℝ≥0} (hs : s ≤ s') (hu : u' ≤ u) : P598.trunk .marks v b s' u' ⊆ P598.trunk .marks v b s u :=
  iInter₂_mono fun _ _ => closure_mono (biUnion_mono (fun _ ⟨k, τ, c, h1, h2, h3, h4⟩ => ⟨k, τ, c, h1, hs.trans_lt h2, h3.trans_le hu, h4⟩) fun _ _ => subset_rfl)

theorem Good.alive (h : Good r V) {b : S12.Address} {u : ℝ≥0} (hu : Alive r.1 b u) : (((V b).start + u : ℝ≥0) : ℝ≥0∞) < life r.2 (V b).caller (V b).goal := by
  obtain ⟨q, h1, h2⟩ := hu
  cases Option.some.inj ((h.ready.at_nd b).symm.trans h1)
  exact (h.ready.alive b u).1 h2

theorem Good.trunk (h : Good r V) {b : S12.Address} {s u : ℝ≥0} (hsu : s < u) (hu : Alive r.1 b u) :
    P598.trunk .marks r.1 b s u = track r.2 (V b).caller (V b).goal '' Icc ((V b).start + s) ((V b).start + u) :=
  h.ready.trunk (fun a => (h.tour.nodes a).2.1) (fun a => (h.tour.nodes a).2.2) b hsu (h.alive hu)

theorem Good.cont (h : Good r V) {b : S12.Address} {τ : ℝ≥0} (hu : Alive r.1 b τ) : ContinuousAt (fun u : ℝ≥0 => track r.2 (V b).caller (V b).goal ((V b).start + u)) τ := by
  have hopen : IsOpen {u : ℝ≥0 | (u : ℝ≥0∞) < life r.2 (V b).caller (V b).goal} := isOpen_Iio.preimage ENNReal.continuous_coe
  exact ContinuousAt.comp (f := fun u : ℝ≥0 => (V b).start + u) ((P2036.track_cont (h.ready.run b)).continuousAt (hopen.mem_nhds (h.alive hu))) (by fun_prop)

theorem alive_nhds {v : I01.SurfaceInput} {b : S12.Address} {τ : ℝ≥0} (hu : Alive v b τ) : ∀ᶠ u in 𝓝 τ, Alive v b u := by
  obtain ⟨q, q1, q2⟩ := hu
  have : IsOpen {u : ℝ≥0 | (u : ℝ≥0∞) < P598.lifeOf q} := isOpen_Iio.preimage ENNReal.continuous_coe
  exact Filter.mem_of_superset (this.mem_nhds q2) fun u hu => ⟨q, q1, hu⟩

theorem trunk_core (h : Good r V) (b : S12.Address) (s u : ℝ≥0) : P598.trunk .marks r.1 b s u ⊆ K13.core r.1 b := by
  refine (iInter₂_subset (1 : ℝ) one_pos).trans (closure_minimal (iUnion₂_subset fun i _ => ?_) (by rw [h.core]; exact isClosed_closure))
  show K13.core r.1 (kid b i) ⊆ _
  rw [h.core, h.core]
  exact closure_minimal (h.nest.sub b i) isClosed_closure

/-- Signs of a visit, read in the tree. -/
theorem Good.signs (h : Good r V) (b : S12.Address) : (P598.nodeAt r.1 b).map P598.signOf = some ((V b).positive, (V b).up) := by
  rw [show P598.nodeAt r.1 b = some (nd r.1 b) from h.ready.at_nd b]
  exact congrArg some (h.ready.shows b).sign

/-- The birth of an address. -/
theorem birth (h : Good r V) (b : S12.Address) (n : ℕ) : ∃ k τ, BornAt r.1 b n k τ := by
  obtain ⟨⟨u, s⟩, hj, -⟩ := h.tour.tour.children b n
  obtain ⟨k, rfl⟩ : ∃ k, sideIx k = s := by cases s; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  refine ⟨k, u - (V b).start, (h.ready.born b n k _).2 ?_⟩
  rw [add_tsub_cancel_of_le (le_of_lt hj.1.2)]; exact hj

/-! ### The unit -/

theorem trunk_unit {t : ℝ} (ht : 0 < t) (v : I01.SurfaceInput) (b : S12.Address) (s u : ℝ≥0) :
    P598.trunk .marks (P1622.inUnit t v) b s u = P598.trunk .marks v b (t.toNNReal * s) (t.toNNReal * u) := by
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  have key : ∀ ε : ℝ, {i | ∃ k τ c, BornAt (P1622.inUnit t v) b i k τ ∧ s < τ ∧ τ < u ∧ P598.nodeAt (P1622.inUnit t v) (P598.kid b i) = some c ∧ P598.perimOf c < ε} =
      {i | ∃ k τ c, BornAt v b i k τ ∧ t.toNNReal * s < τ ∧ τ < t.toNNReal * u ∧ P598.nodeAt v (P598.kid b i) = some c ∧ P598.perimOf c < t * ε} := fun ε => by
    ext i
    constructor
    · rintro ⟨k, τ, c, h1, h2, h3, h4, h5⟩
      rw [P1996.node_unit] at h4
      obtain ⟨c₀, h6, rfl⟩ := Option.map_eq_some_iff.1 h4
      rw [P1996.perim_unit ht, inv_mul_lt_iff₀ ht] at h5
      exact ⟨k, _, c₀, (P1996.born_unit ht _ _ _ _ _).1 h1, mul_lt_mul_of_pos_left h2 hT, mul_lt_mul_of_pos_left h3 hT, h6, h5⟩
    · rintro ⟨k, τ, c, h1, h2, h3, h4, h5⟩
      rw [← P1996.time_back ht τ] at h1 h2 h3
      refine ⟨k, _, _, (P1996.born_unit ht _ _ _ _ _).2 h1, lt_of_mul_lt_mul_left h2 hT.le, lt_of_mul_lt_mul_left h3 hT.le, by rw [P1996.node_unit, h4]; rfl, ?_⟩
      rw [P1996.perim_unit ht, inv_mul_lt_iff₀ ht]; exact h5
  unfold P598.trunk
  simp only [key, P1996.core_unit]
  refine Subset.antisymm (subset_iInter₂ fun ε hε => ?_) (subset_iInter₂ fun ε hε => ?_)
  · refine (iInter₂_subset (t⁻¹ * ε) (mul_pos (inv_pos.2 ht) hε)).trans ?_
    rw [mul_inv_cancel_left₀ ht.ne']
  · exact iInter₂_subset (t * ε) (mul_pos ht hε)

/-! ### Two surfaces -/
section Two
variable {t : ℝ} (ht : 0 < t) {z a : ℂ} (ha : a ≠ 0) {W : Window}

include ht in
theorem trunk_seen (h : Good r V) (b : S12.Address) (s u : ℝ≥0) :
    P598.trunk .marks (seenBy t z a r.1) b (t.toNNReal⁻¹ * s) (t.toNNReal⁻¹ * u) = P1991.move z a ha ⁻¹' P598.trunk .marks r.1 b s u := by
  rw [trunk_unit ht, P1996.time_back ht, P1996.time_back ht, P1991.trunk_reframe ha h.marks, P1991.move_coe]

theorem core_seen (h : Good r V) (b : S12.Address) : P598.core .marks (seenBy t z a r.1) b = P1991.move z a ha ⁻¹' K13.core r.1 b := by
  rw [P1996.core_seen ha h.marks, P1991.move_coe]; rfl

theorem signs_seen (h : Good r V) (b : S12.Address) : (P598.nodeAt (seenBy t z a r.1) b).map P598.signOf = some ((V b).positive, (V b).up) := by
  rw [P1996.node_unit, Option.map_map, ← h.signs b]
  rfl

include ht in
/-- **A passage in W and its partner**, with the children. -/
theorem partner (h : Good r V) (h' : Good r' V') (hP : (seenBy t z a r.1,r'.1) ∈ Passages .marks (points W)) {b : S12.Address} {s u : ℝ≥0} (hsu : s < u) (hu : Alive r.1 b u)
    (hin : P1991.move z a ha ⁻¹' P598.trunk .marks r.1 b s u ⊆ pt '' points W) :
    ∃ a' s' u', s' < u' ∧ Alive r'.1 a' u' ∧ (s = 0 → s' = 0) ∧ (V' a').positive = (V b).positive ∧
      P598.trunk .marks r'.1 a' s' u' = P1991.move z a ha ⁻¹' P598.trunk .marks r.1 b s u ∧
      ∀ n k τ, s < τ → τ < u → BornAt r.1 b n k τ → ∃ i' τ', BornAt r'.1 a' i' k τ' ∧ s' < τ' ∧ τ' < u' ∧
        K13.core r'.1 (kid a' i') ∩ pt '' points W = P1991.move z a ha ⁻¹' K13.core r.1 (kid b n) ∩ pt '' points W ∧
        (V' (kid a' i')).positive = (V (kid b n)).positive ∧ (V' (kid a' i')).up = (V (kid b n)).up := by
  have hT : (0 : ℝ≥0) < t.toNNReal⁻¹ := inv_pos.2 (Real.toNNReal_pos.2 ht)
  obtain ⟨q, q1, q2⟩ := hu
  have hsu' := mul_lt_mul_of_pos_left hsu hT
  have n1 : P598.nodeAt (seenBy t z a r.1) b = some (I01.convertNode t q) := by
    rw [P1996.node_unit, show P598.nodeAt (reframe z a r.1) b = some q from q1]; rfl
  obtain ⟨a', s', p, p', e1, e2, e3, e4, -, e6, e7, e8, -⟩ := hP b _ _ _ n1 hsu' ((P1996.life_unit ht _ _).2 (by rw [P1996.time_back ht]; exact q2)) (by
    rw [trunk_seen ht ha h]; exact hin)
  have hs1 := h.signs b
  rw [← signs_seen (t := t) (z := z) (a := a) h b, e1] at hs1
  have hs2 := h'.signs a'
  rw [show P598.nodeAt r'.1 a' = some p' from e2, Option.map_some, ← e3] at hs2
  have hs3 := signs_seen (t := t) (z := z) (a := a) h b
  rw [e1, Option.map_some] at hs3
  have hs := Prod.mk.inj (Option.some.inj (hs2.symm.trans hs3))
  have hd : 0 < t.toNNReal⁻¹ * u - t.toNNReal⁻¹ * s := tsub_pos_of_lt hsu'
  refine ⟨a', s', s' + (t.toNNReal⁻¹ * u - t.toNNReal⁻¹ * s), lt_add_of_pos_right s' hd, ⟨p', e2, e6⟩, fun h0 => e4.1 (by rw [h0, mul_zero]), hs.1,
    e7.symm.trans (trunk_seen ht ha h b s u), fun n k τ h1 h2 hb => ?_⟩
  have h1' := mul_lt_mul_of_pos_left h1 hT
  have h2' := mul_lt_mul_of_pos_left h2 hT
  have hρ : 0 < t.toNNReal⁻¹ * τ - t.toNNReal⁻¹ * s := tsub_pos_of_lt h1'
  have hρ' : t.toNNReal⁻¹ * τ - t.toNNReal⁻¹ * s < t.toNNReal⁻¹ * u - t.toNNReal⁻¹ * s := tsub_lt_tsub_right_of_le h1'.le h2'
  obtain ⟨i', g1, -, -, g2, g3⟩ := (e8 _ k hρ hρ'.le).1 n (by
    rw [add_tsub_cancel_of_le h1'.le]
    exact (P1996.born_seen ht _ _ _ _).2 (by rw [P1996.time_back ht]; exact hb))
  refine ⟨i', _, g1, lt_add_of_pos_right s' hρ, add_lt_add_right hρ' s', ?_, ?_⟩
  · rw [core_seen ha h] at g2; exact g2.symm
  · have g4 := (h'.signs (kid a' i')).symm.trans (g3.symm.trans (signs_seen h _))
    exact Prod.mk.inj (Option.some.inj g4)

/-- The first point of a ring, and of a route. -/
def base (r : Tour) (W : Visit) : Sph := (quantum r.2.1 W.caller).embed W.touch
def start (r : Tour) (W : Visit) : Sph := (quantum r.2.1 W.caller).embed (source r.2.1 W.caller)

include ht in
/-- **The ring of a positive child begins at the same point**, and its cells agree in W. -/
theorem kid_start (h : Good r V) (h' : Good r' V') (hP : (seenBy t z a r.1,r'.1) ∈ Passages .marks (points W)) {b : S12.Address} {n : ℕ} {d' : S12.Address}
    (hp : (V (kid b n)).positive = true) (hp' : (V' d').positive = true) (h0 : d' ≠ []) (hL : loop r' (V' d') = P1991.move z a ha ⁻¹' loop r (V (kid b n)))
    (hin : loop r' (V' d') ⊆ pt '' points W) :
    P1991.move z a ha (base r' (V' d')) = base r (V (kid b n)) ∧ cell r' (V' d') = P1991.move z a ha ⁻¹' cell r (V (kid b n)) ∧ (V' d').up = (V (kid b n)).up := by
  set f := P1991.move z a ha with hf
  have oW : IsOpen (pt '' points W) := P223.open_on W
  obtain ⟨k, τ, hb⟩ := birth h b n
  have h0τ : 0 < τ := by obtain ⟨_, _, -, -, -, h, -⟩ := hb; exact h
  have hal : Alive r.1 b τ := by obtain ⟨p, _, h, -, -, -, h4, -⟩ := hb; exact ⟨p, h, h4⟩
  have pos : ∀ {r : Tour} {V : S12.Address → Visit}, Good r V → ∀ {c}, (V c).positive = true → ∃ p, P598.nodeAt r.1 c = some p ∧ p.2.1 = true := fun h c hc =>
    ⟨_, h.ready.at_nd c, (h.ready.signs c).1.trans hc⟩
  obtain ⟨c, c1, c2⟩ := pos h hp
  have hw := P2067.enters_kid h.facts h.tour hb c1 c2
  have hbase : base r (V (kid b n)) = track r.2 (V b).caller (V b).goal ((V b).start + τ) := hw.touch
  have hO : ∀ᶠ u in 𝓝 τ, f.symm (track r.2 (V b).caller (V b).goal ((V b).start + u)) ∈ pt '' points W := by
    refine (f.symm.continuous.continuousAt.comp (h.cont hal)).eventually_mem (oW.mem_nhds (hin ?_))
    rw [hL, mem_preimage]
    show f (f.symm _) ∈ _
    rw [f.apply_symm_apply]
    refine hbase.subst (motive := fun q => q ∈ loop r (V (kid b n))) (show base r (V (kid b n)) ∈ loop r (V (kid b n)) from ⟨_, hw.circle, rfl⟩)
  obtain ⟨l, r₀, ⟨l1, l2⟩, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, h0τ⟩ ⟨τ + 1, lt_add_one τ⟩).1 (hO.and (alive_nhds hal))
  -- what one short passage gives
  have key : ∀ s u, l < s → s < τ → τ < u → u < r₀ → f (base r' (V' d')) ∈ P598.trunk .marks r.1 b s u ∧ cell r' (V' d') = f ⁻¹' cell r (V (kid b n)) ∧ (V' d').up = (V (kid b n)).up := by
    intro s u h1 h2 h3 h4
    have hu : Alive r.1 b u := (hsub ⟨l1.trans h3, h4⟩).2
    obtain ⟨a', s', u', p1, p2, -, -, p3, p4⟩ := partner ht ha h h' hP (h2.trans h3) hu (by
      rw [h.trunk (h2.trans h3) hu]
      rintro y ⟨w, ⟨w1, w2⟩, hy⟩
      obtain ⟨w, rfl⟩ := exists_add_of_le (le_self_add.trans w1)
      have := (hsub ⟨h1.trans_le (le_of_add_le_add_left w1), (le_of_add_le_add_left w2).trans_lt h4⟩).1
      rw [hy] at this
      exact (f.symm_apply_apply y) ▸ this)
    obtain ⟨i', τ', q1, q2, q3, q4, q5, q6⟩ := p4 n k τ h2 h3 hb
    rw [hp] at q5
    obtain ⟨m1, m2⟩ := cell_match h h' f hp q5 oW (hL ▸ hin) q4
    have e : kid a' i' = d' := unique h' q5 hp' (m1.trans hL.symm) (iff_of_false (kid_ne a' i').1 h0)
    obtain ⟨c', c1', c2'⟩ := pos h' q5
    have hw' : P2067.Whole r'.2 (V' (kid a' i')) _ := P2067.enters_kid h'.facts h'.tour q1 c1' c2'
    rw [e] at hw' m2 q6
    refine ⟨?_, m2, q6⟩
    have : base r' (V' d') ∈ P598.trunk .marks r'.1 a' s' u' := by
      rw [h'.trunk p1 p2, show base r' (V' d') = _ from hw'.touch]
      exact mem_image_of_mem _ ⟨by gcongr, by gcongr⟩
    rw [p3] at this; exact this
  obtain ⟨s₀, a1, a2⟩ := exists_between l1
  obtain ⟨u₀, a3, a4⟩ := exists_between l2
  refine ⟨?_, (key s₀ u₀ a1 a2 a3 a4).2⟩
  rw [hbase]
  refine (P2067.track_only h.facts h.tour h0τ hal _).1 fun s u h1 h2 _ => ?_
  exact trunk_mono (le_max_left s s₀) (min_le_left u u₀) (key _ _ (a1.trans_le (le_max_right _ _)) (max_lt h1 a2) (lt_min h2 a3) ((min_le_right _ _).trans_lt a4)).1

include ht in
/-- **The route of the blue root starts at the same point.** -/
theorem root_source (h : Good r V) (h' : Good r' V') (hP : (seenBy t z a r.1,r'.1) ∈ Passages .marks (points W))
    (hC : cell r' (V' []) = P1991.move z a ha ⁻¹' cell r (V [])) (hL : loop r' (V' []) = P1991.move z a ha ⁻¹' loop r (V []))
    (hin : loop r' (V' []) ⊆ pt '' points W) : P1991.move z a ha (start r' (V' [])) = start r (V []) := by
  set f := P1991.move z a ha with hf
  have oW : IsOpen (pt '' points W) := P223.open_on W
  have st : ∀ {r : Tour} {V : S12.Address → Visit}, Good r V → start r (V []) = track r.2 (V []).caller (V []).goal ((V []).start + 0) := fun {r V} h => by
    have e := h.source (V []).caller (V []).goal (visit_met h.tour.tour [])
    rw [h.tour.tour.blue.start, add_zero]
    unfold track start
    rw [e]
  have hal : Alive r.1 [] 0 := ⟨_, h.ready.at_nd [], (h.ready.alive [] 0).2 (by rw [h.tour.tour.blue.start, add_zero]; exact (h.ready.run []).born)⟩
  have hP0 : start r (V []) ∈ loop r (V []) := ⟨_, h.rim.tour.source_mem (visit_met h.tour.tour []), rfl⟩
  have hq : f.symm (start r (V [])) ∈ loop r' (V' []) := by rw [hL, mem_preimage, f.apply_symm_apply]; exact hP0
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hO : ∀ᶠ u in 𝓝 (0 : ℝ≥0), f.symm (track r.2 (V []).caller (V []).goal ((V []).start + u)) ∈ pt '' points W :=
    (f.symm.continuous.continuousAt.comp (h.cont hal)).eventually_mem (oW.mem_nhds (hin (by rw [st h] at hq; exact hq)))
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 ((hO.and (alive_nhds hal)).and (Metric.tendsto_nhds.1 (h.cont hal) ε hε))
  obtain ⟨u, u1, u2⟩ : ∃ u : ℝ≥0, 0 < u ∧ (u : ℝ) < δ := ⟨⟨δ / 2, by positivity⟩, by exact_mod_cast half_pos hδ, half_lt_self hδ⟩
  have near : ∀ w ≤ u, dist w 0 < δ := fun w hw => by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg w.coe_nonneg]; exact (NNReal.coe_le_coe.2 hw).trans_lt u2
  have hu : Alive r.1 [] u := (hsub (near u le_rfl)).1.2
  obtain ⟨a', s', u', p1, p2, p0, pp, p3, p4⟩ := partner ht ha h h' hP u1 hu (by
    rw [h.trunk u1 hu]
    rintro y ⟨w, ⟨w1, w2⟩, hy⟩
    obtain ⟨w, rfl⟩ := exists_add_of_le (le_self_add.trans w1)
    have := (hsub (near w (le_of_add_le_add_left w2))).1.1
    rw [hy] at this
    exact (f.symm_apply_apply y) ▸ this)
  obtain rfl := p0 rfl
  rw [h.tour.tour.blue.positive] at pp
  have hqT : f.symm (start r (V [])) ∈ P598.trunk .marks r'.1 a' 0 u' := by
    rw [p3, mem_preimage, f.apply_symm_apply, h.trunk u1 hu, st h]
    exact mem_image_of_mem _ ⟨le_rfl, by gcongr⟩
  have hroot : a' = [] ∨ a' = [0] := by
    by_contra hn
    have n0 : a' ≠ [] := fun k => hn (.inl k)
    have n1 : a' ≠ [0] := fun k => hn (.inr k)
    obtain ⟨X, x, g1, g2, g3, g4, g5⟩ := wall h' pp
    have hq1 := trunk_core h' a' _ _ hqT
    rw [root_loop h' (.inl rfl)] at hq
    rw [h'.core, g3] at hq1
    refine disjoint_left.1 (far_loop h' pp n0 n1) hq ?_
    rw [g4, ← trace_of (P209.sides g2 x)]
    exact ⟨hq1, disjoint_left.1 g5 hq⟩
  have h1 : a' = [] := by
    refine hroot.resolve_right fun k => ?_
    subst k
    -- a child of the root which meets W would lie on both sides of the central loop
    have hq2 : f.symm (start r (V [])) ∈ f ⁻¹' P598.trunk .marks r.1 [] 0 u := by rw [← p3]; exact hqT
    have hq3 : start r (V []) ∈ closure (⋃ i ∈ {i | ∃ k τ c, BornAt r.1 [] i k τ ∧ 0 < τ ∧ τ < u ∧ P598.nodeAt r.1 (P598.kid [] i) = some c ∧ P598.perimOf c < 1},
        P598.core .marks r.1 (P598.kid [] i)) := by
      rw [mem_preimage, f.apply_symm_apply] at hq2
      exact mem_iInter₂.1 hq2 1 (mem_Ioi.2 one_pos)
    have oW' : IsOpen (f.symm ⁻¹' (pt '' points W)) := oW.preimage f.symm.continuous
    obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 hq3 _ oW' (hin hq)
    obtain ⟨i, ⟨k, τ, -, b1, b2, b3, -⟩, y3⟩ := mem_iUnion₂.1 y2
    obtain ⟨i', τ', -, -, -, q4, -⟩ := p4 i k τ b2 b3 b1
    have y4 : y ∈ closure (cell r (V (kid [] i))) := by rw [← h.core]; exact y3
    obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 y4 _ oW' y1
    have w3 : w ∈ closure (cell r (V [])) := h.nest.sub [] i w2
    obtain ⟨o, ⟨o1, o2⟩, o3⟩ := mem_closure_iff.1 w3 _ (oW'.inter (h.nest.opens (kid [] i))) ⟨w1, w2⟩
    have o4 : f.symm o ∈ cell r' (V' []) := by rw [hC, mem_preimage, f.apply_symm_apply]; exact o3
    have o5 : f.symm o ∈ K13.core r'.1 (kid [0] i') := (q4.ge ⟨by
      rw [mem_preimage, ← hf, f.apply_symm_apply, h.core]; exact subset_closure o2, o1⟩).1
    rw [h'.core] at o5
    have o6 : f.symm o ∈ closure (cell r' (V' [0])) := closure_minimal (h'.nest.sub [0] i') isClosed_closure o5
    exact disjoint_left.1 (h'.nest.roots.closure_right (h'.nest.opens _)) o4 o6
  subst h1
  have h2 : start r' (V' []) ∈ P598.trunk .marks r'.1 [] 0 u' := by
    rw [h'.trunk p1 p2, st h']
    exact mem_image_of_mem _ ⟨le_rfl, by gcongr⟩
  rw [p3, mem_preimage, h.trunk u1 hu] at h2
  obtain ⟨w, ⟨w1, w2⟩, hy⟩ := h2
  obtain ⟨w, rfl⟩ := exists_add_of_le (le_self_add.trans w1)
  rw [show f (start r' (V' [])) = _ from hy.symm, st h]
  exact (hsub (near w (le_of_add_le_add_left w2))).2.le

end Two
end CriticalFK.P2082
