import CriticalFK.P2031First
import CriticalFK.P2082Match

/-! P2031, part 2 (deterministic): rings. An address d which is [] or a child of an address of the link has the same rim in both surfaces (`kid_rim`), runs in the same direction, and, if its rim lies in the window where the
fields agree, begins at the same point (`kid_base`, `root_base`): the ring of a child begins on the trunk of its parent, and trunks correspond (`trunk_first`). Rims with a common point are equal (`touch_rim`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2031
open S10 S11 K13 P1832 P1855 P2082
open S04 (boundaryCircle CircleLength boundaryLabel lengthTurn autMap)
open P2067 (ringPath turned Alive)
open P1552 (track life sideIx)
open P231

variable {r r' : Tour} {V V' : S12.Address → Visit}

/-- **Rims with a common point are equal.** -/
theorem touch_rim (h : Good r V) {d e : S12.Address} (hd : (V d).positive = true) (he : (V e).positive = true) (hm : (loop r (V d) ∩ loop r (V e)).Nonempty) : loop r (V d) = loop r (V e) := by
  obtain ⟨W, -, g1, -, -, g4, -⟩ := wall h hd
  obtain ⟨W', -, f1, -, -, f4, -⟩ := wall h he
  by_cases k : W.loop = W'.loop
  · rw [g4, f4, k]
  · rw [g4, f4] at hm
    exact absurd ((h.rim.sound.fine.seen.nice.valid false).2.2.2 W W' g1 f1 k) (not_disjoint_iff_nonempty_inter.2 hm)

/-- The point which lies on all trunks from the start. -/
theorem track_start (h : Good r V) {b : S12.Address} (hal : Alive r.1 b 0) {p : Sph} (hp : ∀ u, 0 < u → Alive r.1 b u → p ∈ P598.trunk .marks r.1 b 0 u) :
    p = track r.2 (V b).caller (V b).goal ((V b).start + 0) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 ((alive_nhds hal).and (Metric.tendsto_nhds.1 (h.cont hal) ε hε))
  obtain ⟨u, u1, u2⟩ : ∃ u : ℝ≥0, 0 < u ∧ (u : ℝ) < δ := ⟨⟨δ / 2, by positivity⟩, by exact_mod_cast half_pos hδ, half_lt_self hδ⟩
  have near : ∀ w ≤ u, dist w 0 < δ := fun w hw => by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg w.coe_nonneg]; exact (NNReal.coe_le_coe.2 hw).trans_lt u2
  have hu : Alive r.1 b u := (hsub (near u le_rfl)).1
  have h2 := hp u u1 hu
  rw [h.trunk u1 hu] at h2
  obtain ⟨w, ⟨w1, w2⟩, rfl⟩ := h2
  obtain ⟨w, rfl⟩ := exists_add_of_le (le_self_add.trans w1)
  exact (hsub (near w (le_of_add_le_add_left w2))).2.le

section Two
variable {t : ℝ} (ht : 0 < t) {z a : ℂ} (ha : a ≠ 0)

include ht in
theorem alive_first {b : S12.Address} (H : FirstAt t z a r.1 r'.1 b) (u : ℝ≥0) : Alive r'.1 b u ↔ Alive r.1 b (t.toNNReal * u) := by
  obtain ⟨p, p', h1, h2, h3⟩ := H.node
  have e : P598.lifeOf p' = P598.lifeOf (I01.convertNode t p) := show P598.lifeOf (P1899.noArea p') = P598.lifeOf (P1899.noArea (I01.convertNode t p)) by rw [h3]
  constructor
  · rintro ⟨q, q1, q2⟩
    cases Option.some.inj (q1.symm.trans h2)
    exact ⟨p, h1, (P1996.life_unit ht _ _).1 (e ▸ q2)⟩
  · rintro ⟨q, q1, q2⟩
    cases Option.some.inj (q1.symm.trans h1)
    exact ⟨p', h2, e ▸ (P1996.life_unit ht _ _).2 q2⟩

/-- **Same rim, same cell, same direction**, from the closed cell and the signs. -/
theorem rim_same (h : Good r V) (h' : Good r' V') {d : S12.Address} (hp : (V d).positive = true) (hc : P598.core .marks r'.1 d = P701.affineSphere z a ⁻¹' P598.core .marks r.1 d)
    (hs : ∃ p p', P598.nodeAt r.1 d = some p ∧ P598.nodeAt r'.1 d = some p' ∧ P598.signOf p' = P598.signOf p) :
    (V' d).positive = true ∧ (V' d).up = (V d).up ∧ loop r' (V' d) = P1991.move z a ha ⁻¹' loop r (V d) ∧ cell r' (V' d) = P1991.move z a ha ⁻¹' cell r (V d) := by
  obtain ⟨p, p', h1, h2, h3⟩ := hs
  have s1 := h.signs d
  have s2 := h'.signs d
  rw [h1, Option.map_some] at s1
  rw [h2, Option.map_some, h3, s1] at s2
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj s2)
  have hp' := e1.symm.trans hp
  obtain ⟨m1, m2⟩ := cell_match h h' (P1991.move z a ha) hp hp' isOpen_univ (subset_univ _) (by
    rw [P1991.move_coe ha]; exact congrArg (· ∩ univ) hc)
  exact ⟨hp', e2.symm, m1, m2⟩

include ht in
/-- **The ring of a positive child begins at the same point.** -/
theorem kid_base (h : Good r V) (h' : Good r' V') {b : S12.Address} (H : FirstAt t z a r.1 r'.1 b) {n : ℕ} (hp : (V (kid b n)).positive = true) (hp' : (V' (kid b n)).positive = true) :
    P1991.move z a ha (base r' (V' (kid b n))) = base r (V (kid b n)) := by
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  obtain ⟨k, σ, hb'⟩ := birth h' b n
  have hb : P598.BornAt r.1 b n k (t.toNNReal * σ) := (born_first ht H n k σ).1 hb'
  have pos : ∀ {r : Tour} {V : S12.Address → Visit}, Good r V → ∀ {c}, (V c).positive = true → ∃ p, P598.nodeAt r.1 c = some p ∧ p.2.1 = true := fun h c hc =>
    ⟨_, h.ready.at_nd c, (h.ready.signs c).1.trans hc⟩
  obtain ⟨c, c1, c2⟩ := pos h hp
  obtain ⟨c', c1', c2'⟩ := pos h' hp'
  have hw := P2067.enters_kid h.facts h.tour hb c1 c2
  have hw' := P2067.enters_kid h'.facts h'.tour hb' c1' c2'
  have h0 : 0 < t.toNNReal * σ := by obtain ⟨_, _, -, -, -, h, -⟩ := hb; exact h
  have hal : ∀ {v : I01.SurfaceInput} {b n k τ}, P598.BornAt v b n k τ → Alive v b τ := fun h => by obtain ⟨p, _, h, -, -, -, h4, -⟩ := h; exact ⟨p, h, h4⟩
  refine Eq.trans ?_ (show track r.2 (V b).caller (V b).goal ((V b).start + t.toNNReal * σ) = base r (V (kid b n)) from hw.touch.symm)
  refine (P2067.track_only h.facts h.tour h0 (hal hb) _).1 fun s u h1 h2 h3 => ?_
  have k1 : t.toNNReal⁻¹ * s < σ := by rw [inv_mul_lt_iff₀ hT]; exact h1
  have k2 : σ < t.toNNReal⁻¹ * u := by rw [lt_inv_mul_iff₀ hT]; exact h2
  have hu : Alive r'.1 b (t.toNNReal⁻¹ * u) := (alive_first ht H _).2 (by rw [P1996.time_back ht]; exact h3)
  have key : base r' (V' (kid b n)) ∈ P598.trunk .marks r'.1 b (t.toNNReal⁻¹ * s) (t.toNNReal⁻¹ * u) := by
    rw [h'.trunk (k1.trans k2) hu, show base r' (V' (kid b n)) = _ from hw'.touch]
    exact mem_image_of_mem _ ⟨by gcongr, by gcongr⟩
  rw [trunk_first ht ha H, P1996.time_back ht, P1996.time_back ht] at key
  exact key

/-- The route of the blue root starts at its source. -/
theorem start_track (h : Good r V) : start r (V []) = track r.2 (V []).caller (V []).goal ((V []).start + 0) := by
  have e := h.source (V []).caller (V []).goal (visit_met h.tour.tour [])
  rw [h.tour.tour.blue.start, add_zero]
  unfold track start
  rw [e]

theorem root_alive (h : Good r V) : Alive r.1 [] 0 :=
  ⟨_, h.ready.at_nd [], (h.ready.alive [] 0).2 (by rw [h.tour.tour.blue.start, add_zero]; exact (h.ready.run []).born)⟩

include ht in
/-- **The central ring begins at the same point.** -/
theorem root_base (h : Good r V) (h' : Good r' V') (H : FirstAt t z a r.1 r'.1 [])
    (hC : cell r' (V' []) = P1991.move z a ha ⁻¹' cell r (V [])) {U : Window} {τ : ℝ}
    (hF : restrictField U r'.2.1.1.2.1 = restrictField U (shift (MoT.S03F1.comp ⊤ (P1897.af z a) r.2.1.1.2.1) (2 * Real.log ‖a‖ + τ)))
    (hU : loop r' (V' []) ⊆ onSphere U) : P1991.move z a ha (base r' (V' [])) = base r (V []) := by
  have hsrc : P1991.move z a ha (start r' (V' [])) = start r (V []) := by
    rw [start_track h]
    refine track_start h (root_alive h) fun u h1 h2 => ?_
    have hu : Alive r'.1 [] (t.toNNReal⁻¹ * u) := (alive_first ht H _).2 (by rw [P1996.time_back ht]; exact h2)
    have h0 : 0 < t.toNNReal⁻¹ * u := mul_pos (inv_pos.2 (Real.toNNReal_pos.2 ht)) h1
    have key : start r' (V' []) ∈ P598.trunk .marks r'.1 [] 0 (t.toNNReal⁻¹ * u) := by
      rw [h'.trunk h0 hu, start_track h']
      exact mem_image_of_mem _ ⟨le_rfl, by gcongr⟩
    rw [trunk_first ht ha H, P1996.time_back ht, mul_zero] at key
    exact key
  have hp := h.tour.tour.blue.positive
  have hp' := h'.tour.tour.blue.positive
  have m := visit_met h.tour.tour []
  have m' := visit_met h'.tour.tour []
  have hRe : region r' (V' []).caller = P1991.move z a ha ⁻¹' region r (V []).caller := by
    rw [← (P1551.whole h.tour.tour [] hp).2.1, ← (P1551.whole h'.tour.tour [] hp').2.1]; exact hC
  obtain ⟨A, hA, hr⟩ := P1992.rim_moved h.rim h'.rim ha m m' hRe hF fun v hv => hU ⟨v, hv, rfl⟩
  have t1 := (fresh h hp).2.2
  have t2 := (fresh h' hp').2.2
  have s1 := h.rim.tour.source_mem m
  have s2 := h'.rim.tour.source_mem m'
  have es : autMap A (source r'.2.1 (V' []).caller) = source r.2.1 (V []).caller :=
    P1863.embed_inj h.rim.tour.charts m (P1863.circle_closed (P88.autMap_circle A s2)) (P1863.circle_closed s1) ((hA _ (P1863.circle_closed s2)).symm.trans hsrc)
  obtain ⟨p, p', n1, n2, n3⟩ := H.node
  have e1 : (V' []).sourceNumber r'.2.1 = (V []).sourceNumber r.2.1 := by
    cases Option.some.inj (n1.symm.trans (h.ready.at_nd []))
    cases Option.some.inj (n2.symm.trans (h'.ready.at_nd []))
    refine (h'.ready.shows []).source.symm.trans (Eq.trans ?_ (h.ready.shows []).source)
    exact show P598.sourceOf (P1899.noArea _) = P598.sourceOf (P1899.noArea (I01.convertNode t _)) by rw [n3]
  unfold Visit.sourceNumber at e1
  rw [ite_eq_left (fresh h hp).1, ite_eq_left (fresh h' hp').1,
    P1992.turn_moved (ENNReal.ofReal_pos.2 (Real.exp_pos τ)).ne' ENNReal.ofReal_ne_top hr (h'.rim.tour.charts.disks _ m').rim.1 t2 s2, es] at e1
  obtain ⟨s, hs, H⟩ := h.rim.tour.length m
  have := turn_left hs H (P88.autMap_circle A t2) t1 s1 e1
  exact (hA _ (P1863.circle_closed t2)).trans (congrArg _ this)

/-- d is the central address or a child, and its parent (or [] itself) corresponds. -/
def Linkd (t : ℝ) (z a : ℂ) (v v' : I01.SurfaceInput) (d : S12.Address) : Prop := (d = [] ∧ FirstAt t z a v v' []) ∨ ∃ b n, d = kid b n ∧ FirstAt t z a v v' b

theorem Linkd.cells {v v' : I01.SurfaceInput} {d : S12.Address} (h : Linkd t z a v v' d) : P598.core .marks v' d = P701.affineSphere z a ⁻¹' P598.core .marks v d ∧
    ∃ p p', P598.nodeAt v d = some p ∧ P598.nodeAt v' d = some p' ∧ P598.signOf p' = P598.signOf p := by
  rcases h with ⟨rfl, H⟩ | ⟨b, n, rfl, H⟩
  · obtain ⟨p, p', h1, h2, h3⟩ := H.node
    exact ⟨H.cell, p, p', h1, h2, show P598.signOf (P1899.noArea p') = P598.signOf (P1899.noArea (I01.convertNode t p)) by rw [h3]⟩
  · obtain ⟨h0, p, p', h1, h2, h3⟩ := H.kid n
    exact ⟨h0, p, p', h1, h2, h3.2.1⟩

theorem turned_same (h : Good r V) (h' : Good r' V') {d : S12.Address} (e : (V' d).up = (V d).up) : turned r'.1 d = turned r.1 d := by
  rw [turned_up h, turned_up h', e]

include ht in
/-- **Whole rings are the same path.** -/
theorem ring_same (h : Good r V) (h' : Good r' V') {d : S12.Address} (H : Linkd t z a r.1 r'.1 d) (hp : (V d).positive = true) {U : Window} {τ : ℝ}
    (hF : restrictField U r'.2.1.1.2.1 = restrictField U (shift (MoT.S03F1.comp ⊤ (P1897.af z a) r.2.1.1.2.1) (2 * Real.log ‖a‖ + τ)))
    (hU : loop r' (V' d) ⊆ onSphere U) (c : ℝ) : P1991.move z a ha (ringPath r'.1 r'.2 V' d c) = ringPath r.1 r.2 V d c := by
  obtain ⟨m0, m1, -, m3⟩ := rim_same ha h h' hp H.cells.1 H.cells.2
  refine path_match ha h h' hp m0 m3 hF hU ?_ (turned_same h h' m1) c
  rcases H with ⟨rfl, H⟩ | ⟨b, n, rfl, H⟩
  · exact root_base ht ha h h' H m3 hF hU
  · exact kid_base ht ha h h' H hp m0
end Two

end CriticalFK.P2031
