import CriticalFK.P2082Start
import CriticalFK.P2110Arcs
import CriticalFK.P467Scale

/-! P2082, part 3 (deterministic): **corresponding rings are the same path** (`ring_paths`). If the rim of a positive address of x lies in W, seen through the similarity, and is the rim of a positive address
of y, then the two rings run along each other with equal fractions of the length: one automorphism of the disk carries the one chart to the other and the one length to a multiple of the other (`P1992.rim_moved`), and
the first points correspond (`kid_start`; central ring: `root_base`, from the start of the route and the equal sources of `SameStart`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2082
open K13 P1832 P1855
open S04 (boundaryCircle CircleLength boundaryLabel lengthTurn autMap)
open P598 (Passages Rings)
open P1996 (seenBy)
open P1998 (reframe)
open P2067 (ringPath turned)
open P231

variable {r r' : Tour} {V V' : S12.Address → Visit}

/-- The turn to a fixed point names the first point. -/
theorem turn_left {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (H : CircleLength ν s) {x x' y : ℂ} (hx : x ∈ boundaryCircle) (hx' : x' ∈ boundaryCircle) (hy : y ∈ boundaryCircle)
    (h : lengthTurn ν x y = lengthTurn ν x' y) : x = x' := by
  have e1 : boundaryLabel ν x (lengthTurn ν x x' + lengthTurn ν x y) = y := by
    rw [← P468.label_add hs H hx, P468.label_coord hs H hx hx', h, P468.label_coord hs H hx' hy]
  have e2 := P468.coord_label hs H hx (lengthTurn ν x x' + lengthTurn ν x y)
  have e3 := P468.coord_label hs H hx (lengthTurn ν x x')
  have e4 := P468.coord_label hs H hx (lengthTurn ν x y)
  rw [P468.label_coord hs H hx hx'] at e3
  rw [P468.label_coord hs H hx hy] at e4
  rw [e1, e4] at e2
  obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 e2
  have e5 : lengthTurn ν x x' = ((-n : ℤ) : ℝ) := by push_cast; linarith
  rw [e5, Int.fract_intCast] at e3
  exact P1860.turn_zero hs H hx hx' (e5.trans e3)

/-- A positive visit has the whole disk. -/
theorem fresh (h : Good r V) {d : S12.Address} (hp : (V d).positive = true) : (V d).fresh = true ∧ (V d).start = 0 ∧ (V d).touch ∈ boundaryCircle := by
  obtain ⟨n, b, c, z, hE⟩ := enters h.tour.tour d hp
  exact ⟨hE.fresh, hE.start, hE.circle⟩

theorem ring_mem (h : Good r V) {d : S12.Address} (hp : (V d).positive = true) (c : ℝ) : ringPath r.1 r.2 V d c ∈ loop r (V d) :=
  ⟨_, P91.label_mem _ (fresh h hp).2.2 _, rfl⟩

/-- The ring runs around the rim. -/
theorem ring_all (h : Good r V) {d : S12.Address} (hp : (V d).positive = true) : ringPath r.1 r.2 V d '' Icc 0 1 = loop r (V d) := by
  obtain ⟨s, hs, H⟩ := h.rim.tour.length (visit_met h.tour.tour d)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨c, -, rfl⟩; exact ring_mem h hp c
  rintro _ ⟨w, hw, rfl⟩
  have e := P468.label_coord hs H (fresh h hp).2.2 hw
  have hI : Int.fract (lengthTurn (rim r.2.1 (V d).caller) (V d).touch w) ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨P1480.turnTo (turned r.1 d) (Int.fract (lengthTurn (rim r.2.1 (V d).caller) (V d).touch w)), ?_, ?_⟩
  · unfold P1480.turnTo; split_ifs
    · exact ⟨by linarith [hI.2], by linarith [hI.1]⟩
    · exact hI
  · unfold P2067.ringPath
    have : P1480.turnTo (turned r.1 d) (P1480.turnTo (turned r.1 d) (Int.fract (lengthTurn (rim r.2.1 (V d).caller) (V d).touch w))) = Int.fract (lengthTurn (rim r.2.1 (V d).caller) (V d).touch w) := by
      unfold P1480.turnTo; split_ifs <;> ring
    rw [this, P91.label_fract, e]

/-- The ring runs around once (`P2110.rim_once`, for both roots). -/
theorem ring_once (h : Good r V) {d : S12.Address} (hp : (V d).positive = true) : P2110.Once (ringPath r.1 r.2 V d) := by
  have hm := visit_met h.tour.tour d
  obtain ⟨s, hs, H⟩ := h.rim.tour.length hm
  have hci := (fresh h hp).2.2
  intro c hc c' hc' e
  obtain ⟨n, hn⟩ := P114.label_eq_int hs H hci (P1863.embed_inj h.rim.tour.charts hm (P1863.circle_closed (P91.label_mem _ hci _)) (P1863.circle_closed (P91.label_mem _ hci _)) e)
  have hn' : |(n : ℝ)| < 1 := by
    rw [← hn, abs_lt]
    unfold P1480.turnTo
    split_ifs <;> constructor <;> linarith [hc.1, hc.2, hc'.1, hc'.2]
  have h0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hn')
  rw [h0] at hn
  unfold P1480.turnTo at hn
  split_ifs at hn <;> simp at hn <;> linarith

theorem turned_up (h : Good r V) (d : S12.Address) : turned r.1 d = if d = [] then false else !(V d).up := by
  unfold P2067.turned
  split_ifs
  · rfl
  unfold P1867.leftBit
  rw [h.facts.node d]
  exact congrArg _ (h.ready.signs d).2

section Two
variable {t : ℝ} (ht : 0 < t) {z a : ℂ} (ha : a ≠ 0) {W : Window}

/-- **Two rings with one rim, one first point and one direction.** -/
theorem path_match (h : Good r V) (h' : Good r' V') {d d' : S12.Address} (hp : (V d).positive = true) (hp' : (V' d').positive = true)
    (hC : cell r' (V' d') = P1991.move z a ha ⁻¹' cell r (V d)) {U : Window} {τ : ℝ}
    (hF : restrictField U r'.2.1.1.2.1 = restrictField U (shift (MoT.S03F1.comp ⊤ (P1897.af z a) r.2.1.1.2.1) (2 * Real.log ‖a‖ + τ)))
    (hU : loop r' (V' d') ⊆ onSphere U) (hb : P1991.move z a ha (base r' (V' d')) = base r (V d)) (hs : turned r'.1 d' = turned r.1 d) (c : ℝ) :
    P1991.move z a ha (ringPath r'.1 r'.2 V' d' c) = ringPath r.1 r.2 V d c := by
  have m := visit_met h.tour.tour d
  have m' := visit_met h'.tour.tour d'
  have hR : region r' (V' d').caller = P1991.move z a ha ⁻¹' region r (V d).caller := by
    rw [← (P1551.whole h.tour.tour d hp).2.1, ← (P1551.whole h'.tour.tour d' hp').2.1]; exact hC
  obtain ⟨A, hA, hr⟩ := P1992.rim_moved h.rim h'.rim ha m m' hR hF fun v hv => hU ⟨v, hv, rfl⟩
  have t1 := (fresh h hp).2.2
  have t2 := (fresh h' hp').2.2
  obtain ⟨s', hs', H'⟩ := h'.rim.tour.length m'
  have ht : autMap A (V' d').touch = (V d).touch := by
    refine P1863.embed_inj h.rim.tour.charts m (P1863.circle_closed (P88.autMap_circle A t2)) (P1863.circle_closed t1) ?_
    exact (hA _ (P1863.circle_closed t2)).symm.trans hb
  unfold P2067.ringPath
  rw [hs]
  refine (hA _ (P1863.circle_closed (P91.label_mem _ t2 _))).trans (congrArg _ ?_)
  rw [← P2067.label_move hs' H' A t2, ht, hr]
  exact P467.label_smul (ENNReal.ofReal_pos.2 (Real.exp_pos τ)).ne' ENNReal.ofReal_ne_top _ _ _

/-- **The two sides of the central loop**, from `Rings`. -/
theorem root_cells (h : Good r V) (h' : Good r' V') (hR : (seenBy t z a r.1,r'.1) ∈ Rings .marks (points W)) {d : S12.Address} (hd : d = [] ∨ d = [0])
    (hin : P1991.move z a ha ⁻¹' loop r (V d) ⊆ pt '' points W) :
    loop r' (V' d) = P1991.move z a ha ⁻¹' loop r (V d) ∧ cell r' (V' d) = P1991.move z a ha ⁻¹' cell r (V d) ∧ (V' d).up = (V d).up := by
  have oW : IsOpen (pt '' points W) := P223.open_on W
  have hp : (V d).positive = true := by rcases hd with rfl | rfl; exacts [h.tour.tour.blue.positive, h.tour.tour.red.positive]
  have hs := signs_seen (t := t) (z := z) (a := a) h d
  obtain ⟨p, p1, p2⟩ := Option.map_eq_some_iff.1 hs
  obtain ⟨X, x, g1, g2, g3, g4, -⟩ := wall h hp
  obtain ⟨d', p', q1, q2, q3, q4, q5⟩ := hR d p p1 ((congrArg Prod.fst p2).trans hp) (by
    rw [show (seenBy t z a r.1,r'.1).1 = seenBy t z a r.1 from rfl, core_seen ha h]
    refine ⟨(P1991.move z a ha).symm ((quantum r.2.1 (V d).caller).embed 1), ?_, hin ?_⟩
    · rw [mem_preimage, Homeomorph.apply_symm_apply, h.core, g3]
      have : (quantum r.2.1 (V d).caller).embed 1 ∈ closure (X.side x) \ X.side x := by rw [trace_of (P209.sides g2 x), ← g4]; exact ⟨1, P1853.one_mem, rfl⟩
      exact this.1
    · rw [mem_preimage, Homeomorph.apply_symm_apply]; exact ⟨1, P1853.one_mem, rfl⟩)
  obtain rfl : d' = d := by
    rcases hd with rfl | rfl
    · exact q4.1 rfl
    · exact q5.1 rfl
  have hs' := h'.signs d'
  rw [show P598.nodeAt r'.1 d' = some p' from q1, Option.map_some, ← q2, p2] at hs'
  have hs' := Prod.mk.inj (Option.some.inj hs')
  rw [show (seenBy t z a r.1,r'.1).1 = seenBy t z a r.1 from rfl, core_seen ha h] at q3
  obtain ⟨m1, m2⟩ := cell_match h h' (P1991.move z a ha) hp (hs'.1.symm.trans hp) oW hin q3.symm
  exact ⟨m1, m2, hs'.2.symm⟩

include ht in
/-- **The central ring begins at the same point.** -/
theorem root_base (h : Good r V) (h' : Good r' V') (hR : (seenBy t z a r.1,r'.1) ∈ Rings .marks (points W)) (hP : (seenBy t z a r.1,r'.1) ∈ Passages .marks (points W))
    (hS : P1622.SameStart (points W) (reframe z a r.1) r'.1) {U : Window} {τ : ℝ}
    (hF : restrictField U r'.2.1.1.2.1 = restrictField U (shift (MoT.S03F1.comp ⊤ (P1897.af z a) r.2.1.1.2.1) (2 * Real.log ‖a‖ + τ)))
    (hWU : points W ⊆ points U) (hin : P1991.move z a ha ⁻¹' loop r (V []) ⊆ pt '' points W) :
    P1991.move z a ha (base r' (V' [])) = base r (V []) := by
  obtain ⟨m1, m2, -⟩ := root_cells ha h h' hR (.inl rfl) hin
  have hin' : loop r' (V' []) ⊆ pt '' points W := m1 ▸ hin
  have hsrc := root_source ht ha h h' hP m2 m1 hin'
  have hp := h.tour.tour.blue.positive
  have hp' := h'.tour.tour.blue.positive
  have m := visit_met h.tour.tour []
  have m' := visit_met h'.tour.tour []
  have hRe : region r' (V' []).caller = P1991.move z a ha ⁻¹' region r (V []).caller := by
    rw [← (P1551.whole h.tour.tour [] hp).2.1, ← (P1551.whole h'.tour.tour [] hp').2.1]; exact m2
  obtain ⟨A, hA, hr⟩ := P1992.rim_moved h.rim h'.rim ha m m' hRe hF fun v hv => image_mono hWU (hin' ⟨v, hv, rfl⟩)
  have t1 := (fresh h hp).2.2
  have t2 := (fresh h' hp').2.2
  have s1 := h.rim.tour.source_mem m
  have s2 := h'.rim.tour.source_mem m'
  have es : autMap A (source r'.2.1 (V' []).caller) = source r.2.1 (V []).caller :=
    P1863.embed_inj h.rim.tour.charts m (P1863.circle_closed (P88.autMap_circle A s2)) (P1863.circle_closed s1) ((hA _ (P1863.circle_closed s2)).symm.trans hsrc)
  have hg : (I01.gaugeLoop .marks (reframe z a r.1).2.1.1).trace ⊆ pt '' points W := by
    refine Subset.trans (Eq.subset ?_) hin
    rw [root_loop h (.inl rfl), P1551.centre_loop h.rim.sound.fine.shown, ← Homeomorph.image_symm]
    unfold I01.gaugeLoop
    rw [P38.loop_map_trace, P38.loop_map_trace, P1991.gauge_reframe ha r.1 h.marks]
    exact image_comp (P1991.move z a ha).symm (I01.gaugeMap .marks r.1.2.1.1.1) _
  have hn := hS hg [] (.inl rfl)
  rw [show P598.nodeAt r'.1 [] = _ from h'.ready.at_nd [], show P598.nodeAt (reframe z a r.1) [] = _ from h.ready.at_nd [], Option.map_some, Option.map_some] at hn
  have e1 : (V' []).sourceNumber r'.2.1 = (V []).sourceNumber r.2.1 :=
    (h'.ready.shows []).source.symm.trans ((congrArg Prod.fst (Option.some.inj hn)).trans (h.ready.shows []).source)
  unfold Visit.sourceNumber at e1
  rw [ite_eq_left (fresh h hp).1, ite_eq_left (fresh h' hp').1,
    P1992.turn_moved (ENNReal.ofReal_pos.2 (Real.exp_pos τ)).ne' ENNReal.ofReal_ne_top hr (h'.rim.tour.charts.disks _ m').rim.1 t2 s2, es] at e1
  obtain ⟨s, hs, H⟩ := h.rim.tour.length m
  have := turn_left hs H (P88.autMap_circle A t2) t1 s1 e1
  exact (hA _ (P1863.circle_closed t2)).trans (congrArg _ this)

include ht in
/-- **Corresponding rings are the same path.** -/
theorem ring_paths (h : Good r V) (h' : Good r' V') (hR : (seenBy t z a r.1,r'.1) ∈ Rings .marks (points W)) (hP : (seenBy t z a r.1,r'.1) ∈ Passages .marks (points W))
    (hS : P1622.SameStart (points W) (reframe z a r.1) r'.1) {U : Window} {τ : ℝ}
    (hF : restrictField U r'.2.1.1.2.1 = restrictField U (shift (MoT.S03F1.comp ⊤ (P1897.af z a) r.2.1.1.2.1) (2 * Real.log ‖a‖ + τ)))
    (hWU : points W ⊆ points U) {d d' : S12.Address} (hp : (V d).positive = true) (hp' : (V' d').positive = true) (hd : d = [] ↔ d' = [])
    (hL : loop r' (V' d') = P1991.move z a ha ⁻¹' loop r (V d)) (hin : loop r' (V' d') ⊆ pt '' points W) (c : ℝ) :
    P1991.move z a ha (ringPath r'.1 r'.2 V' d' c) = ringPath r.1 r.2 V d c := by
  have hU : loop r' (V' d') ⊆ onSphere U := hin.trans (image_mono hWU)
  rcases P1311.address_cases d with rfl | rfl | ⟨b, n, rfl⟩
  · obtain rfl := hd.1 rfl
    obtain ⟨-, m2, m3⟩ := root_cells ha h h' hR (.inl rfl) (hL ▸ hin)
    exact path_match ha h h' hp hp' m2 hF hU (root_base ht ha h h' hR hP hS hF hWU (hL ▸ hin)) (by rw [turned_up h, turned_up h']; rfl) c
  · obtain ⟨m1, m2, m3⟩ := root_cells ha h h' hR (.inr rfl) (hL ▸ hin)
    obtain rfl : [0] = d' := unique h' h'.tour.tour.red.positive hp' (m1.trans hL.symm) hd
    have e : loop r (V []) = loop r (V [0]) := (root_loop h (.inl rfl)).trans (root_loop h (.inr rfl)).symm
    have hb := root_base ht ha h h' hR hP hS hF hWU (by rw [e]; exact hL ▸ hin)
    have b0 : ∀ {r : Tour} {V : S12.Address → Visit}, Good r V → base r (V [0]) = base r (V []) := fun {r V} h => by
      have q1 := h.tour.tour.red
      have q2 := h.tour.tour.blue
      unfold base
      rw [q1.caller, q2.caller, q1.touch, q2.touch]
    exact path_match ha h h' hp hp' m2 hF hU (by rw [b0 h, b0 h']; exact hb) (by rw [turned_up h, turned_up h', m3]) c
  · rw [show P873.child b n = kid b n from (P1860.kid_child b n).symm] at hp hL hd ⊢
    have h0 : d' ≠ [] := fun k => (kid_ne b n).1 (hd.2 k)
    obtain ⟨m1, m2, m3⟩ := kid_start ht ha h h' hP hp hp' h0 hL hin
    exact path_match ha h h' hp hp' m2 hF hU m1 (by rw [turned_up h, turned_up h', m3, ite_eq_right h0, ite_eq_right (kid_ne b n).1]) c

end Two
end CriticalFK.P2082
