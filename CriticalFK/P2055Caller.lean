import CriticalFK.P2055Lift
import CriticalFK.P1991Moved
import CriticalFK.P1990Bases
import CriticalFK.P2056Over

/-! P2055, part 2: **callers of two slices whose signed fields are J and J(z + a·)**. Every caller of one has exactly one mate in the other (`mate_of`, `mate_back`, `mate_one`, `mate_inj`): the
corresponding domain, the same mean, kind and side. Nothing is asked of the charts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2055
open S10 S11 P1018
open K13 (Slice Met caller)
open P1897 (bk mvP Rel af)
open P231 (swp Fair)

variable {z a : ℂ} {J K : AuxiliaryField}

/-- All that is used of one signed field and its image. -/
structure Fields (z a : ℂ) (J K : AuxiliaryField) : Prop where
  eq : K = P1915.pull z a J
  fair : Fair J
  fair' : Fair K
  nice : P209.Nice J
  nice' : P209.Nice K
  walls : ∀ ha : a ≠ 0, SameSystem (mapSystem (P1917.aff z a ha).symm (S10.walls false J)) (S10.walls false K)
  traced : Traced K
  own : P2056.Own J
  own' : P2056.Own K
  sweeps : ∀ W, Occurs (S10.walls false J) W → ∀ s x, (swp J W s x).present = true → P227.atNode (P1897.Same z a (0 : ℤ)) (swp J W s x)

/-- Two walls which correspond. -/
structure Mated (z : ℂ) (ha : a ≠ 0) (J K : AuxiliaryField) (W X : S10.Wall) : Prop where
  occ : Occurs (S10.walls false J) W
  occ' : Occurs (S10.walls false K) X
  trace : X.loop.trace = (P1917.aff z a ha).symm '' W.loop.trace
  side : ∀ s, X.side s = (P1917.aff z a ha).symm '' W.side s
  datum : ∀ s, X.datum s = W.datum s

theorem mated_of (ha : a ≠ 0) (h : Fields z a J K) {W X : S10.Wall} (hW : Occurs (S10.walls false J) W) (hX : Occurs (S10.walls false K) X)
    (e : SameWall (mapWall (P1917.aff z a ha).symm W) X) : Mated z ha J K W X := by
  have hv := P202.valid_of (h.nice.valid false) hW
  refine ⟨hW, hX, ?_, fun s => ?_, fun s => (P208.sameWall_datum e s).symm⟩
  · rw [← e.1]; exact P38.loop_map_trace _ _
  · rw [← P208.sameWall_side e s, P1064.side_mapWall _ hv]

theorem wall_mate (ha : a ≠ 0) (h : Fields z a J K) {W : S10.Wall} (hW : Occurs (S10.walls false J) W) : ∃ X, Mated z ha J K W X := by
  obtain ⟨X, hX, e⟩ := (h.walls ha).1 _ (P1064.occurs_mapSystem hW)
  exact ⟨X, mated_of ha h hW hX e⟩

theorem wall_back (ha : a ≠ 0) (h : Fields z a J K) {X : S10.Wall} (hX : Occurs (S10.walls false K) X) : ∃ W, Mated z ha J K W X := by
  obtain ⟨Y, ⟨n, hY⟩, e⟩ := (h.walls ha).2 X hX
  obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.1 hY
  exact ⟨W, mated_of ha h ⟨n, hW⟩ hX e⟩

/-- A wall is determined by its trace. -/
theorem wall_one (h : P209.Nice J) {V W : S10.Wall} (hV : Occurs (S10.walls false J) V) (hW : Occurs (S10.walls false J) W) (e : V.loop.trace = W.loop.trace) : V = W := by
  have hS := h.valid false
  refine P357.occ_eq hS hV hW ?_
  by_contra hne
  have hd := hS.2.2.2 V W hV hW hne
  rw [e, disjoint_self] at hd
  exact (range_nonempty _ : W.loop.trace.Nonempty).ne_empty hd

/-- **The sweeps of a side of a wall and of its mate.** -/
theorem nodes (ha : a ≠ 0) (h : Fields z a J K) {W X : S10.Wall} (M : Mated z ha J K W X) (t : Side) :
    (∀ x, (swp J W t x).present = true → ∃ y : List ℕ, y.length = x.length ∧ Rel z a 0 (liftAtWall J W) (swp J W t x) (swp K X t y)) ∧
    ∀ y, (swp K X t y).present = true → ∃ x : List ℕ, x.length = y.length ∧ Rel z a 0 (liftAtWall J W) (swp J W t x) (swp K X t y) := by
  have back : ∀ A : Set Sph, P1917.aff z a ha '' ((P1917.aff z a ha).symm '' A) = A := fun A => by rw [image_image]; simp
  have mate : P1897.Mate (P1917.aff z a ha) W X := ⟨by rw [M.trace, back], by rw [show X.left = _ from M.side .left, back]; rfl⟩
  have v := P202.valid_of (h.nice.valid false) M.occ
  have v' := P202.valid_of (h.nice'.valid false) M.occ'
  have win := P1897.mate_window ha mate v v' t
  have hb : baseMean X t = baseMean W t := by unfold baseMean; rw [M.datum t]
  have hkk := no_period ha h.eq v v' M.occ' mate M.datum (h.nice'.noPole false X M.occ') (h.nice.lift false W M.occ) (h.nice'.lift false X M.occ') h.traced
  have e : ∀ y, swp K X t y = P214.from' (baseMean W t + 0) (bk z a (sideWindow W t)) (baseMean W t + 0)
      (restrictField (bk z a (sideWindow W t)) (mvP z a 0 (liftAtWall J W))) y := fun y => by
    show P214.from' (baseMean X t) (sideWindow X t) (baseMean X t) (restrictField (sideWindow X t) (liftAtWall K X)) y = _
    rw [hkk, hb, win, add_zero]
  have key := P1897.sweep_rel (z := z) (k := 0) (c := baseMean W t) (d := baseMean W t) (h := liftAtWall J W) (V := sideWindow W t) ha
    fun x hx => by have := h.sweeps W M.occ t x hx; rw [Int.cast_zero] at this; exact this
  simp only [e]
  exact key

/-! ### Slices -/

/-- The central slots correspond. -/
structure Centre (z a : ℂ) (σ σ' : Slice) : Prop where
  left : P1896.Rooted σ.1.1 σ.1.2.2.1
  right : P1896.Rooted σ'.1.1 σ'.1.2.2.1
  trace : wallTrace (comparisonWalls σ'.1.1) σ'.1.2.2.1 = P701.affineSphere z a ⁻¹' wallTrace (comparisonWalls σ.1.1) σ.1.2.2.1

/-- The callers n of σ and n' of σ' correspond. -/
structure Twin (z a : ℂ) (σ σ' : Slice) (n n' : ℕ) : Prop where
  met : Met σ n
  met' : Met σ' n'
  kind : (caller σ' n').kind = (caller σ n).kind
  bit : (caller σ' n').interiorSide = (caller σ n).interiorSide
  rel : ∃ g, Rel z a 0 g (caller σ n).node (caller σ' n').node

theorem Twin.dom {σ σ' : Slice} {n n' : ℕ} (h : Twin z a σ σ' n n') : (caller σ' n').node.domain = bk z a (caller σ n).node.domain := h.rel.elim fun _ r => r.dom
theorem Twin.mean {σ σ' : Slice} {n n' : ℕ} (h : Twin z a σ σ' n n') : (caller σ' n').node.mean = (caller σ n).node.mean := h.rel.elim fun _ r => by rw [r.mean, add_zero]

theorem trace_at {S : WallSystem} {i : ℕ} {W : S10.Wall} (h : S i = some W) : wallTrace S i = W.loop.trace := by unfold wallTrace; rw [h]

variable {σ σ' : Slice}

/-- The slot of the mate may be asked. -/
theorem slot_forth (ha : a ≠ 0) (h : Fields z a σ.1.1 σ'.1.1) (C : Centre z a σ σ') {W X : S10.Wall} (M : Mated z ha σ.1.1 σ'.1.1 W X) {t : Side} {m : ℕ}
    (hm : comparisonWalls σ.1.1 m = some W) (hr : m = σ.1.2.2.1 ∨ Disjoint (wallTrace (comparisonWalls σ.1.1) σ.1.2.2.1) (W.side t)) :
    ∃ i, comparisonWalls σ'.1.1 i = some X ∧ (i = σ'.1.2.2.1 ∨ Disjoint (wallTrace (comparisonWalls σ'.1.1) σ'.1.2.2.1) (X.side t)) := by
  have tr := C.trace
  rw [show P701.affineSphere z a = P1917.aff z a ha from (P1991.move_coe ha).symm, ← Homeomorph.image_symm] at tr
  rcases hr with rfl | e
  · obtain ⟨R, h1, h2⟩ := C.right
    rw [trace_at h1, trace_at hm, ← M.trace] at tr
    obtain rfl := wall_one h.nice' (P231.occurs_of h.fair' h1 h2) M.occ' tr
    exact ⟨_, h1, .inl rfl⟩
  · obtain ⟨j, hj⟩ := M.occ'
    refine ⟨2 * j + 1, (P220.comparisonWalls_odd _ _).trans hj, .inr ?_⟩
    rw [tr, M.side]
    exact (disjoint_image_iff (P1917.aff z a ha).symm.injective).2 e

theorem slot_backwards (ha : a ≠ 0) (h : Fields z a σ.1.1 σ'.1.1) (C : Centre z a σ σ') {W X : S10.Wall} (M : Mated z ha σ.1.1 σ'.1.1 W X) {t : Side} {m : ℕ}
    (hm : comparisonWalls σ'.1.1 m = some X) (hr : m = σ'.1.2.2.1 ∨ Disjoint (wallTrace (comparisonWalls σ'.1.1) σ'.1.2.2.1) (X.side t)) :
    ∃ i, comparisonWalls σ.1.1 i = some W ∧ (i = σ.1.2.2.1 ∨ Disjoint (wallTrace (comparisonWalls σ.1.1) σ.1.2.2.1) (W.side t)) := by
  have tr := C.trace
  rw [show P701.affineSphere z a = P1917.aff z a ha from (P1991.move_coe ha).symm, ← Homeomorph.image_symm] at tr
  rcases hr with rfl | e
  · obtain ⟨R, h1, h2⟩ := C.left
    rw [trace_at h1, trace_at hm, M.trace] at tr
    obtain rfl := wall_one h.nice (P231.occurs_of h.fair h1 h2) M.occ ((P1917.aff z a ha).symm.injective.image_injective tr.symm)
    exact ⟨_, h1, .inl rfl⟩
  · obtain ⟨j, hj⟩ := M.occ
    refine ⟨2 * j + 1, (P220.comparisonWalls_odd _ _).trans hj, .inr ?_⟩
    rw [tr, M.side] at e
    exact (disjoint_image_iff (P1917.aff z a ha).symm.injective).1 e

/-- **Every caller has a mate.** -/
theorem mate_of (ha : a ≠ 0) (h : Fields z a σ.1.1 σ'.1.1) (C : Centre z a σ σ') {n : ℕ} (hn : Met σ n) : ∃ n', Twin z a σ σ' n n' := by
  obtain ⟨m, t, x, W, cW, eW⟩ := P231.slot_at (d := K13.depth) (b := (K13.alone σ).1) (s := 0) hn.1
  replace eW : caller σ n = callerFrom K13.depth σ.1.1 σ.1.2.2.1 m t x := eW
  replace cW : P223.CallerAt K13.depth σ.1.1 σ.1.2.2.1 m t x W := cW
  have oW := P231.occurs_of h.fair cW.wall cW.parity
  obtain ⟨X, M⟩ := wall_mate ha h oW
  obtain ⟨i, hi, hri⟩ := slot_forth ha h C M cW.wall cW.root
  have parX : WallParity false X := ((h.nice'.valid false).1 X M.occ').2.1
  have en : (caller σ n).node = swp σ.1.1 W t x := by rw [eW]; exact P231.caller_node cW.wall
  have hpx : (swp σ.1.1 W t x).present = true := by rw [← P231.caller_node cW.wall]; exact cW.present
  obtain ⟨y, y1, y2⟩ := (nodes ha h M t).1 x hpx
  obtain ⟨n', m1, m2⟩ := P1896.slot_of (d := K13.depth) (b := (K13.alone σ').1) (s := 0) h.fair' C.right (C := callerFrom K13.depth σ'.1.1 σ'.1.2.2.1 i t y)
    ⟨i, t, y, X, hi, parX, hri, rfl, by rw [P231.caller_node hi]; exact y2.pres.trans hpx⟩
  have em : caller σ' n' = callerFrom K13.depth σ'.1.1 σ'.1.2.2.1 i t y := m2
  have hk : (caller σ' n').kind = (caller σ n).kind := by rw [em, eW]; exact P1897.kindOf_len y1
  exact ⟨n', hn, ⟨m1, fun h1 => hn.2 (hk.symm.trans h1)⟩, hk, by rw [em, eW]; rfl, _, by rw [en, em, P231.caller_node hi]; exact y2⟩

/-- **Every caller is a mate.** -/
theorem mate_back (ha : a ≠ 0) (h : Fields z a σ.1.1 σ'.1.1) (C : Centre z a σ σ') {n' : ℕ} (hn : Met σ' n') : ∃ n, Twin z a σ σ' n n' := by
  obtain ⟨m, t, y, X, cX, eX⟩ := P231.slot_at (d := K13.depth) (b := (K13.alone σ').1) (s := 0) hn.1
  replace eX : caller σ' n' = callerFrom K13.depth σ'.1.1 σ'.1.2.2.1 m t y := eX
  replace cX : P223.CallerAt K13.depth σ'.1.1 σ'.1.2.2.1 m t y X := cX
  have oX := P231.occurs_of h.fair' cX.wall cX.parity
  obtain ⟨W, M⟩ := wall_back ha h oX
  obtain ⟨i, hi, hri⟩ := slot_backwards ha h C M cX.wall cX.root
  have parW : WallParity false W := ((h.nice.valid false).1 W M.occ).2.1
  have en : (caller σ' n').node = swp σ'.1.1 X t y := by rw [eX]; exact P231.caller_node cX.wall
  have hpx : (swp σ'.1.1 X t y).present = true := by rw [← P231.caller_node cX.wall]; exact cX.present
  obtain ⟨x, y1, y2⟩ := (nodes ha h M t).2 y hpx
  obtain ⟨n, m1, m2⟩ := P1896.slot_of (d := K13.depth) (b := (K13.alone σ).1) (s := 0) h.fair C.left (C := callerFrom K13.depth σ.1.1 σ.1.2.2.1 i t x)
    ⟨i, t, x, W, hi, parW, hri, rfl, by rw [P231.caller_node hi]; exact y2.pres.symm.trans hpx⟩
  have em : caller σ n = callerFrom K13.depth σ.1.1 σ.1.2.2.1 i t x := m2
  have hk : (caller σ' n').kind = (caller σ n).kind := by rw [em, eX]; exact P1897.kindOf_len y1.symm
  exact ⟨n, ⟨m1, fun h1 => hn.2 (hk.trans h1)⟩, hn, hk, by rw [em, eX]; rfl, _, by rw [en, em, P231.caller_node hi]; exact y2⟩

theorem slot_one (hJ : Fair σ.1.1) (hR : P1896.Rooted σ.1.1 σ.1.2.2.1) {n m : ℕ} (hn : Met σ n) (hm : Met σ m) (hD : (caller σ n).node.domain = (caller σ m).node.domain)
    (hk : (caller σ n).kind = (caller σ m).kind) : n = m := P1896.slot_unique (d := K13.depth) (b := (K13.alone σ).1) (s := 0) hJ hR hn.1 hm.1 hD hk

theorem bk_inj (ha : a ≠ 0) {D E : Window} (h : bk z a D = bk z a E) : D = E := by
  refine TopologicalSpace.Opens.ext (Set.ext fun w => ?_)
  obtain ⟨u, rfl⟩ := (P1897.afH z ha).surjective w
  have := congrArg (fun V : Window => u ∈ points V) h
  exact iff_of_eq this

/-- **One mate.** -/
theorem mate_one (h : Fields z a σ.1.1 σ'.1.1) (C : Centre z a σ σ') {n n₁ n₂ : ℕ} (h1 : Twin z a σ σ' n n₁) (h2 : Twin z a σ σ' n n₂) : n₁ = n₂ :=
  slot_one h.fair' C.right h1.met' h2.met' (h1.dom.trans h2.dom.symm) (h1.kind.trans h2.kind.symm)

theorem mate_inj (ha : a ≠ 0) (h : Fields z a σ.1.1 σ'.1.1) (C : Centre z a σ σ') {n₁ n₂ n' : ℕ} (h1 : Twin z a σ σ' n₁ n') (h2 : Twin z a σ σ' n₂ n') : n₁ = n₂ :=
  slot_one h.fair C.left h1.met h2.met (bk_inj ha (h1.dom.symm.trans h2.dom)) (h1.kind.symm.trans h2.kind)

/-- **The facts hold almost surely.** -/
theorem fields_ae (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hs : S43.U6_1a_signs) (h5 : S44.P5_3) (hd : S44.Q13_dense) (m2 : S44.Q13_fresh) (z : ℂ) {a : ℂ} (ha : a ≠ 0) :
    ∀ᵐ J ∂auxiliaryLaw, Fields z a J (P1915.pull z a J) := by
  have h1 : U6_1a := P201.U6_1a_new
  have W : P1761.WallInputs := ⟨P201.U6_1a_new, hs, hC, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, h6⟩
  obtain ⟨p1, p2⟩ := P705.affine_field z ha
  have k1 := (P231.ae_fair h1 h6.1 h6.2.1).and (P209.ae_nice h1 h6.1 h6.2.1 h6.2.2.2.1)
  obtain ⟨L, hL, hLg⟩ := P223.exists_liftFamily h6.1 h6.2.1 (P1628.U6_1f_measurability_of h6.1)
  have k0 : ∀ᵐ J ∂auxiliaryLaw, P2056.Own J := ((P223.ae_goodJ h1 h6.1 h6.2.1).and hLg).mono fun J h => ⟨L, h.1, h.2⟩
  have k2 := k1.and ((traced_ae h6.1 h6.2.1).and k0)
  rw [← p2] at k2
  filter_upwards [k1.and k0, ae_of_ae_map p1.aemeasurable k2, P1915.pull_walls W ⟨P463.Q13_chart_of P201.U6_1a_new,m2,P463.Q13_transport_of,P474.critMap_exists_of h5,P460.Q13_trunk_of,
    P460.Q13_loops_of P201.U6_1a_new,hd⟩ z ha, P227.walls_ae P201.U6_1a_new h6.1 h6.2.1 (P1897.same_meas P201.U6_1a_new z ha (0 : ℤ)) (P1897.same_null P201.U6_1a_new z ha (0 : ℤ))]
    with J a1 a2 a3 a4
  exact ⟨rfl, a1.1.1, a2.1.1, a1.1.2, a2.1.2, fun _ => a3, a2.2.1, a1.2, a2.2.2, a4⟩

end CriticalFK.P2055
#print axioms CriticalFK.P2055.mate_of
#print axioms CriticalFK.P2055.mate_back
#print axioms CriticalFK.P2055.fields_ae
