import CriticalFK.P2081One

/-! P2081: **`P1996.Gap4`, proper arcs of rings** (`Gap4_of`). The limits of all parts are arcs of the rim of a caller by length (`P2137.part_ae`). `loops_move`: the loops of y are the moved loops of x. `disks_match`: the two rings
bound the same disk and run in the same direction. `P2081Rim.rim_parts`: parts between equal fractions agree. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2081
open I01 S10 P1827 P1992 P1864
open K13 (Data Visit Input IsExploration)
open P701 (Pt ptLaw ptInput ptChart affineSphere)
open P1622 (inUnit RoutesAgree)
open P1998 (reframe seen MovedLink)
open P2067 (Toured ringPath turned)
open P1996 (window_seen limitOf PartText)

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}

/-! ### One surface -/

/-- Two painted samples of one sphere have the same loops. -/
theorem same_loops {s : S09.SphereMarked} {w w' : WallSample} (h : Painted .marks s w) (h' : Painted .marks s w') {W : S10.Wall} (hW : S10.Occurs (walls false w.1) W) :
    ∃ X, S10.Occurs (walls false w'.1) X ∧ X.loop = W.loop := by
  obtain ⟨i, hi⟩ := loop_of_wall h hW
  obtain ⟨X, hX, e⟩ := wall_of_loop h' i
  exact ⟨X, hX, e.trans hi.symm⟩

/-- The caller at d in the exploration: it is positive, its closed disk is the cell of d. -/
theorem own_disk {ω : Ω} {D : Data} {V : S12.Address → Visit} (T : Toured (surfaceInput x ω) D V) {d : S12.Address} (hd : P2137.Own (x.primary.limit ω).tree d) :
    K13.Met D.1 (V d).caller ∧ (V d).touch ∈ S04.boundaryCircle ∧ (∃ p, K13.nodeAt (surfaceInput x ω) d = some p ∧ p.2.1 = true) ∧
      K13.core (surfaceInput x ω) d = closure ((K13.quantum D.1 (V d).caller).embed '' IGBlueprint.D) := by
  have T' := P2137.tour_of T
  refine ⟨T'.met d, (P2137.newborn T' hd).circle, ?_, ?_⟩
  · obtain ⟨⟨p, hp, S⟩, -⟩ := T.nodes d
    refine ⟨p, hp, ?_⟩
    rcases hd with rfl | rfl | h
    · exact (congrArg Prod.fst S.sign).trans T.tour.blue.positive
    · exact (congrArg Prod.fst S.sign).trans T.tour.red.positive
    · unfold P1823.SignAt at h
      rw [show (x.primary.limit ω).tree d = .inr p from P2036.nodeAt_inr hp] at h
      exact h
  · have h := (T.nodes d).2.1
    rw [P2104.part_ball T hd] at h
    exact h

/-- The part from 0 to 1 is the whole piece. -/
theorem part_all {p : I01.PalmSample} (q : MosaicPiece p) : P1856.part q 0 1 = q.cell := by
  by_cases h : requestKind q.request = 3
  · cases hr : q.request with
    | face a ε =>
      unfold P1856.part MosaicPiece.cell
      rw [hr]
      simp
    | _ => rw [hr] at h; cases h
  · rw [P1996.ring_part q h, K14.part_full]

theorem limit_all {c : FiniteChartCode} {b : Fin c.blocks} {z : Ω × MosaicMarks} (k : ℕ) : limitOf P1856.part x c b z (.inr (k,0,1)) = P701.wholePiece x c b z k := by
  refine (P1996.limit_congr (F' := MosaicPiece.part) (u' := 0) (w' := 1) fun p _ => ?_).trans (P1996.limit_whole k)
  simp only [min_self, part_all, K14.part_full]

theorem ring_kinds {r r' : MosaicRequest} (h : P1823.isRing r = true) (e : requestKind r = requestKind r') : P1823.isRing r' = true ∧ (r'.isJump = false ↔ r.isJump = false) := by
  cases r <;> simp [P1823.isRing] at h <;> cases r' <;> simp [requestKind] at e <;> simp [P1823.isRing, MosaicRequest.isJump]

/-! ### Two surfaces -/

/-- **The loops of y are the moved loops of x.** -/
theorem loops_move {z a : ℂ} (ha : a ≠ 0) {p : Pt Ω} {p' : Pt Ω'} {D D' : Data} {V V' : S12.Address → Visit} (k : Known x p D V) (k' : Known y p' D' V')
    (hw : SameSystem (P1018.mapSystem (P1917.aff z a ha).symm (walls false (ptInput x p).2.1)) (walls false (P1915.pull z a (ptInput x p).2.1)))
    (hf : (ptInput y p').2.1 = P1915.pull z a (ptInput x p).2.1) (W : S10.Wall) (hW : S10.Occurs (walls false (signs ((ptInput x p).1,D))) W) :
    ∃ X, S10.Occurs (walls false (signs ((ptInput y p').1,D'))) X ∧ X.loop.trace = (P1917.aff z a ha).symm '' W.loop.trace := by
  obtain ⟨w, w1, w2⟩ := k.rimmed.sound.fine.painted
  obtain ⟨w', w1', w2'⟩ := k'.rimmed.sound.fine.painted
  obtain ⟨A, hA, eA⟩ := same_loops w2 k.painted (W := W) (by rw [w1]; exact hW)
  obtain ⟨B, hB, eB⟩ := hw.1 _ (P1064.occurs_mapSystem hA)
  rw [← hf] at hB
  obtain ⟨X, hX, eX⟩ := same_loops k'.painted w2' hB
  refine ⟨X, by rw [w1'] at hX; exact hX, ?_⟩
  rw [eX, ← eB.1, ← eA]
  exact P38.loop_map_trace _ _

/-- **Same disk, same direction.** -/
theorem disks_match {t : ℝ} {z a : ℂ} (ha : a ≠ 0) {W : Window} {p : Pt Ω} {p' : Pt Ω'} {D D' : Data} {V V' : S12.Address → Visit} (k : Known x p D V) (k' : Known y p' D' V')
    (hw : SameSystem (P1018.mapSystem (P1917.aff z a ha).symm (walls false (ptInput x p).2.1)) (walls false (P1915.pull z a (ptInput x p).2.1)))
    (hf : (ptInput y p').2.1 = P1915.pull z a (ptInput x p).2.1) (hr : (inUnit t (reframe z a (ptInput x p).1),(ptInput y p').1) ∈ P598.Rings .marks (points W))
    {d d' : S12.Address} (hd : P2137.Own (x.primary.limit p.1.1).tree d) (hd' : P2137.Own (y.primary.limit p'.1.1).tree d') (e : d' = [] ↔ d = [])
    {v : ST1.Sphere} (hv : v ∈ pt '' points W) {T T' : ℝ} (v1 : affineSphere z a v = ringPath (ptInput x p).1 D V d T) (v2 : v = ringPath (ptInput y p').1 D' V' d' T') :
    K13.core (ptInput y p').1 d' = affineSphere z a ⁻¹' K13.core (ptInput x p).1 d ∧ turned (ptInput y p').1 d' = turned (ptInput x p).1 d := by
  obtain ⟨m, c, ⟨n, hn, hn1⟩, hC⟩ := own_disk k.toured hd
  obtain ⟨m', c', ⟨n', hn', hn1'⟩, hC'⟩ := own_disk k'.toured hd'
  have eF : ((P1917.aff z a ha) : ST1.Sphere → ST1.Sphere) = affineSphere z a := P1991.move_coe ha
  have front : affineSphere z a v ∈ frontier (K13.core (ptInput x p).1 d) := by
    rw [v1, show K13.core (ptInput x p).1 d = _ from hC]
    exact rim_frontier k.rimmed m (P91.label_mem _ c _)
  have front' : v ∈ frontier (K13.core (ptInput y p').1 d') := by
    rw [v2, show K13.core (ptInput y p').1 d' = _ from hC']
    exact rim_frontier k'.rimmed m' (P91.label_mem _ c' _)
  have cr : P598.core .marks (inUnit t (reframe z a (ptInput x p).1)) d = affineSphere z a ⁻¹' K13.core (ptInput x p).1 d := by
    rw [P1992.core_unit, P1991.core_reframe ha k.marks]; rfl
  have back (S : Set ST1.Sphere) : (P1917.aff z a ha).symm '' S = affineSphere z a ⁻¹' S := by rw [Homeomorph.image_symm, eF]
  have front2 : v ∈ frontier (affineSphere z a ⁻¹' K13.core (ptInput x p).1 d) := by
    rw [← eF, ← (P1917.aff z a ha).preimage_frontier, eF]; exact front
  have hcl : IsClosed (K13.core (ptInput x p).1 d) := by rw [show K13.core (ptInput x p).1 d = _ from hC]; exact isClosed_closure
  have front3 : v ∈ P598.core .marks (inUnit t (reframe z a (ptInput x p).1)) d := by
    rw [cr]; exact hcl.frontier_subset front
  have hnu : P598.nodeAt (inUnit t (reframe z a (ptInput x p).1)) d = some (I01.convertNode t n) := by
    rw [P1996.node_unit]; exact congrArg (Option.map (I01.convertNode t)) hn
  obtain ⟨a', q, q1, q2, q3, q4, -⟩ := hr d _ hnu hn1 ⟨v, front3, hv⟩
  have hO : IsOpen (pt '' points W) := P223.open_on W
  obtain ⟨r1, r2⟩ := same_disk (P1917.aff z a ha) k.rimmed.sound k'.rimmed.sound (loops_move ha k k' hw hf) hn hn1 hn' hn1' q1 q2 e q4.symm hO
    (by rw [back]; exact (congrArg (· ∩ _) cr).symm.trans q3) hv (by rw [back]; exact front2) front'
  refine ⟨r1.trans (back _), ?_⟩
  unfold P2067.turned
  by_cases h0 : d = []
  · rw [ite_eq_left h0, ite_eq_left (e.2 h0)]
  · rw [ite_eq_right h0, ite_eq_right (mt e.1 h0)]
    have lb : ∀ {w : SurfaceInput} {b r}, K13.nodeAt w b = some r → P1867.leftBit w.1 b = !(K13.signOf r).2 := fun {w b r} hr => by
      unfold P1867.leftBit; rw [P2036.nodeAt_inr hr]; rfl
    exact (lb hn').trans ((congrArg (fun s : Bool × Bool => !s.2) (r2 h0)).trans (lb hn).symm)

theorem gap4_of (H : P1761.WallInputs) (M : P1758.MapInputs) (C : P1860.CutInputs) (hT : S02.T1_1) (h9 : S08.P5_9) (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hm : S44.Q13_meet) : P1996.Gap4 := by
  have hi := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of H.cle H.six.1)
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ρ ha hρ U W hZ hW K hK hKW m Λ hΛ hl
  filter_upwards [hl, hΛ.fst_ae (known_ae H C hT h9 H.two h1 h3 M.loops hm hx.1 ex), hΛ.snd_ae (known_ae H C hT h9 H.two h1 h3 M.loops hm hy.1 ey), hΛ.fst_ae (walls_ae H M hx.1 z ha),
    hΛ.fst_ae (P1996.charts_pt hi hx fun c => P2137.part_ae h1 h3 hx.1 c), hΛ.snd_ae (P1996.charts_pt hi hy fun c => P2137.part_ae h1 h3 hy.1 c), hΛ.fst_ae (marks_pt hi hx.1)]
    with q b1 ⟨D, V, k⟩ ⟨D', V', k'⟩ b4 b5 b6 b7 e e' hc i ⟨r, r1, r2⟩ hwhole u w
  obtain ⟨hgx, hgy, hloc, hsame⟩ := hc
  have cx : P1996.Charted x e.1 (ptChart q.1) := mem_iUnion.2 hgx.1.2.1
  obtain ⟨r', r1', r3⟩ := P1996.mem_kind ((P1996.kind_same hloc i).symm.trans (show P1996.kindAt e.1 e.2 i = some (requestKind r) by unfold P1996.kindAt; rw [r1]; rfl))
  obtain ⟨r2', r4⟩ := ring_kinds r2 r3.symm
  obtain ⟨u0, u1, u2, d, u3, u4, u5⟩ := b5 e.1 cx e.2 i r r1 r2
  obtain ⟨s0, s1, s2, d', s3, s4, s5⟩ := b6 e'.1 (mem_iUnion.2 hgy.1.2.1) e'.2 i r' r1' r2'
  have hne := proper_ring cx b7 r1 r2 hwhole
  replace u5 := u5 D V k.toured
  replace s5 := s5 D' V' k'.toured
  set A := (P2137.spotOf (ptChart q.1).2 r).1
  set B := (P2137.spotOf (ptChart q.1).2 r).2
  set A' := (P2137.spotOf (ptChart q.2).2 r').1
  set B' := (P2137.spotOf (ptChart q.2).2 r').2
  have cut (A B : ℝ) : P1867.cutAt A B 0 = A ∧ P1867.cutAt A B (min 1 1) = B := by constructor <;> simp [P1867.cutAt]
  -- whole pieces
  have wx : P701.wholePiece x e.1 e.2 (ptChart q.1) i = ringPath (ptInput x q.1).1 D V d '' Icc A B := by
    rw [← limit_all, u5 0 1, (cut A B).1, (cut A B).2, ite_eq_left ⟨u1, u1.trans_le u2⟩, min_eq_left u2]; rfl
  have wy : P701.wholePiece y e'.1 e'.2 (ptChart q.2) i = ringPath (ptInput y q.2).1 D' V' d' '' Icc A' B' := by
    rw [← limit_all, s5 0 1, (cut A' B').1, (cut A' B').2, ite_eq_left ⟨s1, s1.trans_le s2⟩, min_eq_left s2]; rfl
  have hS := hsame i
  rw [wx, wy] at hS
  have inW : ringPath (ptInput y q.2).1 D' V' d' '' Icc A' B' ⊆ pt '' points W := by
    rw [hS, ← window_seen ha W, ← wx]
    exact preimage_mono ((P1996.inside_of hgx.2.2).1 i)
  -- one common point
  have hv0 : ringPath (ptInput y q.2).1 D' V' d' A' ∈ ringPath (ptInput y q.2).1 D' V' d' '' Icc A' B' := mem_image_of_mem _ ⟨le_rfl, s1.le⟩
  obtain ⟨T0, -, eT⟩ := hS.subset hv0
  obtain ⟨m1, m2⟩ := disks_match ha k k' b4 b1.fields.1 b1.routes.1 u4 s4 (s3.trans (r4.trans u3.symm)) (inW hv0) eT.symm rfl
  obtain ⟨n1, n2, -, n3⟩ := own_disk k.toured u4
  obtain ⟨n1', n2', -, n3'⟩ := own_disk k'.toured s4
  have hR : closure (P1855.region ((ptInput y q.2).1,D') (V' d').caller) = affineSphere z a ⁻¹' closure (P1855.region ((ptInput x q.1).1,D) (V d).caller) :=
    n3'.symm.trans (m1.trans (congrArg (affineSphere z a ⁻¹' ·) n3))
  have hL := real_moved hZ b1.fields
  have hL' : restrictField U D'.1.1.2.1 = restrictField U (shift (MoT.S03F1.comp ⊤ (P1897.af z a) D.1.1.2.1) (2 * Real.log ‖a‖ + -Real.log t)) := by
    rw [show D.1.1.2.1 = _ from k.toured.shown.real, show D'.1.1.2.1 = _ from k'.toured.shown.real]; exact hL
  have px : ringPath (ptInput x q.1).1 D V d = path ((ptInput x q.1).1,D) (V d).caller (V d).touch (turned (ptInput x q.1).1 d) := rfl
  have py : ringPath (ptInput y q.2).1 D' V' d' = path ((ptInput y q.2).1,D') (V' d').caller (V' d').touch (turned (ptInput x q.1).1 d) := by rw [← m2]; rfl
  have key := rim_parts k.rimmed k'.rimmed ha n1 n1' hR hL' n2 n2' (turned (ptInput x q.1).1 d) u0 u1 u2 hne s0 s1 s2 (by rw [← px, ← py]; exact hS)
    (by rw [← py]; exact inW.trans (image_mono (subset_closure.trans hW.2))) u w
  rw [← px, ← py] at key
  rw [u5 u w, s5 u w]
  exact key

/-- **`P1996.Gap4`.** All hypotheses are named earlier statements. -/
theorem Gap4_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) (loops : CriticalFK.S44.Q13_loops) (meet : CriticalFK.S44.Q13_meet)
    (m1 : CriticalFK.S44.Q13_chart) (m2 : CriticalFK.S44.Q13_fresh) (m3 : CriticalFK.S44.Q13_transport) (m4 : CriticalFK.S44.CritMap_exists) (m5 : CriticalFK.S44.Q13_trunk) :
    CriticalFK.P1996.Gap4 :=
  gap4_of ⟨P201.U6_1a_new, hs, hC, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, h6⟩ ⟨m1, m2, m3, m4, m5, loops, dense⟩ ⟨h53, h53', h57, mixed, dense, clock⟩ hT h9 h1 h3 meet

end CriticalFK.P2081
#print axioms CriticalFK.P2081.Gap4_of
