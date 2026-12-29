import CriticalFK.P1992Found
import CriticalFK.P1992Start
import CriticalFK.P1991Frame
import CriticalFK.P1993Plan
import CriticalFK.P1551

/-! P1992: **rings, passages and the start of the central ring** (`P1998.Gap6`). The start is `start_of` (from `P1992Start.start_match`). The rings are proved here for surfaces of every kind (`rings_of`; no window, no ball and no number n is needed: the signed field of y is that of x seen
through the similarity, so its walls are the images of the walls of x, `P1915.pull_walls`, and every wall is the rim of one disk of the tree). The passages come from the eight pieces of
`P1993Plan` (`P1993.passages_plan`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1992
open CriticalFK.I01
open K13 (Data Input IsExploration)
open P1832 (Tour)
open P1864 (signs)
open P1622 (Explored inUnit fieldsAt RoutesAgree)
open P1998 (reframe FromMoved MovedEnds MovedFields)
open P598 (Inside)

/-! ### One exploration -/

/-- What holds for the law of input and exploration holds for the input with its field. -/
theorem lower {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hF : FieldInputMeasurable) (hx : IsSurface κ x) {q : Kernel Input Data}
    (hq : IsExploration q (inputLaw x)) {p : Tour → Prop} (h : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), p r) : ∀ᵐ w ∂K13.jointInput x q, p (w.1.1,w.2) := by
  have iq := hq.markov
  have hin := hF κ Ω x hx .marks (by decide)
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable (ae_of_all _ fun u => rfl)
  have e1 : (fieldInputLaw .marks x).map Prod.fst = inputLaw x := by
    have hs := (P589.SurfaceInputMeasurable_of κ Ω x hx).2
    unfold fieldInputLaw inputLaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hin.2.2.1]
    conv_rhs => rw [← hin.2.1]
    rw [AEMeasurable.map_map_of_aemeasurable (by rw [hin.2.1]; exact hs) measurable_fst.aemeasurable]
    rfl
  rw [← e1, ← e] at h
  exact ae_of_ae_map (f := fun s : FieldInput × Data => (s.1.1,s.2)) (by fun_prop) h

theorem sound_ae (hT : S02.T1_1) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h6 : S10.P6_1) (hs : S43.U6_1a_signs) (h1 : S48.TreeExists) (h3 : S48.FanTheorem)
    (h5 : S44.P5_3) (hl : S44.Q13_loops) (hm : S44.Q13_meet) (hd : S44.Q13_dense) (hc : S44.Q17_clock)
    {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) {q : Kernel Input Data} (hq : IsExploration q (inputLaw x)) :
    ∀ᵐ r ∂(inputLaw x ⊗ₘ q), Rimmed r ∧ ST2.DistinctMarks r.1.2.1.1.1.2 := by
  have H : P1761.WallInputs := ⟨P201.U6_1a_new, hs, hC, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, h6⟩
  have := K13.surface_finite hx
  have hΛ := K13.surface_onSphere hx
  have := hq.markov
  have up : ∀ {p : Input → Prop}, (∀ᵐ v ∂inputLaw x, p v) → ∀ᵐ r ∂(inputLaw x ⊗ₘ q), p r.1 := fun h => by
    refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable ?_
    rwa [← Measure.fst, Measure.fst_compProd]
  have hf : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), ∀ n k, K13.Met r.2.1 n → P1863.Fair (P1863.seen r.2.1 n k) := ae_all_iff.2 fun n => ae_all_iff.2 fun k => by
    obtain ⟨Y, -, hY⟩ := P1863.exists_version hq n k (P1863.ae_fair h5 hl hm hd hc)
    exact hY.mono fun r h m => (h m).2
  filter_upwards [P1864.seen_ae hC h6 hΛ hq, hq.shown, up (found_input h1 h3 hT h9 hx), P1889.good_draw H h9 hΛ hq, hf, up (P1853.sphere_distinct hΛ), P1860.disks_ae hq]
    with r s a b g f d k
  refine ⟨⟨⟨⟨s, a, b, g.painted⟩, fun V hV hcore => ?_⟩, ⟨a, f⟩, k⟩, d⟩
  obtain ⟨w, hw, hP⟩ := g.painted
  exact P1855.nest_of s ⟨a, f⟩ (P1855.root_side s a hw hP g.marked) hV hcore

/-! ### Two explorations -/

theorem core_unit (g : ReadChart) (t : ℝ) (v : SurfaceInput) (b : S12.Address) : P598.core g (inUnit t v) b = P598.core g v b := by
  have h : ∀ e, (P598.nodeAt (inUnit t v) e).isSome = (P598.nodeAt v e).isSome := fun e => by
    unfold P598.nodeAt inUnit convertTree
    dsimp only
    cases v.1 e <;> rfl
  unfold P598.core
  simp only [h]
  rfl

theorem node_unit {t : ℝ} {v : SurfaceInput} {b : S12.Address} {p : S12.PrimaryNode} (h : P598.nodeAt (inUnit t v) b = some p) :
    ∃ p₀, P598.nodeAt v b = some p₀ ∧ P598.signOf p = P598.signOf p₀ := by
  unfold P598.nodeAt inUnit convertTree at h
  unfold P598.nodeAt
  cases e : v.1 b with
  | inl u => simp [e] at h
  | inr p₀ =>
    simp only [e, Sum.map_inr, Option.some.injEq] at h
    exact ⟨p₀, rfl, by rw [← h]; rfl⟩

/-- **All rings of x are rings of y**, in every set W. -/
theorem rings_match {z a : ℂ} (ha : a ≠ 0) (t : ℝ) {r r' : Tour} (h : Sound r) (h' : Sound r') (hd : ST2.DistinctMarks r.1.2.1.1.1.2)
    (hM : Matched (P1991.move z a ha).symm r r') (W : Set ℂ) : (inUnit t (reframe z a r.1),r'.1) ∈ P598.Rings .marks W := by
  intro b p hp h1 _
  obtain ⟨p₀, hp₀, e⟩ := node_unit hp
  obtain ⟨b', p', c1, c2, c3, c4, c5⟩ := ring_match h h' hM (a := b) (p := p₀) hp₀ ((congrArg Prod.fst e).symm.trans h1)
  have ec : P598.core .marks r'.1 b' = P598.core .marks (inUnit t (reframe z a r.1)) b := by
    rw [core_unit, P1991.core_reframe ha hd, ← P1991.move_coe ha, ← Homeomorph.image_symm]; exact c3
  exact ⟨b', p', c1, e.trans c2, by rw [ec], c4, c5⟩

theorem matched_of {z a : ℂ} (ha : a ≠ 0) {V O : Window} {n : ℕ} {r r' : Tour} (he : MovedEnds z a V O n r.2 r'.2)
    (hw : S10.SameSystem (P1018.mapSystem (P1991.move z a ha).symm (S10.walls false (signs r))) (S10.walls false (P1915.pull z a (signs r)))) : Matched (P1991.move z a ha).symm r r' := by
  have e : signs r' = P1915.pull z a (signs r) := he.field
  refine ⟨by rw [e]; exact hw, ?_⟩
  rw [Homeomorph.image_symm, P1991.move_coe]
  have hr := he.root
  split_ifs at hr with h0
  · obtain ⟨rfl, rfl⟩ := h0
    have e2 : signs r' = signs r := e.trans (congrArg Prod.snd (P701.zoom_id (r.2.1.1.2.1,r.2.1.1.1) 0))
    unfold P1855.centreOf
    rw [e2, hr, P701.affine_id]; rfl
  · exact hr

/-- **The rings of `P1998.Gap6`**, from named steps only. -/
theorem rings_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h5 : CriticalFK.S44.P5_3) (hl : CriticalFK.S44.Q13_loops) (hm : CriticalFK.S44.Q13_meet)
    (hd : CriticalFK.S44.Q13_dense) (hc : CriticalFK.S44.Q17_clock) (m1 : CriticalFK.S44.Q13_chart) (m2 : CriticalFK.S44.Q13_fresh) (m3 : CriticalFK.S44.Q13_transport)
    (m4 : CriticalFK.S44.CritMap_exists) (m5 : CriticalFK.S44.Q13_trunk) :
    FromMoved fun t W v v' => (inUnit t v,v') ∈ P598.Rings .marks (points W) := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a S ha U O V W hO hV hW
  have H : P1761.WallInputs := ⟨P201.U6_1a_new, hs, hC, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, h6⟩
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  have := K13.surface_finite hx.1
  have hw := P1853.field_ae hC h6 (P1915.pull_walls H ⟨m1, m2, m3, m4, m5, hl, hd⟩ z ha) (K13.surface_onSphere hx.1) hq
  have hX := lower hF hx.1 hq ((sound_ae hT hC h9 h6 hs h1 h3 h5 hl hm hd hc hx.1 hq).and hw)
  have hY := lower hF hy.1 hq' (sound_ae hT hC h9 h6 hs h1 h3 h5 hl hm hd hc hy.1 hq')
  obtain ⟨K,mK,hK,aK⟩ := K13.borel_inside (μ := fun _ : ℕ => K13.jointInput x q) fun _ => hX
  refine ⟨fun _ => K,_,fun _ => mK,(aK 0).mono fun r h => ⟨0,h⟩,hY,fun ρ _ _ n r hn r' hG _ he => ?_⟩
  obtain ⟨⟨k1,k2⟩,k3⟩ := hK r hn
  exact rings_match ha t (r := (r.1.1,r.2)) (r' := (r'.1.1,r'.2)) k1.sound hG.1.sound k2 (matched_of ha (r := (r.1.1,r.2)) (r' := (r'.1.1,r'.2)) he k3) _

/-- **The central ring begins at the same place**, from named steps only. -/
theorem start_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h5 : CriticalFK.S44.P5_3) (hl : CriticalFK.S44.Q13_loops) (hm : CriticalFK.S44.Q13_meet)
    (hd : CriticalFK.S44.Q13_dense) (hc : CriticalFK.S44.Q17_clock) (m1 : CriticalFK.S44.Q13_chart) (m2 : CriticalFK.S44.Q13_fresh) (m3 : CriticalFK.S44.Q13_transport)
    (m4 : CriticalFK.S44.CritMap_exists) (m5 : CriticalFK.S44.Q13_trunk) : FromMoved fun _ W v v' => P1622.SameStart (points W) v v' := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a S ha U O V W hO hV hW
  have H : P1761.WallInputs := ⟨P201.U6_1a_new, hs, hC, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, h6⟩
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  have := K13.surface_finite hx.1
  have hw := P1853.field_ae hC h6 (P1915.pull_walls H ⟨m1, m2, m3, m4, m5, hl, hd⟩ z ha) (K13.surface_onSphere hx.1) hq
  have hX := lower hF hx.1 hq ((sound_ae hT hC h9 h6 hs h1 h3 h5 hl hm hd hc hx.1 hq).and hw)
  have hY := lower hF hy.1 hq' (sound_ae hT hC h9 h6 hs h1 h3 h5 hl hm hd hc hy.1 hq')
  obtain ⟨K,mK,hK,aK⟩ := K13.borel_inside (μ := fun _ : ℕ => K13.jointInput x q) fun _ => hX
  refine ⟨fun _ => K,_,fun _ => mK,(aK 0).mono fun r h => ⟨0,h⟩,hY,fun ρ _ hS n r hn r' hG hf he => ?_⟩
  obtain ⟨⟨k1,k2⟩,k3⟩ := hK r hn
  have sub : ∀ {A B : Window}, Inside A B → points A ⊆ points B := fun h => subset_closure.trans h.2
  have hL := real_moved hS hf
  refine start_match ha (r := (r.1.1,r.2)) (r' := (r'.1.1,r'.2)) (U := U) (τ := -Real.log t) k1 hG.1 k2 he (matched_of ha (r := (r.1.1,r.2)) (r' := (r'.1.1,r'.2)) he k3)
    (sub hW) ((sub hW).trans ((sub hV).trans (sub hO))) ?_
  rw [show r.2.1.1.2.1 = _ from k1.tour.shows.real, show r'.2.1.1.2.1 = _ from hG.1.tour.shows.real]
  exact hL

/-! ### Together -/

/-- More shared ends. -/
theorem ends_mono {z a : ℂ} {V O : Window} {n m : ℕ} (h : n ≤ m) {D D' : Data} (he : MovedEnds z a V O m D D') : MovedEnds z a V O n D D' :=
  ⟨he.field, he.root, he.spot, fun k hk k' hM hP => ⟨(he.first k (hk.trans_le h) k' hM hP).1, fun i hi => (he.first k (hk.trans_le h) k' hM hP).2 i (hi.trans_le h)⟩,
    he.inner, he.crossing⟩

/-- Two conclusions from shared ends at once. -/
theorem both {R R' : ℝ → Window → SurfaceInput → SurfaceInput → Prop} (h : FromMoved R) (h' : FromMoved R') : FromMoved fun t W v v' => R t W v v' ∧ R' t W v v' := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a S ha U O V W hO hV hW
  obtain ⟨B,G,b1,b2,b3,b4⟩ := h κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a S ha U O V W hO hV hW
  obtain ⟨B',G',c1,c2,c3,c4⟩ := h' κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a S ha U O V W hO hV hW
  refine ⟨fun n => B n.unpair.1 ∩ B' n.unpair.2,G ∩ G',fun n => (b1 _).inter (c1 _),?_,b3.and c3,fun ρ hρ hS n r hn r' hG hf he => ?_⟩
  · filter_upwards [b2,c2] with r ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨Nat.pair n m,by rw [Nat.unpair_pair]; exact hn,by rw [Nat.unpair_pair]; exact hm⟩
  · exact ⟨b4 ρ hρ hS _ r hn.1 r' hG.1 hf (ends_mono (Nat.unpair_left_le n) he),c4 ρ hρ hS _ r hn.2 r' hG.2 hf (ends_mono (Nat.unpair_right_le n) he)⟩

/-- **`P1998.Gap6`**: rings and the start from named steps, passages from the eight pieces of `P1993Plan`. -/
theorem Gap6_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h5 : CriticalFK.S44.P5_3) (hl : CriticalFK.S44.Q13_loops) (hm : CriticalFK.S44.Q13_meet)
    (hd : CriticalFK.S44.Q13_dense) (hc : CriticalFK.S44.Q17_clock) (m1 : CriticalFK.S44.Q13_chart) (m2 : CriticalFK.S44.Q13_fresh) (m3 : CriticalFK.S44.Q13_transport)
    (m4 : CriticalFK.S44.CritMap_exists) (m5 : CriticalFK.S44.Q13_trunk)
    (g1 : CriticalFK.P1993.Gap1) (g2 : CriticalFK.P1993.Gap2) (g3 : CriticalFK.P1993.Gap3) (g4 : CriticalFK.P1993.Gap4) (g5 : CriticalFK.P1993.Gap5)
    (g6 : CriticalFK.P1993.Gap6) (g7 : CriticalFK.P1993.Gap7) (g8 : CriticalFK.P1993.Gap8) : CriticalFK.P1998.Gap6 :=
  both (rings_of hT hC h9 h6 hs h1 h3 h5 hl hm hd hc m1 m2 m3 m4 m5)
    (both (P1993.passages_plan (P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)) g1 g2 g3 g4 g5 g6 g7 g8)
      (start_of hT hC h9 h6 hs h1 h3 h5 hl hm hd hc m1 m2 m3 m4 m5))

end CriticalFK.P1992
#print axioms CriticalFK.P1992.rings_of
#print axioms CriticalFK.P1992.start_of
#print axioms CriticalFK.P1992.Gap6_of
