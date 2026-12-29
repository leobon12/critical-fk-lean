import CriticalFK.P490Iota

/-! P490: a path inside of a piece which runs into the ring of the piece leads to a boundary dart of the piece. -/
noncomputable section
open Set Topology
open scoped Classical unitInterval
namespace CriticalFK.P490
open ST1 S03 I01 S48 P84

variable {D : S08.Filling} {J : JoinedDisk D.1 D.2} {P : Piece D} {J' : JoinedDisk P.filling.1 P.filling.2}

theorem tri_joined (p q : Triangle) : JoinedIn {m : Triangle | m.val ∈ segment ℝ p.val q.val} p q := by
  let f : unitInterval → Triangle := fun s => ⟨AffineMap.lineMap p.val q.val s.val, triangle_convex.lineMap_mem p.2 q.2 s.2⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact (AffineMap.lineMap_continuous (R := ℝ)).comp continuous_subtype_val
  refine ⟨⟨⟨f, hf⟩, Subtype.ext (by simp [f]), Subtype.ext (by simp [f])⟩, fun s => ?_⟩
  change AffineMap.lineMap p.val q.val s.val ∈ segment ℝ p.val q.val
  rw [segment_eq_image_lineMap]; exact ⟨s.val, s.2, rfl⟩

theorem samePoint_continuous {m n : ℕ+} (t : Flag m) (t' : Flag n) : Continuous (samePoint t t') := by
  unfold samePoint; split_ifs
  · exact continuous_id
  · exact swap_continuous

variable {G : Cap J → ℂ} {H : Cap J' → ℂ} {ε r : ℝ} {z : ℂ}

theorem rel_W (hJ : J.Exact) (hG : ∀ v y, Rel J P J' v y → dist (G y) (H v) < ε) {v : Cap J'} {y : Cap J}
    (h : Rel J P J' v y) (hz : dist (H v) z < r) : y ∈ W J G z (r + ε) :=
  ⟨rel_side hJ h, by linarith [hG v y h, dist_triangle (G y) (H v) z]⟩

theorem flag_W (hJ : J.Exact) (hG : ∀ v y, Rel J P J' v y → dist (G y) (H v) < ε) {t : Flag (ST4.size J'.index)}
    {t' : Flag (ST4.size J.index)} (h : SameFlag J P J' t t') {p q : Triangle}
    (hz : ∀ m : Triangle, m.val ∈ segment ℝ p.val q.val → dist (H (spot J' t m)) z < r) :
    JoinedIn (W J G z (r + ε)) (spot J t' (samePoint t t' p)) (spot J t' (samePoint t t' q)) := by
  have h1 := (tri_joined p q).map (f := fun m => spot J t' (samePoint t t' m))
    ((inclusion_continuous (mp J).1.val t').comp (samePoint_continuous t t')).continuousOn
  refine h1.mono ?_
  rintro _ ⟨m, hm, rfl⟩
  exact rel_W hJ hG ⟨t, t', m, h, rfl, rfl⟩ (hz m hm)

variable (hJ : J.Exact) (hJ' : J'.Exact) (hP : Sub D P)
include hJ hJ' hP

/-- A path which stays off the ring. -/
theorem inside_walk (hG : ∀ v y, Rel J P J' v y → dist (G y) (H v) < ε) {K : Set (Cap J')} (hK : K ⊆ inner J')
    (hz : ∀ v ∈ K, dist (H v) z < r) {v v' : Cap J'} (h : JoinedIn K v v') {y y' : Cap J}
    (hy : Rel J P J' v y) (hy' : Rel J P J' v' y') : JoinedIn (W J G z (r + ε)) y y' := by
  refine (rel_joined hJ hJ' hP hK h hy hy').mono ?_
  rintro x ⟨v, hv, hx⟩
  exact rel_W hJ hG hx (hz v hv)

/-- From a point of a flag of the piece which lies on the ring. -/
theorem ring_exit (hG : ∀ v y, Rel J P J' v y → dist (G y) (H v) < ε) {v : Cap J'} (hv : v ∉ inner J')
    (hring : ∀ t, Ring J' t → ∀ p, spot J' t p = v → ∀ q, spot J' t q ∈ capSide J' → dist (H (spot J' t q)) z < r)
    {y : Cap J} (hy : Rel J P J' v y) : ∃ b, Slot P.filling.2 b ∧ ∃ x, (x = origin J (P.dart b) ∨
      x = origin J (diskFlip D.2 (P.dart b))) ∧ JoinedIn (W J G z (r + ε)) y x := by
  obtain ⟨t₀, t₀', p₀, h1, h2, h3⟩ := hy
  have hv' : ∃ t p, spot J' t p = v ∧ Ring J' t := by
    by_contra h; push Not at h; exact hv fun t p hp => h t p hp
  obtain ⟨t, p, h4, h5⟩ := hv'
  -- the first gluing which leaves the piece
  have key : ∃ u u' q, SameFlag J P J' u u' ∧ spot J' u q = v ∧ spot J u' (samePoint u u' q) = y ∧
      ∃ i, barycentric q i = 0 ∧ Ring J' (across (mp J').1.val i u) := by
    by_contra hcon
    push Not at hcon
    have h6 := glue_lift (mp J') (Q := fun x => spot J' x.1 x.2 = v ∧ ∃ t', SameFlag J P J' x.1 t' ∧
      spot J t' (samePoint x.1 t' x.2) = y) (fun u q i hq ⟨h7, u', h8, h9⟩ => by
        have h10 := hcon u u' q h8 h7 h9 i hq
        obtain ⟨u'', h11, h12⟩ := rel_step hJ hJ' hP h8 hq h10
        exact ⟨(glue_eq (mp J') u i hq).trans h7, u'', h11, h12.trans h9⟩)
      (Quotient.exact (h2.trans h4.symm) : Relation.EqvGen _ (t₀, p₀) (t, p))
    obtain ⟨-, t', ⟨a, h7, -⟩, -⟩ := h6.mp ⟨h2, t₀', h1, h3⟩
    exact not_ring h7 h5
  obtain ⟨u, u', q, h6, h7, h8, i, h9, h10⟩ := key
  have h11 : ¬ Ring J' u := by obtain ⟨a, h12, -⟩ := h6; exact not_ring h12
  obtain ⟨rfl, ho, h12⟩ := ring_step hJ' (u := u) (i := i) fun h => h11 (h.1 h10)
  obtain ⟨b, hb, hx⟩ := exit_slot hJ hJ' hP h6 ho (h12 ▸ h10)
  refine ⟨b, hb, _, hx, ?_⟩
  rw [← h8]
  refine flag_W hJ hG h6 fun m hm => ?_
  have hm0 : m.val.2 = 0 := le_antisymm (seg_snd hm (by rw [← bary_two, h9]) (by simp [triangleCorner])) m.2.2.1
  have e1 := glue_eq (mp J') u 2 (p := m) (by rw [bary_two, hm0])
  have e2 := glue_eq (mp J') u 2 h9
  have h13 := hring _ h10 q (e2.trans h7) m ((mem_capSide hJ' _ _).2 fun _ => by rw [hm0]; norm_num)
  rwa [show spot J' (across (mp J').1.val 2 u) m = spot J' u m from e1] at h13

/-- **From a point of the piece to its boundary**, along a path with small image. -/
theorem exit_walk (hG : ∀ v y, Rel J P J' v y → dist (G y) (H v) < ε) (hH : ContinuousOn H (capSide J')) {v v₁ : Cap J'}
    (γ : Path v v₁) (hz : ∀ s, dist (H (γ s)) z < r) (hv₁ : v₁ ∉ inner J')
    (hring : ∀ t, Ring J' t → ∀ s p, spot J' t p = γ s → ∀ q, spot J' t q ∈ capSide J' → dist (H (spot J' t q)) z < r)
    {y : Cap J} (hy : Rel J P J' v y) : ∃ b, Slot P.filling.2 b ∧ ∃ x, (x = origin J (P.dart b) ∨
      x = origin J (diskFlip D.2 (P.dart b))) ∧ JoinedIn (W J G z (r + ε)) y x := by
  have hyz := rel_W hJ hG hy (by simpa using hz 0)
  let S : Set I := {s | γ s ∉ inner J'}
  have hS : IsClosed S := (inner_open.preimage γ.continuous).isClosed_compl
  have hS1 : (1 : I) ∈ S := by change γ 1 ∉ _; rw [γ.target]; exact hv₁
  obtain ⟨s₀, hs₀, hmin⟩ := hS.isCompact.exists_isLeast ⟨1, hS1⟩
  have hlt : ∀ s < s₀, γ s ∈ inner J' := fun s hs => by
    by_contra h; exact absurd (hmin h) (not_le.2 hs)
  have key : ∃ x, Rel J P J' (γ s₀) x ∧ JoinedIn (W J G z (r + ε)) y x := by
    rcases eq_or_ne s₀ 0 with h0 | h0
    · rw [h0, γ.source]; exact ⟨y, hy, JoinedIn.refl hyz⟩
    have hpos : 0 < s₀ := unitInterval.pos_iff_ne_zero.2 h0
    let B : Flag (ST4.size J'.index) → Set I := fun t => {s | s < s₀ ∧ γ s ∈ range (spot J' t)}
    have h1 : s₀ ∈ closure (⋃ t, B t) := by
      have h2 : s₀ ∈ closure (Iio s₀) := by rw [closure_Iio' (show (Iio s₀).Nonempty from ⟨0, hpos⟩)]; exact self_mem_Iic
      refine closure_mono (fun s hs => ?_) h2
      obtain ⟨x, hx⟩ := Quotient.exists_rep (γ s)
      exact mem_iUnion.2 ⟨x.1, hs, x.2, hx⟩
    rw [closure_iUnion_of_finite] at h1
    obtain ⟨t, ht⟩ := mem_iUnion.1 h1
    have hB : (B t).Nonempty := closure_nonempty_iff.1 ⟨_, ht⟩
    obtain ⟨s', hs', p', hp'⟩ := hB
    have htr : ¬ Ring J' t := hlt s' hs' t p' hp'
    obtain ⟨t', h2⟩ := exists_same hJ hJ' hP htr
    obtain ⟨p₀, hp₀⟩ : γ s₀ ∈ range (spot J' t) :=
      closure_minimal (fun s hs => hs.2) ((spot_closed t).preimage γ.continuous) ht
    -- the third coordinate of a point
    have hβ : Continuous fun s => barycentricProjection (mp J').1.val (γ s) :=
      (continuous_snd.quotient_lift _).comp γ.continuous
    have hg : Continuous fun p => H (spot J' t p) := by
      rw [← continuousOn_univ]
      exact hH.comp (inclusion_continuous (mp J').1.val t).continuousOn
        fun p _ => (mem_capSide hJ' t p).2 fun h => (htr h).elim
    have h3 : {p | dist (H (spot J' t p)) z < r} ∈ 𝓝 p₀ :=
      (isOpen_lt (hg.dist continuous_const) continuous_const).mem_nhds (by
        change dist (H (spot J' t p₀)) z < r; rw [hp₀]; exact hz s₀)
    obtain ⟨δ, hδ, h4⟩ := Metric.mem_nhds_iff.1 h3
    have h5 : {s | barycentricProjection (mp J').1.val (γ s) ∈ Metric.ball p₀ δ} ∈ 𝓝 s₀ := by
      refine (Metric.isOpen_ball.preimage hβ).mem_nhds ?_
      change barycentricProjection (mp J').1.val (γ s₀) ∈ Metric.ball p₀ δ
      rw [← hp₀]; exact Metric.mem_ball_self hδ
    obtain ⟨s₁, h6, h7, p₁, h8⟩ := mem_closure_iff_nhds.1 ht _ h5
    have h6 : p₁ ∈ Metric.ball p₀ δ := by
      have h9 : barycentricProjection (mp J').1.val (γ s₁) ∈ Metric.ball p₀ δ := h6
      rw [← h8] at h9; exact h9
    have h10 : JoinedIn (γ '' Iic s₁) v (γ s₁) := by
      have : JoinedIn (Iic s₁) (0 : I) s₁ := by
        refine ⟨⟨⟨fun s => s * s₁, by fun_prop⟩, by simp, by simp⟩, fun s => ?_⟩
        exact unitInterval.mul_le_right
      have := this.map γ.continuous.continuousOn
      rwa [γ.source] at this
    refine ⟨_, ⟨t, t', p₀, h2, hp₀, rfl⟩, JoinedIn.trans (inside_walk hJ hJ' hP hG ?_ ?_ h10 hy ⟨t, t', p₁, h2, h8, rfl⟩) ?_⟩
    · rintro _ ⟨s, hs, rfl⟩; exact hlt s (lt_of_le_of_lt hs h7)
    · rintro _ ⟨s, -, rfl⟩; exact hz s
    · refine flag_W hJ hG h2 fun m hm => h4 ?_
      have h11 := (convex_ball p₀.val δ).segment_subset (show p₁.val ∈ _ from h6) (Metric.mem_ball_self hδ) hm
      exact h11
  obtain ⟨x, h1, h2⟩ := key
  obtain ⟨b, h3, x', h4, h5⟩ := ring_exit hJ hJ' hP hG hs₀ (fun t ht p hp => hring t ht s₀ p hp) h1
  exact ⟨b, h3, x', h4, h2.trans h5⟩

end CriticalFK.P490
