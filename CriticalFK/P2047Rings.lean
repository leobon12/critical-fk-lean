import CriticalFK.P2047Match
import CriticalFK.P2047Cells
import CriticalFK.P2047Twins
import CriticalFK.P1867
import CriticalFK.P1848
import CriticalFK.P1842
import CriticalFK.P1843
import CriticalFK.P2142Places

/-! P2047, `Rings`: a short part of a ring is small (`part_small`, from `RingMesh`), and it follows an arc of labels (`P1867`): either it is empty from some size on, or a label
inside has its edge in the part, and these edges converge (`P1848.rest_germ`). So the part is near one point (`rings`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2047
open I01 P1856 P1823 P1867 P1819
open P1311 (Legal)
open P2142 (chart)
open P2129 (Num pc)

section one
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

/-- Short runs of a ring piece are small, and the number of its cells has at most the order of the scale. -/
theorem ring_mesh (S : Seen p ω) (g : Fit p ω m) {h i : ℕ} (hl : Legal p ω m h) {r} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) :
    (∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∀ᶠ j in atTop, ∀ lo hi : ℕ, (hi : ℝ) - lo ≤ s * p.scale j → Small ε (p.placement ω j '' (panelAt p ω m h i r j).slice lo hi)) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop, (size (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r) : ℝ) ≤ B * p.scale j := by
  have hP := S.typ.base.scale
  rcases ring_cases hr with ⟨n, κ, hF⟩ | ⟨T, U, rfl⟩
  · obtain ⟨a, d, ρ, h1, h2, h3, h4⟩ := child_ev g hl hi hF
    refine ⟨(S.face_run h1 h4 h3).mesh, 2 * ρ * (max 1 (P1514.cuts m r).2), by positivity, ?_⟩
    filter_upwards [outer_ends hl hi hF, h4.eventually_lt_const (show ρ < 2 * ρ by linarith), hP.eventually_gt_atTop 0] with j ⟨_, k2⟩ k3 k4
    rw [div_lt_iff₀ k4] at k3
    have k5 : (0:ℝ) ≤ (panelAt p ω m h i r j).outer := Nat.cast_nonneg _
    have k6 : (size (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r) : ℝ) ≤ (panelAt p ω m h i r j).outer * max 1 (P1514.cuts m r).2 := by
      rcases hF with rfl | ⟨t, u, rfl⟩
      · have : size (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.face n κ)) = (panelAt p ω m h i (.face n κ) j).outer := by
          unfold size; rw [P865.request_eq]
        rw [this]
        exact le_mul_of_one_le_right k5 (le_max_left _ _)
      · have : size (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.chunk n κ t u)) ≤
            (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.chunk n κ t u)).outerStop := by
          unfold size; rw [P865.request_eq]; exact Nat.sub_le _ _
        rw [k2] at this
        refine (Nat.cast_le.2 this).trans ((Nat.floor_le_floor (mul_le_mul_of_nonneg_left (le_max_right 1 _) k5) |> Nat.cast_le.2).trans (Nat.floor_le (by positivity)))
    calc _ ≤ _ := k6
      _ ≤ 2 * ρ * p.scale j * max 1 (P1514.cuts m r).2 := by gcongr
      _ = _ := by ring
  · have hρ := S.typ.base.len
    refine ⟨S.central_run.mesh, 2 * (p.limit ω).perimeter [] * (max 1 (mosaicTime m U)), by positivity, ?_⟩
    filter_upwards [S.typ.base.blue.eventually_lt_const (show (p.limit ω).perimeter [] < 2 * (p.limit ω).perimeter [] by linarith), hP.eventually_gt_atTop 0] with j k3 k4
    rw [div_lt_iff₀ k4] at k3
    have k5 : (0:ℝ) ≤ palmBlue (p.finite j ω) := Nat.cast_nonneg _
    have k6 : size (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.central T U)) ≤ ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m U⌋₊ := by
      unfold size; rw [P865.request_eq]; exact Nat.sub_le _ _
    calc _ ≤ (⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m U⌋₊ : ℝ) := Nat.cast_le.2 k6
      _ ≤ palmBlue (p.finite j ω) * max 1 (mosaicTime m U) :=
        (Nat.floor_le_floor (mul_le_mul_of_nonneg_left (le_max_right 1 _) k5) |> Nat.cast_le.2).trans (Nat.floor_le (by positivity))
      _ ≤ 2 * (p.limit ω).perimeter [] * p.scale j * max 1 (mosaicTime m U) := by gcongr
      _ = _ := by ring

theorem row_of_ring {r : MosaicRequest} (hr : isRing r = true) : IsRow r := by
  unfold IsRow; cases r <;> simp_all [isRing]

/-- **Short parts of a ring piece are small.** -/
theorem part_small (S : Seen p ω) (g : Fit p ω m) {h i : ℕ} (hl : Legal p ω m h) {r} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) {a ε : ℝ} (ha : 0 ≤ a)
    (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ u u' : ℚ, a - η < u → a < u' → u' < a + η → ∀ᶠ j in atTop,
      Small ε (p.placement ω j '' (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).part u (min u' 1)) := by
  have hP := S.typ.base.scale
  obtain ⟨hM, B, hB, hs⟩ := ring_mesh S g hl hi hr
  obtain ⟨s, h0, hM⟩ := hM ε hε
  refine ⟨s / (4 * B), by positivity, fun u u' h1 h2 h3 => ?_⟩
  filter_upwards [hs, hM, hP.eventually_gt_atTop (2 / s), hP.eventually_gt_atTop 0] with j k1 k2 k3 k4
  have hq : IsRow (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).request := by rw [P865.request_eq]; exact row_of_ring hr
  have hL : Long (requestKind (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).request) := long_of (.inr hq)
  rw [part_run _ hL, run_row hq]
  refine k2 _ _ ?_
  set L : ℝ := ((size (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r) : ℕ) : ℝ)
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have e1 := Nat.lt_floor_add_one ((u : ℝ) * L)
  have hv : (0:ℝ) ≤ ((min u' 1 : ℚ) : ℝ) := by
    have : (0:ℝ) < u' := ha.trans_lt h2
    have : 0 < u' := by exact_mod_cast this
    exact_mod_cast (lt_min this one_pos).le
  have e2 := Nat.floor_le (mul_nonneg hv hL0)
  have e3 : ((min u' 1 : ℚ) : ℝ) ≤ u' := by exact_mod_cast min_le_left _ _
  have e4 : ((min u' 1 : ℚ) : ℝ) * L ≤ u' * L := mul_le_mul_of_nonneg_right e3 hL0
  have e5 : ((u' : ℝ) - u) * L ≤ s / (2 * B) * (B * p.scale j) := by
    refine mul_le_mul ?_ k1 hL0 (by positivity)
    have : s / (2 * B) = 2 * (s / (4 * B)) := by field_simp; ring
    linarith
  have e6 : s / (2 * B) * (B * p.scale j) = s * p.scale j / 2 := by field_simp
  have e7 : 1 < s * p.scale j / 2 := by rw [div_lt_iff₀ h0] at k3; linarith
  push_cast at *
  nlinarith

/-- **A part of a ring is empty from some size on, or it has points near one point.** -/
theorem shape_point {x : RawSurfaceData Ω} {ω : Ω} (S : P1848.Sam x ω) (hL : LoopsFit x ω) {A : Parts x.primary ω} {r : MosaicRequest} (hr : isRing r = true) {u u' : ℚ} {N : ℕ}
    {w} (h : Follows x.primary ω A (shapeOf r u u' N w)) : (∀ᶠ j in atTop, A j = ∅) ∨ ∃ q, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ y ∈ A j, dist (x.primary.placement ω j y) q < ε := by
  obtain ⟨b, left, U, V, h0⟩ : ∃ b left U V, shapeOf r u u' N w = partShape b left U V u u' := by
    cases r <;> simp [isRing] at hr <;> exact ⟨_, _, _, _, rfl⟩
  rw [h0] at h
  unfold partShape at h
  split_ifs at h with h1
  swap
  · exact .inl (by simpa [Follows] using h)
  have hF : FollowsArc x.primary ω A b (ends left (cutAt U V u) (min (cutAt U V u') 1)).1 (ends left (cutAt U V u) (min (cutAt U V u') 1)).2 := by simpa [Follows] using h
  obtain ⟨hb, c1, c2⟩ := hF
  obtain ⟨F, f1, f2⟩ := c2 1 one_pos
  rcases F.eq_empty_or_nonempty with rfl | ⟨n, hn⟩
  · refine .inl (f2.mono fun j hj => eq_empty_of_forall_notMem fun y hy => ?_)
    obtain ⟨n, hn, -⟩ := hj y hy
    exact absurd hn (Finset.notMem_empty n)
  have hR := P1848.rooted_fresh S.typ S.fine.full hb
  obtain ⟨d, hd⟩ := P1848.rest_exists S.labels (P1848.all_present S.typ hR n)
  obtain ⟨q, -, hq⟩ := P1848.rest_germ S hL hR hd
  let G := gaugeMap .marks (x.sphere ω).1
  refine .inr ⟨G.symm q, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hc⟩ := Metric.continuous_iff.1 G.symm.continuous q ε hε
  filter_upwards [c1 n (f1 n hn).1 (f1 n hn).2, hq δ hδ] with j ⟨y, y1, y2⟩ h2
  refine ⟨y, y2, ?_⟩
  have h3 := hc _ (h2 y y1)
  rwa [show G.symm (gaugePlacement .marks x ω j y) = x.primary.placement ω j y from G.symm_apply_apply _] at h3
end one

theorem loops_ae (hB : Base) (C : Case) : ∀ᵐ ω ∂C.x.primary.law, LoopsFit C.x ω := by
  obtain ⟨h1, h3, hT, hC, h9⟩ := hB
  have h8 : ∀ᵐ ω ∂C.x.primary.law, LoopsApart (gaugeTarget .marks (C.x.sphere ω).1) := by
    obtain ⟨hm, he, -⟩ := P701.target_law hC C.blocks.1
    have h10 : ∀ᵐ p ∂(P701.sphereLoops.prod (P701.heightLaw C.kind)), LoopsApart p.1 := Measure.quasiMeasurePreserving_fst.ae (P1842.Gap1_of hC h9)
    exact ae_of_ae_map hm.aemeasurable (he.ae_le h10)
  filter_upwards [h8, P1843.Gap2_of h1 h3 hT hC h9 C.kind C.Ω C.x C.blocks.1] with ω g1 g2 using g2 g1

/-- **Rings of the block.** -/
theorem rings : Rings := by
  intro hB C
  have h1 := hB.1
  have h3 := hB.2.1
  have hp := P599.marked_of_surface C.kind C.x C.blocks.1
  have up : ∀ {q : C.Ω → Prop}, (∀ᵐ ω ∂C.x.primary.law, q ω) → ∀ᵐ s ∂allChartMeasure C.x.primary C.c, q s.1 := fun h =>
    (P1621.charts_ac C.x C.c).ae_le (Measure.quasiMeasurePreserving_fst.ae h)
  filter_upwards [ae_restrict_of_ae (good_ae h1 h3 hp), real_ae h1 h3 hp C.c, up (P1848.sam_ae h1 h3 C.blocks.1), up (loops_ae hB C)]
    with s ⟨S, g, hf⟩ hc M hL k κ hk hκ hne a ha
  obtain ⟨d, hd⟩ := id hk
  obtain ⟨i, r, H⟩ := num_of_kind (S := C.scene 0 s) hd
  have hκ' := kind_of_num H hk
  have hr : isRing r = true := by
    rcases of_long (r := r) (hκ'.symm ▸ hκ) with ⟨n, y, z, rfl⟩ | ⟨a, ε, rfl⟩ | ⟨a, ε, t, u, rfl⟩ | ⟨t, u, rfl⟩
    · exact absurd hκ'.symm hne
    all_goals rfl
  have hk' : (C.c.groups.getD C.b.val [])[k]? = some i := H.1
  have hi : (mosaicRequests C.c.key.requests)[i]? = some r := H.2
  have hl : Legal C.x.primary s.1 s.2 C.c.key.requests := hc.mono fun j hj => hj.1.2.1
  obtain ⟨N, hN⟩ := code_ev g hl hi hr
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (chart C s).continuous) ε hε
  obtain ⟨η, hη, hsm⟩ := part_small S g hl hi hr ha.1 (half_pos hδ)
  obtain ⟨u, u1, u2⟩ := exists_rat_btwn (show a - η < a by linarith)
  obtain ⟨u', u3, u4⟩ := exists_rat_btwn (show a < a + η by linarith)
  refine ⟨u, u', u2, u3, ?_⟩
  simp only [between_eq hk hκ, cell_part hk' hi]
  have hF := one_piece S g hf hc hi hr hN u (min u' 1)
  rcases shape_point M hL hr hF with h | ⟨q, hq⟩
  · refine ⟨(OnePoint.infty : OnePoint ℂ), h.mono fun j hj w hw => ?_⟩
    rw [hj, image_empty] at hw
    exact absurd hw (notMem_empty w)
  · refine ⟨chart C s q, ?_⟩
    filter_upwards [hq (δ / 2) (half_pos hδ), hsm u u' u1 u3 u4] with j ⟨y, y1, y2⟩ h2
    rintro _ ⟨w, hw, rfl⟩
    have h4 := h2 _ (mem_image_of_mem _ hw) _ (mem_image_of_mem _ y1)
    exact hu ((dist_triangle _ _ _).trans_lt ((add_lt_add h4 y2).trans_eq (add_halves δ)))
end CriticalFK.P2047
#print axioms CriticalFK.P2047.shape_point
#print axioms CriticalFK.P2047.part_small
#print axioms CriticalFK.P2047.rings
