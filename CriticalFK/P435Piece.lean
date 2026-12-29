import CriticalFK.P435Skip
import CriticalFK.P291Totals

/-! P435, second cut, part 7: the outer ray of ONE piece: length, bad mark, and the sampling of its points in the ambient surface. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open CriticalFK.P291 (CG rf rf_apply sgn sgn_ne)
open MoT.S15B2 (On)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

variable {c : Curve} {s : Side} {p : Piece} {V : HField}

/-- The chart of a piece on its outer ray, in distances. -/
structure Og (s : Side) (p : Piece) (G : ℝ → ℝ) : Prop where
  pos : ∀ x > 0, 0 < G x
  mono : StrictMonoOn G (Ioi 0)
  cont : ContinuousOn G (Ioi 0)
  eq : ∀ x > 0, p.F (realPt (s.sign * x)) = realPt (s.sign * G x)

theorem exists_og (hp : On c s p) : ∃ G, Og s p G := by
  obtain ⟨G, h1, h2, h3, h4⟩ := S13O.outer_ray hp
  exact ⟨G, h1, h2, h3, h4⟩

variable {G : ℝ → ℝ}

theorem Og.outer (hG : Og s p G) (B : Set ℝ) (hB : B ⊆ Ioi 0) : outerImage p.F s B = (rf s) '' (G '' B) := by
  ext v; constructor
  · rintro ⟨x, hx, e'⟩
    exact ⟨_, ⟨x, hx, rfl⟩, S13O.realPt_inj (by rw [← e', hG.eq x (hB hx)]; rfl)⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, hG.eq x (hB hx)⟩

/-- The chart of the piece carries an open part `I` of its outer ray into an edge `J`. -/
theorem Og.edge (hG : Og s p G) (hp : On c s p) {I J : Set ℝ} (hI : IsOpen I) (hIs : I ⊆ s.ray)
    (hIJ : ∀ v ∈ I, s.sign * G (s.sign * v) ∈ J) : MoT.Anc.EdgeChart (localCoord p.F) hWin hWin I J fun v => s.sign * G (s.sign * v) := by
  obtain ⟨hC, hF⟩ := S13O.piece_fin (c := fun _ => c) hp
  refine ⟨hC, P88.flat_half hI, fun v hv => ⟨hIJ v hv, ?_⟩⟩
  have h2 : Tendsto (fun z => p.F (pt z)) (𝓝[H] (v : ℂ)) (𝓝 (p.F (realPt v))) :=
    Lib.N6_6.tendsto_chart (hp.2 s).1.1.2 (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin
  have h3 : p.F (realPt v) = realPt (s.sign * G (s.sign * v)) := by
    have := hG.eq _ (hIs hv)
    rwa [sgn] at this
  rw [h3] at h2
  refine OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz using hF z hz

theorem og_image (s : Side) (G : ℝ → ℝ) (B : Set ℝ) : (fun v => s.sign * G (s.sign * v)) '' ((rf s) '' B) = (rf s) '' (G '' B) := by
  rw [image_image, image_image]
  refine image_congr fun x _ => ?_
  show s.sign * G (s.sign * (s.sign * x)) = s.sign * G x
  rw [sgn]

/-- A chart which carries the ray `s` into itself, in distances. -/
structure Rm (s : Side) (ψ : ℂ → ℂ) (G : ℝ → ℝ) : Prop where
  pos : ∀ x > 0, 0 < G x
  mono : StrictMonoOn G (Ioi 0)
  cont : ContinuousOn G (Ioi 0)
  edge : MoT.Anc.EdgeChart ψ hWin hWin s.ray s.ray fun v => s.sign * G (s.sign * v)

theorem Og.rm (hG : Og s p G) (hp : On c s p) : Rm s (localCoord p.F) G :=
  ⟨hG.pos, hG.mono, hG.cont, hG.edge hp (open_ray s) subset_rfl (J := s.ray) fun v hv => by
    show 0 < s.sign * (s.sign * _); rw [sgn]; exact hG.pos _ hv⟩

variable {ψ : ℂ → ℂ}

theorem Rm.image_ioo (hG : Rm s ψ G) {a b : ℝ} (ha : 0 < a) (hab : a < b) : Ioo (G a) (G b) ⊆ G '' Ioo a b := by
  have h : Icc a b ⊆ Ioi 0 := fun x hx => ha.trans_le hx.1
  exact intermediate_value_Ioo hab.le (hG.cont.mono h)

theorem Rm.meas (hG : Rm s ψ G) {B : Set ℝ} (hB : B ⊆ Ioi 0) (mB : MeasurableSet B) : MeasurableSet (G '' B) :=
  mB.image_of_continuousOn_injOn (hG.cont.mono hB) (hG.mono.injOn.mono hB)

/-- The inverse, extended to a Borel function. -/
theorem Rm.inv (hG : Rm s ψ G) : ∃ K : ℝ → ℝ, Measurable K ∧ ∀ y > 0, K (G y) = y := by
  have he : MeasurableEmbedding fun y : Ioi (0 : ℝ) => G y := by
    refine ⟨fun a b e => Subtype.ext (hG.mono.injOn a.2 b.2 e), hG.cont.domRestrict.measurable, fun B hB => ?_⟩
    have e1 : (fun y : Ioi (0 : ℝ) => G y) '' B = G '' (Subtype.val '' B) := by rw [image_image]
    rw [e1]
    exact hG.meas (by rintro _ ⟨y, -, rfl⟩; exact y.2) (measurableSet_Ioi.subtype_image hB)
  obtain ⟨K, mK, e⟩ := he.exists_measurable_extend measurable_subtype_coe fun _ => ⟨(0 : ℝ)⟩
  exact ⟨K, mK, fun y hy => congrFun e ⟨y, hy⟩⟩

/-- **The outer ray of a piece has a length, the ambient one.** -/
theorem Rm.ry (hG : Rm s ψ G) (H : Ry s V) : Ry s (chg 2 hWin ψ V) ∧
    ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B → el s (chg 2 hWin ψ V) B = el s V (G '' B) := by
  have hE := hG.edge
  obtain ⟨h1, h2⟩ := P291.cg_chart (flat_ray s) H.cg hE
  obtain ⟨-, h3, h4⟩ := el_chart (flat_ray s) H.cg hE ((measure_mono (subset_univ _)).trans_lt H.fin)
  have h5 : ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B → el s (chg 2 hWin ψ V) B = el s V (G '' B) := fun B hB mB => by
    rw [h4 B hB mB, el_apply H.fin, og_image]
  refine ⟨⟨h1, h3, fun x => ?_, fun O hO hn h0 => ?_⟩, h5⟩
  · by_cases hx : x ∈ s.ray
    · rw [h2 _ (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]; exact H.atom _
    · exact measure_mono_null (singleton_subset_iff.2 hx) (crit_off s _)
  · have h6 : O = (rf s) '' ((rf s) '' O) := by rw [image_image]; simp [rf_apply, sgn]
    have h7 : (rf s) '' O ⊆ Ioi 0 := by rintro _ ⟨x, hx, rfl⟩; exact h0 hx
    have oO : IsOpen ((rf s) '' O) := (rf s).isOpenMap O hO
    obtain ⟨x, hx⟩ := hn.image (rf s)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 oO x hx
    have hx0 : 0 < x := h7 hx
    set b := x + ε / 2 with hbdef
    have hs : Ioo x b ⊆ (rf s) '' O := fun y hy => hb (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hy.1])]; linarith [hy.2])
    have hxb : x < b := by linarith
    have h8 : 0 < el s V (G '' ((rf s) '' O)) :=
      (H.full' isOpen_Ioo (nonempty_Ioo.2 (hG.mono hx0 (hx0.trans hxb) hxb)) fun y hy => (hG.pos x hx0).trans hy.1).trans_le
        (measure_mono ((hG.image_ioo hx0 hxb).trans (image_mono hs)))
    rw [el_apply H.fin] at h8
    rw [h2 O h0 hO.measurableSet, h6, og_image]
    exact pos_of_ne_zero fun h => by rw [h, mul_zero] at h8; exact lt_irrefl _ h8

/-- The points of the outer ray of the piece, sampled in the surface. -/
theorem Rm.lint (hG : Rm s ψ G) (H : Ry s V) {Φ Ψ : ℝ → ℝ≥0∞} (hΨ : Measurable Ψ) (h : ∀ y > 0, Φ (G y) = Ψ y) :
    ∫⁻ y, Ψ y ∂el s (chg 2 hWin ψ V) = ∫⁻ x in G '' Ioi 0, Φ x ∂el s V := by
  set μ := el s (chg 2 hWin ψ V)
  have h1 : μ.restrict (Ioi 0) = μ := Measure.restrict_eq_self_of_ae_mem (el_pos s _)
  have hm : AEMeasurable G μ := by rw [← h1]; exact hG.cont.aemeasurable measurableSet_Ioi
  have hS := hG.meas subset_rfl measurableSet_Ioi
  -- the inverse map
  obtain ⟨K, mK, hK⟩ := hG.inv
  have e : μ.map G = (el s V).restrict (G '' Ioi 0) := by
    refine Measure.ext fun B mB => ?_
    rw [Measure.map_apply_of_aemeasurable hm mB, Measure.restrict_apply mB, ← h1, Measure.restrict_apply' measurableSet_Ioi]
    have hsub : G ⁻¹' B ∩ Ioi 0 ⊆ Ioi (0 : ℝ) := inter_subset_right
    have mP : MeasurableSet (G ⁻¹' B ∩ Ioi 0) := by
      have h3 := measurableSet_Ioi.subtype_image (hG.cont.domRestrict.measurable mB)
      convert h3 using 1
      ext x; constructor
      · rintro ⟨h4, h5⟩; exact ⟨⟨x, h5⟩, h4, rfl⟩
      · rintro ⟨y, h4, rfl⟩; exact ⟨h4, y.2⟩
    rw [(hG.ry H).2 _ hsub mP]
    congr 1; ext x; constructor
    · rintro ⟨y, ⟨h2, h3⟩, rfl⟩; exact ⟨h2, y, h3, rfl⟩
    · rintro ⟨h2, y, h3, rfl⟩; exact ⟨y, ⟨h2, h3⟩, rfl⟩
  have h2 : ∫⁻ y, Ψ y ∂μ = ∫⁻ y, Ψ (K (G y)) ∂μ := lintegral_congr_ae ((el_pos s _).mono fun y hy => by simp only [hK y hy])
  rw [h2, ← lintegral_map' (f := fun x => Ψ (K x)) (hΨ.comp mK).aemeasurable hm, e]
  refine setLIntegral_congr_fun hS ?_
  rintro _ ⟨y, hy, rfl⟩
  show Ψ (K (G y)) = Φ (G y)
  rw [hK y hy, h y hy]

theorem Og.meas (hG : Og s p G) {B : Set ℝ} (hB : B ⊆ Ioi 0) (mB : MeasurableSet B) : MeasurableSet (G '' B) :=
  mB.image_of_continuousOn_injOn (hG.cont.mono hB) (hG.mono.injOn.mono hB)

theorem Og.ry (hG : Og s p G) (hp : On c s p) (H : Ry s V) : Ry s (chg 2 hWin (localCoord p.F) V) ∧
    ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B → el s (chg 2 hWin (localCoord p.F) V) B = el s V (G '' B) := (hG.rm hp).ry H

theorem Og.lint (hG : Og s p G) (hp : On c s p) (H : Ry s V) {Φ Ψ : ℝ → ℝ≥0∞} (hΨ : Measurable Ψ) (h : ∀ y > 0, Φ (G y) = Ψ y) :
    ∫⁻ y, Ψ y ∂el s (chg 2 hWin (localCoord p.F) V) = ∫⁻ x in G '' Ioi 0, Φ x ∂el s V := (hG.rm hp).lint H hΨ h

/-- **The bad mark in a piece.** -/
theorem Og.rq (hG : Og s p G) (hp : On c s p) {q : ℝ} (hq : 0 < q) (H : Rq s q V) : ∃ q', 0 < q' ∧ Rq s q' (chg 2 hWin (localCoord p.F) V) ∧
    S04.boundaryCritical hWin (edg s q') (chg 2 hWin (localCoord p.F) V) univ = S04.boundaryCritical hWin (edg s q) V (outerImage p.F s (Ioi 0)) := by
  obtain ⟨q', h1, h2⟩ : ∃ q', 0 < q' ∧ ∀ y > 0, y ≠ q' → G y ≠ q := by
    by_cases h : ∃ y > 0, G y = q
    · obtain ⟨y, hy, e⟩ := h
      exact ⟨y, hy, fun x hx hne e' => hne (hG.mono.injOn hx hy (e'.trans e.symm))⟩
    · push Not at h; exact ⟨1, one_pos, fun y hy _ => h y hy⟩
  have hE := hG.edge hp (I := edg s q') (J := edg s q) (open_edg s q') (fun x hx => hx.1) fun v hv => by
    have hv0 : 0 < s.sign * v := hv.1
    refine ⟨?_, fun e => h2 _ hv0 (fun e' => hv.2 ?_) (mul_left_cancel₀ (sgn_ne s) e)⟩
    · show 0 < s.sign * (s.sign * _); rw [sgn]; exact hG.pos _ hv0
    · show v = s.sign * q'; rw [← e', sgn]
  obtain ⟨h3, h4⟩ := rq_chart (flat_edg s q) H.cg H.atom hE ((measure_mono (subset_univ _)).trans_lt H.fin)
  refine ⟨q', h1, h3, h4.trans (measure_congr ?_)⟩
  -- one point more or less
  have e1 : outerImage p.F s (Ioi 0) = insert (s.sign * G q') ((fun v => s.sign * G (s.sign * v)) '' edg s q') := by
    rw [hG.outer _ subset_rfl]
    ext x; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      by_cases h : y = q'
      · rw [h]; exact Or.inl rfl
      · refine Or.inr ⟨s.sign * y, ⟨?_, fun e => h (mul_left_cancel₀ (sgn_ne s) e)⟩, by simp only [sgn]; rfl⟩
        show 0 < s.sign * (s.sign * y); rw [sgn]; exact hy
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · exact ⟨_, ⟨q', h1, rfl⟩, rfl⟩
      · exact ⟨_, ⟨s.sign * v, hv.1, rfl⟩, rfl⟩
  rw [e1]
  have : NullSingletonClass (S04.boundaryCritical hWin (edg s q) V) := ⟨H.atom⟩
  exact (insert_ae_eq_self (μ := S04.boundaryCritical hWin (edg s q) V) _ _).symm

end CriticalFK.P435
