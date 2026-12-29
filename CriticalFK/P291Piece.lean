import CriticalFK.P291Inv
import CriticalFK.S41DefsCut
import CriticalFK.P88Canon
import MoT.S13OB
import MoT.S13VC
import MoT.Sk15JoinG

/-! P291, part 5: one piece. The outer length is the ambient length, and the lengths of the piece change by the exact rule when a
continuous function is added to the ambient field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P291
open S41 MoT.S13V

/-- The unit of the length. -/
def unit : ℝ≥0∞ := ENNReal.ofReal (S04.boundaryScale 2)

theorem lenM_two (h : HField) : lenM 2 h = unit • cr h := by
  unfold lenM S04.halfLength S04.boundaryInitial unit; rw [ite_eq_left rfl]

theorem sgn (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by cases s <;> simp [Side.sign]
theorem sgn_ne (s : Side) : s.sign ≠ 0 := by cases s <;> simp [Side.sign]

/-- The reflection to the bank `s`. -/
def rf (s : Side) : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ s.sign (sgn_ne s)
theorem rf_apply (s : Side) (x : ℝ) : rf s x = s.sign * x := rfl

theorem bank_eq (h : HField) (s : Side) : bank 2 h s = unit • ((cr h).restrict s.ray).map (rf s) := by
  have e : (rf s) ⁻¹' Ioi 0 = s.ray := rfl
  unfold S41.bank
  rw [show (fun x => s.sign * x) = rf s from rfl, lenM_two, Measure.map_smul, Measure.restrict_smul,
    (rf s).measurableEmbedding.restrict_map, e]
  exact (rf s).measurable.aemeasurable

theorem bank_apply (h : HField) (s : Side) {B : Set ℝ} (hB : B ⊆ Ioi 0) (_ : MeasurableSet B) :
    bank 2 h s B = unit * cr h ((fun x => s.sign * x) '' B) := by
  have e : (rf s) ⁻¹' B = (fun x => s.sign * x) '' B := (congrFun (Set.image_eq_preimage_of_inverse (sgn s) (sgn s)) B).symm
  rw [bank_eq, Measure.smul_apply, smul_eq_mul, (rf s).measurableEmbedding.map_apply, e, Measure.restrict_apply']
  · rw [inter_eq_left.2]
    rintro _ ⟨x, hx, rfl⟩
    show 0 < s.sign * (s.sign * x)
    rw [sgn]; exact hB hx
  · exact measurableSet_lt measurable_const (measurable_const_mul _)

theorem len_bank (h : HField) (s : Side) : len 2 s h = bank 2 h s univ := by
  unfold S41.bank len
  rw [Measure.restrict_apply_univ, Measure.map_apply (measurable_const_mul _) measurableSet_Ioi]; rfl

theorem lint_bank (h : HField) (s : Side) (f : ℝ → ℝ≥0∞) : ∫⁻ x, f x ∂bank 2 h s = unit * ∫⁻ x in s.ray, f (s.sign * x) ∂cr h := by
  rw [bank_eq, lintegral_smul_measure, (rf s).measurableEmbedding.lintegral_map]; rfl

theorem crit_local {g : HField} (H : CG {0}ᶜ g) {I : Set ℝ} (hI : IsOpen I) (hI0 : I ⊆ {0}ᶜ) :
    S04.boundaryCritical hWin I g = (cr g).restrict I := by
  have hf : FlatEdge hWin I := ⟨hI, fun x hx => flat.2 x (hI0 hx)⟩
  have h := P62.Boundary.limit_restrict le_rfl hf hI0 (H.spec flat.1) H.event
  rw [P62.Boundary.restrict_self] at h
  exact crit_eq hI h

/-! ## Finite points -/

theorem value_cont (w : ℂ) : ContinuousAt value (pt w) := by
  have h : 𝓝 (pt w) = map pt (𝓝 w) := (OnePoint.isOpenEmbedding_coe.map_nhds_eq w).symm
  show Tendsto value (𝓝 (pt w)) (𝓝 w)
  rw [h, tendsto_map'_iff]
  exact tendsto_id

theorem pt_value {q : Sph} (h : q ≠ pole) : pt (value q) = q := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  rfl

theorem im_nonneg {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := by
  have h1 : z ∈ pt ⁻¹' closure half := h
  rw [show (pt : ℂ → Sph) = ((↑) : ℂ → OnePoint ℂ) from rfl,
    OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage OnePoint.continuous_coe] at h1
  have h2 : ((↑) : ℂ → OnePoint ℂ) ⁻¹' half ⊆ {w : ℂ | 0 ≤ w.im} := fun w hw => le_of_lt (show 0 < w.im from S13C0.pt_mem.1 hw)
  exact closure_minimal h2 (isClosed_le continuous_const Complex.continuous_im) h1

/-- The point of the curve at the time `t`. -/
def cv (c : Curve) (t : ℝ) : ℂ := value (c.run t)

variable {c : Curve} {s : Side} {p : Piece} {h : HField}

theorem run_ne (hc : Good c) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : c.run t ≠ pole := fun e =>
  ht.2.ne (hc.1 (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ (e.trans (show c.run 1 = pole from hc.2.2.1).symm))

theorem cv_pt (hc : Good c) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : pt (cv c t) = c.run t := pt_value (run_ne hc ht)

theorem cv_im (hc : Good c) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 ≤ (cv c t).im :=
  im_nonneg (by rw [cv_pt hc ht]; exact hc.2.2.2 (Lib.N9_8.run_mem_trace c t))

theorem cv_cont (hc : Good c) : ContinuousOn (cv c) (Ioo 0 1) := fun t ht => by
  have h1 := value_cont (cv c t)
  rw [cv_pt hc ht] at h1
  exact (h1.comp (Lib.N17_2Window.continuous_run c).continuousAt).continuousWithinAt

theorem cv_inj (hc : Good c) : InjOn (cv c) (Ioo 0 1) := fun t ht t' ht' e =>
  hc.1 (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht') (by rw [← cv_pt hc ht, ← cv_pt hc ht', e])

/-! ## The chart of a piece -/

theorem runs_time (hp : PieceOn c s p) {x : ℝ} (hx : 0 < x) : p.u s.opp x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, -, h2, -, -, h3, -⟩ := runs_in hp
  have : p.u s.opp x ∈ Ioo (p.a s.opp) (p.b s.opp) := h3 ▸ mem_image_of_mem _ (show x ∈ Ioi (0 : ℝ) from hx)
  exact ⟨h1.trans_lt this.1, this.2.trans_le h2⟩

theorem piece_conf (hp : PieceOn c s p) : Conf (localCoord p.F) hWin hWin := (S13O.piece_fin hp).1

/-- The inner bank of the piece is the curve. -/
theorem coord_trunk (hp : PieceOn c s p) {x : ℝ} (hx : 0 < x) :
    localCoord p.F ((s.opp.sign * x : ℝ) : ℂ) = cv c (p.u s.opp x) := by
  show value (p.F (realPt (s.opp.sign * x))) = value (c.run _)
  rw [(runs_in hp).2.2.2.2.2.2 x hx]

theorem side_or (t s : Side) : t = s ∨ t = s.opp := by cases s <;> cases t <;> simp [Side.opp]

theorem real_side {x : ℝ} (hx : x ≠ 0) (s : Side) : ∃ t, (t = s ∨ t = s.opp) ∧ 0 < t.sign * x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨.left, side_or _ _, by simp [Side.sign, h]⟩
  · exact ⟨.right, side_or _ _, by simp [Side.sign, h]⟩

theorem piece_ne (hc : Good c) (hp : PieceOn c s p) {z : ℂ} (hz : z ∈ points hWin ∪ onLine {0}ᶜ) : p.F (pt z) ≠ pole := by
  rcases hz with hz | ⟨x, hx, rfl⟩
  · rw [(S13O.piece_fin hp).2 z hz]; exact OnePoint.coe_ne_infty _
  · obtain ⟨t, rfl | rfl, ht⟩ := real_side hx s
    · obtain ⟨G, -, -, -, e⟩ := S13O.outer_ray hp
      have := e _ ht
      rw [sgn] at this
      rw [show pt (x : ℂ) = realPt x from rfl, this]; exact OnePoint.coe_ne_infty _
    · have := (runs_in hp).2.2.2.2.2.2 _ ht
      rw [sgn] at this
      rw [show pt (x : ℂ) = realPt x from rfl, this]
      exact run_ne hc (runs_time hp ht)

theorem coord_cont (hc : Good c) (hp : PieceOn c s p) : ContinuousOn (localCoord p.F) (points hWin ∪ onLine {0}ᶜ) := by
  have h1 : ContinuousOn (fun z : ℂ => p.F (pt z)) (points hWin ∪ onLine {0}ᶜ) := by
    refine (hp.2 s).1.1.2.comp OnePoint.continuous_coe.continuousOn ?_
    rintro z (hz | ⟨x, -, rfl⟩)
    · exact subset_closure (S13C0.pt_mem.2 hz)
    · exact Lib.N9_8.realPt_mem_closure_half _
  intro z hz
  have h2 := value_cont (value (p.F (pt z)))
  rw [pt_value (piece_ne hc hp hz)] at h2
  exact ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => p.F (pt z)) h2 (h1 z hz)

/-- **The outer length of a piece is the ambient length.** -/
theorem outer_rule (hp : PieceOn c s p) (Hc : CG {0}ᶜ h) (Hg : CG {0}ᶜ (chg 2 hWin (localCoord p.F) h)) {B : Set ℝ} (hB : B ⊆ Ioi 0)
    (hm : MeasurableSet B) : bank 2 (chg 2 hWin (localCoord p.F) h) s B = lenM 2 h (outerImage p.F s B) := by
  obtain ⟨hC, hF⟩ := S13O.piece_fin hp
  obtain ⟨G, hG, mG, cG, e⟩ := S13O.outer_ray hp
  have hop : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have h0 : s.ray ⊆ {0}ᶜ := fun x hx h => by
    rw [mem_singleton_iff.1 h] at hx
    have : 0 < s.sign * 0 := hx
    simp at this
  have hE : EdgeChart (localCoord p.F) hWin hWin s.ray {0}ᶜ fun v => s.sign * G (s.sign * v) := by
    refine ⟨hC, ⟨hop, fun x hx => flat.2 x (h0 hx)⟩, fun v hv => ⟨?_, ?_⟩⟩
    · exact mul_ne_zero (sgn_ne s) (hG _ hv).ne'
    · have h2 : Tendsto (fun z => p.F (pt z)) (𝓝[H] (v : ℂ)) (𝓝 (p.F (realPt v))) :=
        Lib.N6_6.tendsto_chart (hp.2 s).1.1.2 (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin
      have h3 : p.F (realPt v) = realPt (s.sign * G (s.sign * v)) := by
        have := e _ hv
        rwa [sgn] at this
      rw [h3] at h2
      refine OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 (h2.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with z hz using hF z hz
  have hsub : (fun x => s.sign * x) '' B ⊆ s.ray := by
    rintro _ ⟨x, hx, rfl⟩
    show 0 < s.sign * (s.sign * x)
    rw [sgn]; exact hB hx
  have hm' : MeasurableSet ((fun x => s.sign * x) '' B) := (rf s).measurableEmbedding.measurableSet_image.2 hm
  have h1 := (cg_chart flat Hc hE).2 _ hsub hm'
  rw [crit_local Hg hop h0, Measure.restrict_apply hm', inter_eq_left.2 hsub] at h1
  rw [bank_apply _ _ hB hm, h1, lenM_two, Measure.smul_apply, smul_eq_mul]
  congr 2
  ext v
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by rw [e x (hB hx)]; simp only [sgn]⟩
  · rintro ⟨x, hx, h2⟩
    rw [e x (hB hx)] at h2
    exact ⟨_, ⟨x, hx, rfl⟩, by simp only [sgn]; exact S13O.realPt_inj h2⟩

/-- **Adding a continuous function to the ambient field.** -/
theorem shift_rule (hc : Good c) (hp : PieceOn c s p) (Hg : CG {0}ᶜ (chg 2 hWin (localCoord p.F) h)) {u : ℂ → ℝ} (hu : Continuous u) :
    len 2 s.opp (chg 2 hWin (localCoord p.F) (h + regular hWin u)) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (u (cv c (p.u s.opp x)))) ∂bank 2 (chg 2 hWin (localCoord p.F) h) s.opp := by
  have hr : MeasurableSet s.opp.ray := measurableSet_lt measurable_const (measurable_const_mul _)
  rw [S03S2.chg_add 2 (piece_conf hp) h hu.continuousOn]
  have h1 := (cg_add flat Hg (hu.comp_continuousOn (coord_cont hc hp))).2
  rw [lint_bank]
  unfold len
  rw [lenM_two, Measure.smul_apply, smul_eq_mul]
  congr 1
  show S04.boundaryCritical hWin {0}ᶜ _ _ = _
  rw [show (fun z => u (localCoord p.F z)) = u ∘ localCoord p.F from rfl, h1, withDensity_apply _ hr]
  refine setLIntegral_congr_fun hr fun x hx => ?_
  have := coord_trunk hp (show 0 < s.opp.sign * x from hx)
  rw [sgn] at this
  simp only [Function.comp_apply, this]

end CriticalFK.P291
