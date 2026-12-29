import CriticalFK.P469BankRead
import CriticalFK.P290Kern

/-! P766: one cut surface, one side of the line. A real point with a half ball which the line does not meet is an outer point of one piece, and this
piece contains the half ball; the lengths of the bank up to the closing point of a piece are the lengths of the pieces up to this one. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.K
open S41
open MoT.S13V (PieceOn)
open MoT.Anc (outerImage)

theorem off_null {N : Set ℝ} (h : volume N = 0) {a b : ℝ} (hab : a < b) : ∃ x ∈ Ioo a b, x ∉ N := by
  by_contra hn
  push Not at hn
  have h0 : 0 < volume (Ioo a b) := by rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
  exact h0.ne' (measure_mono_null hn h)

/-- The half ball. -/
def hb (v ε : ℝ) : Set ℂ := {z | z ∈ H ∧ ‖z - v‖ < ε}

theorem hb_conn (v ε : ℝ) : IsPreconnected (IGBlueprint.pt '' hb v ε) := by
  refine IsPreconnected.image ?_ _ OnePoint.continuous_coe.continuousOn
  have h1 : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_im_gt 0
  have e : hb v ε = {z : ℂ | 0 < z.im} ∩ Metric.ball (v : ℂ) ε := by
    ext z; simp only [hb, mem_inter_iff, Metric.mem_ball, dist_eq_norm]; rfl
  rw [e]
  exact (h1.inter (convex_ball _ _)).isPreconnected

variable {c : Curve} {s : Side} {p q : Piece}

theorem outer_near (hp : PieceOn c s p) {v : ℝ} (hv : v ∈ outerImage p.F s (Ioi 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ hb v ε, IGBlueprint.pt z ∈ p.U := by
  obtain ⟨x, -, e⟩ := hv
  have h1 : realPt v ∈ closure p.U := by
    have hE := (hp.2 s).1.1
    have h2 : p.F (realPt (s.sign * x)) ∈ closure (p.F '' half) := hE.2.image_closure ⟨_, Lib.N9_8.realPt_mem_closure_half _, rfl⟩
    rw [e] at h2
    exact closure_mono (image_subset_iff.2 hE.1.2.2.1.mapsTo) h2
  have ho : IsOpen (IGBlueprint.pt '' Metric.ball (v : ℂ) ε) := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  obtain ⟨_, ⟨z, hz, rfl⟩, hzU⟩ := mem_closure_iff.1 h1 _ ho ⟨(v : ℂ), Metric.mem_ball_self hε, rfl⟩
  have hs : p.U ⊆ half := by
    obtain ⟨z, -, e⟩ := hp.1
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  exact ⟨z, ⟨S13C0.pt_mem.1 (hs hzU), by rwa [Metric.mem_ball, dist_eq_norm] at hz⟩, hzU⟩

theorem ball_sub (hp : PieceOn c s p) {v ε : ℝ} (hB : ∀ z ∈ hb v ε, IGBlueprint.pt z ∉ c.trace) {z : ℂ} (hz : z ∈ hb v ε) (hzU : IGBlueprint.pt z ∈ p.U) :
    IGBlueprint.pt '' hb v ε ⊆ p.U := by
  have hsub : IGBlueprint.pt '' hb v ε ⊆ half \ c.trace := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨S13C0.pt_mem.2 hw.1, hB w hw⟩
  obtain ⟨y, -, e⟩ := P290.dom_comp hp
  rw [e] at hzU ⊢
  rw [connectedComponentIn_eq hzU]
  exact (hb_conn v ε).subset_connectedComponentIn (mem_image_of_mem _ hz) hsub

/-- **A real point which the line does not meet nearby is an outer point of one piece.** -/
theorem near_piece (hc : Good c) (h0 : volume c.realTrace = 0) {v ε : ℝ} (hv : 0 < s.sign * v) (hε : 0 < ε)
    (hB : ∀ z ∈ hb v ε, IGBlueprint.pt z ∉ c.trace) :
    ∃ p, PieceOn c s p ∧ v ∈ outerImage p.F s (Ioi 0) ∧ IGBlueprint.pt '' hb v ε ⊆ p.U := by
  set δ := min (ε / 2) (s.sign * v) with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hε) hv
  have hsg := P291.sgn s v
  have habs : |s.sign| = 1 := by cases s <;> simp [Side.sign]
  have key : ∀ w ∈ Ioo (s.sign * v - δ) (s.sign * v + δ), s.sign * w ∉ c.realTrace →
      ∃ p, PieceOn c s p ∧ s.sign * w ∈ outerImage p.F s (Ioi 0) ∧ IGBlueprint.pt '' hb v ε ⊆ p.U := by
    intro w hw hn
    have hw0 : 0 < w := by have := min_le_right (ε / 2) (s.sign * v); linarith [hw.1]
    have hray : s.sign * w ∈ s.ray := by show 0 < s.sign * (s.sign * w); rw [P291.sgn]; exact hw0
    obtain ⟨p, hp, hvp⟩ := P291.cover_outer hc hray hn
    obtain ⟨z, hz, hzU⟩ := outer_near hp hvp (half_pos hε)
    have hz' : z ∈ hb v ε := by
      refine ⟨hz.1, ?_⟩
      have h1 : ‖((s.sign * w : ℝ) : ℂ) - v‖ < ε / 2 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have : s.sign * w - v = s.sign * (w - s.sign * v) := by rw [mul_sub, hsg]
        rw [this, abs_mul, habs, one_mul, abs_lt]
        have := min_le_left (ε / 2) (s.sign * v)
        constructor <;> linarith [hw.1, hw.2]
      calc ‖z - v‖ = ‖(z - ((s.sign * w : ℝ) : ℂ)) + (((s.sign * w : ℝ) : ℂ) - v)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ < ε := by linarith [hz.2]
    exact ⟨p, hp, hvp, ball_sub hp hB hz' hzU⟩
  have hN : volume ((fun x => s.sign * x) ⁻¹' c.realTrace) = 0 := by
    have : MeasurePreserving (fun x : ℝ => s.sign * x) volume volume := by
      cases s
      · simpa [Side.sign] using Measure.measurePreserving_neg (volume : Measure ℝ)
      · have : (fun x : ℝ => Side.right.sign * x) = id := by funext x; simp [Side.sign]
        rw [this]; exact MeasurePreserving.id _
    exact this.quasiMeasurePreserving.preimage_null h0
  obtain ⟨w1, h1, n1⟩ := off_null hN (show s.sign * v - δ < s.sign * v by linarith)
  obtain ⟨w2, h2, n2⟩ := off_null hN (show s.sign * v < s.sign * v + δ by linarith)
  obtain ⟨p, hp, i1, u1⟩ := key w1 ⟨h1.1, by linarith [h1.2]⟩ n1
  obtain ⟨q, hq, i2, u2⟩ := key w2 ⟨by linarith [h2.1], h2.2⟩ n2
  have hz : (⟨v, ε / 2⟩ : ℂ) ∈ hb v ε := by
    refine ⟨show 0 < ε / 2 by linarith, ?_⟩
    have : (⟨v, ε / 2⟩ : ℂ) - v = ((ε / 2 : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith
  have hU := (P290.same_dom hc hp hq (u1 (mem_image_of_mem _ hz)) (u2 (mem_image_of_mem _ hz))).2
  rw [← S13P1.outer_same hc hp hq hU] at i2
  refine ⟨p, hp, ?_, u1⟩
  obtain ⟨G, hG, mG, cG, e⟩ := S13O.outer_ray hp
  have back : ∀ w, s.sign * w ∈ outerImage p.F s (Ioi 0) → ∃ x > 0, G x = w := by
    rintro w ⟨x, hx, ex⟩
    rw [e x hx] at ex
    exact ⟨x, hx, mul_left_cancel₀ (P291.sgn_ne s) (S13O.realPt_inj ex)⟩
  obtain ⟨x1, hx1, e1⟩ := back _ i1
  obtain ⟨x2, hx2, e2⟩ := back _ i2
  have hx12 : x1 < x2 := (mG.lt_iff_lt hx1 hx2).1 (by rw [e1, e2]; linarith [h1.2, h2.1])
  obtain ⟨x, hx, ex⟩ := intermediate_value_Icc hx12.le (cG.mono fun x hx => lt_of_lt_of_le hx1 hx.1)
    (show s.sign * v ∈ Icc (G x1) (G x2) by rw [e1, e2]; exact ⟨h1.2.le, h2.1.le⟩)
  have hx0 : 0 < x := lt_of_lt_of_le hx1 hx.1
  exact ⟨x, hx0, by rw [e x hx0, ex, P291.sgn]⟩

/-! ## Lengths -/

variable {P : Cut} {d : CutData} {m : ℕ}

/-- A list of one side as a part of a pair of lists. -/
theorem pair_of (hg : GoodCut 2 P) (hd : d.Of 2 half (walls (sideOf s)) P.raw) : ∃ D : Side → CutData, IsCut 2 P.raw D ∧ D s = d := by
  obtain ⟨D, hD⟩ := hg.2.2.1
  refine ⟨Function.update D s d, fun t => ?_, Function.update_self ..⟩
  by_cases h : t = s
  · subst h; rw [Function.update_self]; exact hd
  · rw [Function.update_of_ne h]; exact hD t

/-- The end of the ray of a piece is the closing point. -/
theorem ray_lim {c : Curve} {t : Side} {p : Piece} (hp : PieceOn c t p) : Tendsto (fun x : ℝ => p.F (realPt (t.sign * x))) atTop (𝓝 (p.F pole)) := by
  have h1 : Tendsto (fun x : ℝ => realPt (t.sign * x)) atTop (𝓝[closure half] pole) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun x => Lib.N9_8.realPt_mem_closure_half _⟩
    show Tendsto (fun x : ℝ => (OnePoint.some ((t.sign * x : ℝ) : ℂ) : OnePoint ℂ)) atTop (𝓝 OnePoint.infty)
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have : (fun x : ℝ => ‖((t.sign * x : ℝ) : ℂ)‖) = fun x => |x| := by
      funext x; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, show |t.sign| = 1 by cases t <;> simp [Side.sign], one_mul]
    rw [this]; exact tendsto_abs_atTop_atTop
  exact ((hp.2 t).1.1.2 pole S26B.ends_frontier.2.1).tendsto.comp h1

/-- A finite closing point is real. -/
theorem pole_real {c : Curve} {t : Side} {p : Piece} (hp : PieceOn c t p) {z : ℂ} (e : p.F pole = IGBlueprint.pt z) :
    ∃ V : ℝ, p.F pole = realPt (t.sign * V) := by
  obtain ⟨G, hG, mG, cG, e1⟩ := S13O.outer_ray hp
  have h1 := ray_lim hp
  rw [e] at h1
  have h2 : Tendsto (fun x : ℝ => (((t.sign * G x : ℝ) : ℂ) : OnePoint ℂ)) atTop (𝓝 (z : OnePoint ℂ)) := by
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx using e1 x hx
  have h3 := (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 h2
  have h4 : z.im = 0 := by
    have := (Complex.continuous_im.tendsto z).comp h3
    refine tendsto_nhds_unique this ?_
    simp [Function.comp_def]
  refine ⟨t.sign * z.re, ?_⟩
  rw [e, P291.sgn]
  exact congrArg OnePoint.some (Complex.ext rfl h4)

/-- **Lengths up to the closing point.** -/
theorem end_pos (hg : GoodCut 2 P) (hd : d.Of 2 half (walls (sideOf s)) P.raw) (hm : (d.out m).isSome) {V : ℝ} (hV : (d.piece m).F pole = realPt (s.sign * V)) :
    chainStart 2 d.out s m + len 2 s (fieldAt d.out m) = bank 2 P.1 s (Ioo 0 V) ∧
    ∀ x y : ℝ, 0 < x → (d.piece m).F (realPt (s.sign * x)) = realPt (s.sign * y) →
      0 < y ∧ y < V ∧ chainStart 2 d.out s m + bank 2 (fieldAt d.out m) s (Ioc 0 x) = bank 2 P.1 s (Ioc 0 y) := by
  obtain ⟨D, hD, e0⟩ := pair_of hg hd
  have hL : P291.Lst P s d := e0 ▸ P469.goodCut_lst hg hD s
  have hm' : ((D s).out m).isSome := by rw [e0]; exact hm
  have hp := hL.piece m hm
  obtain ⟨G, hG, mG, cG, e⟩ := S13O.outer_ray hp
  have hpos : ∀ x > 0, chainStart 2 d.out s m + bank 2 (fieldAt d.out m) s (Ioc 0 x) = bank 2 P.1 s (Ioc 0 (G x)) := fun x hx =>
    by have h := P469.goodCut_outer_pos hg hD s hm' hx (by rw [e0]; exact e x hx)
       rwa [e0] at h
  have hlim : Tendsto G atTop (𝓝 V) := by
    have h2 := ray_lim hp
    rw [hV] at h2
    have h3 : Tendsto (fun x => realPt (s.sign * G x)) atTop (𝓝 (realPt (s.sign * V))) := by
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx using e x hx
    have h4 := (S13O.isInducing_realPt.tendsto_nhds_iff).2 h3
    have h5 := h4.const_mul s.sign
    simpa only [P291.sgn] using h5
  have hlt : ∀ x > 0, G x < V := fun x hx => by
    have h1 : G (x + 1) ≤ V := ge_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop (x + 1)] with z hz
      exact mG.monotoneOn (show (0 : ℝ) < x + 1 by linarith) (show (0 : ℝ) < z by linarith) hz)
    exact (mG hx (show (0 : ℝ) < x + 1 by linarith) (by linarith)).trans_le h1
  refine ⟨?_, fun x y hx hy => ?_⟩
  · have t1 : Tendsto (fun n : ℕ => bank 2 (fieldAt d.out m) s (Ioc 0 ((n : ℝ) + 1))) atTop (𝓝 (len 2 s (fieldAt d.out m))) := by
      have hu : (⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ) + 1)) = Ioi 0 := by
        ext x; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
        exact ⟨fun ⟨n, h⟩ => h.1, fun h => by obtain ⟨n, hn⟩ := exists_nat_ge x; exact ⟨n, h, by linarith⟩⟩
      have e1 : len 2 s (fieldAt d.out m) = bank 2 (fieldAt d.out m) s (Ioi 0) := by
        rw [P291.len_bank, P291.bank_restrict, Measure.restrict_apply_univ, Measure.restrict_apply_self]
      rw [e1, ← hu]
      exact tendsto_measure_iUnion_atTop fun a b hab => Ioc_subset_Ioc_right (by simpa using hab)
    have t2 : Tendsto (fun n : ℕ => bank 2 P.1 s (Ioc 0 (G ((n : ℝ) + 1)))) atTop (𝓝 (bank 2 P.1 s (Ioo 0 V))) := by
      have hn : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
      have hu : (⋃ n : ℕ, Ioc (0 : ℝ) (G ((n : ℝ) + 1))) = Ioo 0 V := by
        ext x; simp only [mem_iUnion, mem_Ioc, mem_Ioo]
        refine ⟨fun ⟨n, h⟩ => ⟨h.1, h.2.trans_lt (hlt _ (hn n))⟩, fun h => ?_⟩
        have := (hlim.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually (lt_mem_nhds h.2)
        obtain ⟨n, hn'⟩ := this.exists
        exact ⟨n, h.1, le_of_lt hn'⟩
      rw [← hu]
      exact tendsto_measure_iUnion_atTop fun a b hab => Ioc_subset_Ioc_right (mG.monotoneOn (hn a) (hn b) (by simpa using hab))
    refine tendsto_nhds_unique ?_ t2
    have t3 := (tendsto_const_nhds (x := chainStart 2 d.out s m)).add t1
    exact t3.congr fun n => hpos _ (by positivity)
  · have ey : y = G x := mul_left_cancel₀ (P291.sgn_ne s) (S13O.realPt_inj (hy.symm.trans (e x hx)))
    rw [ey]; exact ⟨hG x hx, hlt x hx, hpos x hx⟩

end CriticalFK.P766.K
