import CriticalFK.P434Return
import IGBlueprint.Lib.N8_3FinBack
import IGBlueprint.Lib.N8_3FinRst
import IGBlueprint.Lib.N27_4_ReturnData

/-! P434, part 9: the deterministic step. If the line `b` with a far mark has the same past as `a` at a time `t` with good properties of `a`, and the
curve restarted at `t` misses the two images of 0, then `b` equals `a` up to `t`, and after `t` both stay outside a ball. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P434

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N8_3Fin (Big not_big Back not_back Tight Hit gapR gapL)

theorem cts_all {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g) {t : ℝ≥0}
    (h : ∀ q : ℚ, f (min (q : ℝ).toNNReal t) = g (min (q : ℝ).toNNReal t)) : ∀ u ≤ t, f u = g u := by
  have hd : DenseRange fun q : ℚ => (q : ℝ).toNNReal :=
    (show Function.Surjective Real.toNNReal from fun x => ⟨x, Real.toNNReal_coe⟩).denseRange.comp Rat.denseRange_cast continuous_real_toNNReal
  have h1 : (fun u => f (min u t)) = fun u => g (min u t) :=
    hd.equalizer (hf.comp (continuous_id.min continuous_const)) (hg.comp (continuous_id.min continuous_const)) (funext h)
  intro u hu
  have := congrFun h1 u
  simpa only [min_eq_left hu] using this

theorem close_of {v : Word} {a b : Stage} (ha : N7_3Fin.Facts wBase a) (hal : a.life = ⊤) (hb : N7_3Fin.Facts v b) (hbl : b.life = ⊤)
    {s t : ℝ≥0} {N K Δ R : ℝ} (hst : s < t) (hre : N15_1.RestartTraceAt v t b) (hpast : past t a = past t b) (hbad : b ∉ Bad v t K Δ)
    (hBack : a ∉ Back R s) (hBig : a ∉ Big N s) (hT : a.toDrive ∉ Tight K t) (hΔ : 4 * R + (24 * N + 8 * √s) + N < Δ) (hR : 0 < R) :
    (∀ u ≤ t, b.η u = a.η u) ∧ ∀ u, t ≤ u → R ≤ ‖b.η u‖ ∧ R ≤ ‖a.η u‖ := by
  have hca := N8_3Fin.cont_of ha
  have hcb := N8_3Fin.cont_of hb
  have hW : ∀ u ≤ t, a.W u = b.W u := cts_all ha.frozen.1 hb.frozen.1 fun q => congrFun (congrArg Prod.fst hpast) q
  have hη := (N27_4.eta_eq_of_driver_eq ha.gen hb.gen ha.frozen.1 ha.zero hal hbl hW).1
  have hVL : a.V .left 0 t = b.V .left 0 t := congrArg (fun p : Past => p.2.1) hpast
  have hVR : a.V .right 0 t = b.V .right 0 t := congrArg (fun p : Past => p.2.2) hpast
  have hlt : ∀ r : ℝ≥0, (r : ℝ≥0∞) < a.life := fun r => by rw [hal]; exact ENNReal.coe_lt_top
  -- the gaps are the images of the idle marks
  have hgR : ∀ r : ℝ≥0, gapR a.realDriver r = a.V .right 0 r - a.W r := fun r => by
    have h := N42_1Fin.right_img ha.frozen.1 ha.zero ha.trans (hlt r) (⟨0, by decide⟩ : Fin wBase.right.length)
    have h0 : wBase.xR ⟨0, by decide⟩ = 0 := rfl
    rw [h0] at h
    have h' : a.V .right 0 r = InteractingSLE.MartChar.RealFlow.rightImg a.realDriver 0 r := h
    rw [h', gapR, Drive.realDriver, Real.toNNReal_coe]
  have hgL : ∀ r : ℝ≥0, gapL a.realDriver r = a.W r - a.V .left 0 r := fun r => by
    have h := N42_1Fin.left_img ha.frozen.1 ha.trans (hlt r) (⟨0, by decide⟩ : Fin wBase.left.length)
    have h0 : wBase.xL ⟨0, by decide⟩ = 0 := rfl
    rw [h0, neg_zero] at h
    have h' : a.V .left 0 r = -InteractingSLE.MartChar.RealFlow.rightImg (fun s => -a.realDriver s) 0 r := h
    rw [h', gapL, Drive.realDriver, Real.toNNReal_coe]; ring
  have hKs : K ≤ gapR a.realDriver t ∧ K ≤ gapL a.realDriver t := by
    by_contra h
    refine hT ⟨hal, hca.2, ?_⟩
    rcases not_and_or.1 h with h | h
    · exact .inl (not_le.1 h)
    · exact .inr (not_le.1 h)
  have hmiss : StageMarkov.rpath v t b ∉ Hit (gapR a.realDriver t) Δ ∪ Hit (-gapL a.realDriver t) Δ := fun h => by
    refine hbad ⟨?_, ?_⟩
    · rw [← hVL, ← hVR, ← hW t le_rfl, ← hgR, ← hgL]; exact hKs
    · rwa [hgR, hgL, neg_sub, hVL, hVR, hW t le_rfl] at h
  have hB := not_big hca hBig
  have hbk := not_back hca hal hBack
  have hno := N8_3Fin.no_return (w := v) (a := a) (b := b) hal ha.gen ha.frozen.1 ha.zero hb.gen hb.frozen.1 hb.zero hst.le
    (by rw [hbl]; exact ENNReal.coe_lt_top) hre (fun u hu => ⟨hη u hu, hW u hu⟩) hR hB.1 hbk (by rw [hgR]; exact hB.2.2.1)
    (by rw [hgL]; exact hB.2.2.2) hΔ hmiss
  exact ⟨fun u hu => (hη u hu).symm, fun u hu => ⟨hno u hu, hbk u (hst.le.trans hu)⟩⟩

/-! ## The words -/

theorem wBase_eq : wBase = N6_3.seeded ⟨[], [(0, -1)]⟩ := rfl

theorem inner_ordered : (⟨[], [(0, -1)]⟩ : Word).ordered :=
  (N7_1K.ordered_iff _).2 ⟨⟨List.Pairwise.nil, by simp⟩, List.pairwise_singleton _ _, by simp⟩

theorem inner_cum (s : Side) (r : ℝ) (hr : 0 ≤ r) : (⟨[], [(0, -1)]⟩ : Word).cum s r = s.select 0 (-1) := by
  rw [N6_3.cum_eq']
  cases s
  · rfl
  · show (([(0, -1)] : List (ℝ × ℝ)).map _).sum = _
    simp [hr, Side.select]

theorem base_cum (s : Side) (r : ℝ) (hr : 0 ≤ r) : wBase.cum s r = s.select 0 (-1) := by rw [wBase_eq, N6_3.cum_more, inner_cum s r hr]

theorem base_legal : wBase.legal := ⟨N6_3.ordered_more inner_ordered, fun s r hr => by rw [base_cum s r hr]; cases s <;> norm_num [Side.select]⟩

theorem far_cum {x : ℝ} (hx : x < 0) (s : Side) (r : ℝ) (hr : 0 ≤ r) :
    (wFar x).cum s r = s.select (if -x ≤ r then -1 else 0) (-1) := by
  rw [N6_3.cum_eq']
  cases s
  · show (([(0, 0), (x, -1)] : List (ℝ × ℝ)).map _).sum = _
    simp [abs_of_neg hx, Side.select]
  · show (([(0, 0), (0, -1)] : List (ℝ × ℝ)).map _).sum = _
    simp [hr, Side.select]

theorem far_ordered {x : ℝ} (hx : x < 0) : (wFar x).ordered := by
  refine (N7_1K.ordered_iff _).2 ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show ([(0, 0), (x, -1)] : List (ℝ × ℝ)).Pairwise _
    simpa using hx.le
  · show ∀ m ∈ ([(0, 0), (x, -1)] : List (ℝ × ℝ)), m.1 ≤ 0
    simpa using hx.le
  · show ([(0, 0), (0, -1)] : List (ℝ × ℝ)).Pairwise _
    simp
  · show ∀ m ∈ ([(0, 0), (0, -1)] : List (ℝ × ℝ)), 0 ≤ m.1
    simp

theorem far_legal {x : ℝ} (hx : x < 0) : (wFar x).legal := ⟨far_ordered hx, fun s r hr => by
  rw [far_cum hx s r hr]; cases s
  · simp only [Side.select]; split_ifs <;> norm_num
  · norm_num [Side.select]⟩

theorem far_mild {x : ℝ} (hx : x < 0) : Mild (wFar x) := by
  have hl : ∀ i : Fin 2, (([(0, 0), (x, -1)] : List (ℝ × ℝ)).get i).2 ≤ 0 := fun i => by fin_cases i <;> simp
  have hr : ∀ i : Fin 2, (([(0, 0), (0, -1)] : List (ℝ × ℝ)).get i).2 ≤ 0 := fun i => by fin_cases i <;> simp
  refine ⟨N5_2.ready_of_legal (far_legal hx), (show 0 < 2 from two_pos), (show 0 < 2 from two_pos), hl, hr, ?_, ?_⟩
  · show -1 ≤ ∑ i : Fin 2, (([(0, 0), (x, -1)] : List (ℝ × ℝ)).get i).2
    rw [Fin.sum_univ_two]; simp
  · show -1 ≤ ∑ i : Fin 2, (([(0, 0), (0, -1)] : List (ℝ × ℝ)).get i).2
    rw [Fin.sum_univ_two]; simp

/-- The laws of `Q9_curve`. -/
theorem base_chordal : chordal 4 wBase = adjLaw 4 0 (-1) := by
  refine N14_1.chordal_eq_of_cum ord4.1 base_legal.1 (N3_2.ordered_adj 0 (-1)) fun s r hr => ?_
  rw [base_cum s r hr, N6_3.cum_eq']
  cases s
  · show _ = (([(0, 0)] : List (ℝ × ℝ)).map _).sum
    simp [Side.select]
  · show _ = (([(0, -1)] : List (ℝ × ℝ)).map _).sum
    simp [hr, Side.select]

theorem far_chordal {x : ℝ} (hx : 0 < x) : chordal 4 (wFar (-x)) = chordal 4 ⟨[(-x, -1)], [(0, -1)]⟩ := by
  have ho : (⟨[(-x, -1)], [(0, -1)]⟩ : Word).ordered :=
    (N7_1K.ordered_iff _).2 ⟨⟨List.pairwise_singleton _ _, by simpa using hx.le⟩, List.pairwise_singleton _ _, by simp⟩
  refine N14_1.chordal_eq_of_cum ord4.1 (far_ordered (neg_lt_zero.2 hx)) ho fun s r hr => ?_
  rw [far_cum (neg_lt_zero.2 hx) s r hr, N6_3.cum_eq', neg_neg]
  cases s
  · show _ = (([(-x, -1)] : List (ℝ × ℝ)).map _).sum
    simp [Side.select, abs_of_pos hx]
  · show _ = (([(0, -1)] : List (ℝ × ℝ)).map _).sum
    simp [hr, Side.select]

theorem life_top {v : Word} (hv : v.legal) : ∀ᵐ a ∂stageLaw 4 v, N7_3Fin.Facts v a ∧ a.life = ⊤ :=
  (N7_2Fin.ae_facts ord4 (N5_2.ready_of_legal hv)).mono fun _ h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.2.2.2 hv⟩

end CriticalFK.P434
