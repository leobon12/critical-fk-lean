import CriticalFK.P796Length
import CriticalFK.S49Statements1
import CriticalFK.P612CutUnique
import CriticalFK.P626Charts
import CriticalFK.P617Area
import CriticalFK.P230Law

/-! P796: a cut of the two-ended sphere is invariant under adding a constant to all its fields. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P796
open S49 ST3

def shiftCore (c : ℝ) (I : Core) : Core := (shift I.1 c, I.2)

/-- Only the rings which carry a field are shifted; the others keep their value. -/
def shiftRim (c : ℝ) (O : Rim) : Rim :=
  (O.1, fun n => if ‖O.1‖ ≤ radius n then shift (O.2.1 n) c else O.2.1 n, O.2.2)

def shiftRec {W : Window} (c : ℝ) (r : Rec W) : Rec W :=
  (((shift r.1.1.1 c, r.1.1.2), r.1.2), r.2.1, shiftRim c r.rim, shiftCore c r.core)

theorem shiftCore_back (c : ℝ) (I : Core) : shiftCore (-c) (shiftCore c I) = I :=
  Prod.ext (shift_back _ _) rfl

theorem shiftRim_back (c : ℝ) (O : Rim) : shiftRim (-c) (shiftRim c O) = O := by
  refine Prod.ext rfl (Prod.ext (funext fun n => ?_) rfl)
  change (if ‖O.1‖ ≤ radius n then
    shift (if ‖O.1‖ ≤ radius n then shift (O.2.1 n) c else O.2.1 n) (-c)
    else (if ‖O.1‖ ≤ radius n then shift (O.2.1 n) c else O.2.1 n)) = O.2.1 n
  split_ifs
  · exact shift_back _ _
  · rfl

theorem shiftRec_back {W : Window} (c : ℝ) (r : Rec W) : shiftRec (-c) (shiftRec c r) = r :=
  Prod.ext (Prod.ext (Prod.ext (shift_back _ _) rfl) rfl)
    (Prod.ext rfl (Prod.ext (shiftRim_back _ _) (shiftCore_back _ _)))

theorem measurable_shiftCore (c : ℝ) : Measurable (shiftCore c) :=
  ((P230.measurable_shift_const c).comp measurable_fst).prodMk measurable_snd

theorem measurable_shiftRim (c : ℝ) : Measurable (shiftRim c) := by
  have hf (n : ℕ) : Measurable (fun O : Rim =>
      if ‖O.1‖ ≤ radius n then shift (O.2.1 n) c else O.2.1 n) := by
    have hn : Measurable (fun O : Rim => O.2.1 n) :=
      (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)
    exact Measurable.ite (measurableSet_le measurable_fst.norm measurable_const)
      ((P230.measurable_shift_const c).comp hn) hn
  exact measurable_fst.prodMk ((Measurable.of_eval hf).prodMk
    (measurable_snd.comp measurable_snd))

theorem measurable_shiftRec {W : Window} (c : ℝ) : Measurable (shiftRec (W := W) c) := by
  have h1 : Measurable (fun r : Rec W => r.1.1.1) := measurable_fst.comp (measurable_fst.comp measurable_fst)
  have h2 : Measurable (fun r : Rec W => r.1.1.2) := measurable_snd.comp (measurable_fst.comp measurable_fst)
  have h3 : Measurable (fun r : Rec W => r.1.2) := measurable_snd.comp measurable_fst
  have h4 : Measurable (fun r : Rec W => r.2.1) := measurable_fst.comp measurable_snd
  have h5 : Measurable (fun r : Rec W => r.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have h6 : Measurable (fun r : Rec W => r.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  exact ((((P230.measurable_shift_const c).comp h1).prodMk h2).prodMk h3).prodMk
    (h4.prodMk (((measurable_shiftRim c).comp h5).prodMk ((measurable_shiftCore c).comp h6)))

def shiftEquiv (W : Window) (c : ℝ) : Rec W ≃ᵐ Rec W where
  toFun := shiftRec c
  invFun := shiftRec (-c)
  left_inv := shiftRec_back c
  right_inv r := by simpa only [neg_neg] using shiftRec_back (-c) r
  measurable_toFun := measurable_shiftRec c
  measurable_invFun := measurable_shiftRec (-c)

theorem chart_aemeasurable {r s : ℝ} {U K : Set ℂ} {p : ℂ} {a : ℂ → ℂ}
    (ha : RingChart r U K p a) (hrs : r ≤ s) (h : Fld (ringWin s)) :
    AEMeasurable a (S41.area 2 h) := by
  apply P617.area_aemeasurable
  rw [P615.points_ringWin]
  exact ha.cont.mono fun z hz => Or.inl ⟨hrs.trans_lt hz.1, hz.2⟩

theorem hole_shift {W : Window} (hW : W = pWin ∨ W = deletedPlane) {ρ : Sph} {h : Fld W}
    {Γ : LoopCollection} {L : Loop} {p : ℂ} {O : Rim} {I : Core}
    (H : LoopHole W ρ h Γ L p O I) (c : ℝ) :
    LoopHole W ρ (shift h c) Γ L p (shiftRim c O) (shiftCore c I) := by
  refine ⟨H.simple, H.around, H.sub, ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb, he, hl, ha⟩ := H.inner
    have hc : Conf b pWin W := P626.ringChart_conf_collar hb
      (P613.inner_in_window hW H.simple H.sub) le_rfl
    refine ⟨b, hb, ?_, hl, ?_⟩
    · change shift I.1 c = _
      rw [he]; exact (P65.chg_shift 2 hc _ _).symm
    · change (S41.area 2 (shift I.1 c)).map b = _
      rw [area_shift, area_shift, Measure.restrict_smul, ← ha]
      exact Measure.map_smul _ (chart_aemeasurable hb le_rfl _)
  · obtain ⟨a, ha, hlim, he, hl, hA⟩ := H.outer
    refine ⟨a, ha, hlim, ?_, hl, fun n hn => ?_⟩
    · funext n
      change (if ‖O.1‖ ≤ radius n then shift (O.2.1 n) c else O.2.1 n) =
        (if ‖O.1‖ ≤ radius n then chg 2 (ringWin (radius n)) a (shift h c) else 0)
      rw [he]; unfold rimFields
      by_cases hn : ‖O.1‖ ≤ radius n
      · simp only [ite_eq_left hn]
        exact (P65.chg_shift 2 (P626.ringChart_conf_collar ha inter_subset_left hn) _ _).symm
      · simp only [ite_eq_right hn]
    · change (S41.area 2 (if ‖O.1‖ ≤ radius n then shift (O.2.1 n) c else O.2.1 n)).map a = _
      change ‖O.1‖ ≤ radius n at hn
      rw [ite_eq_left hn, area_shift, area_shift, Measure.restrict_smul]
      refine Eq.trans ?_ (congrArg _ (hA n hn))
      exact Measure.map_smul _ (chart_aemeasurable ha hn _)
  · intro n hn
    change ‖O.1‖ ≤ radius n at hn
    obtain ⟨h1, h2⟩ := H.match_len n hn
    change perim 2 (if ‖O.1‖ ≤ radius n then shift (O.2.1 n) c else O.2.1 n) =
        perim 2 (shift I.1 c) ∧ ∀ a b : ℂ → ℂ, RingChart ‖O.1‖ (outside W L) (flat L.trace) p a →
      RingChart 0 (inside L) (flat L.trace) p b → ∀ t : ℝ,
      b (label 2 (shift I.1 c) t) =
        a (label 2 (if ‖O.1‖ ≤ radius n then shift (O.2.1 n) c else O.2.1 n) (-t))
    rw [ite_eq_left hn, perim_shift (radius_mem n).2, perim_shift zero_lt_one, h1]
    refine ⟨rfl, fun a b ha hb t => ?_⟩
    rw [label_shift zero_lt_one, label_shift (radius_mem n).2]
    exact h2 a b ha hb t
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := H.finite
    have hs := perim_shift zero_lt_one I.1 c
    change (0 < perim 2 (shift I.1 c) ∧ perim 2 (shift I.1 c) < ⊤ ∧ mass 2 (shift I.1 c) < ⊤) ∧
      S04.CircleLength (circleLen 2 (shift I.1 c)) (perim 2 (shift I.1 c)).toReal
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hs]; exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos c)).ne' h1.ne'
    · rw [hs]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2
    · rw [mass_shift]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h3
    · rw [hs, circleLen_shift zero_lt_one, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.exp_pos c).le]
      exact P470.circle_smul h4 c

/-- The base law of a cut follows a shift of the field law. -/
theorem base_shift {W : Window} (M : Measure (Fld W)) (ν : Measure LoopCollection)
    [SFinite M] [SFinite ν] {N : Set (LoopCollection × Loop)} (hN : Measurable (counting N))
    (c : ℝ) (hM : M.map (fun h => shift h c) = M) :
    ((M.prod ν).bind fun x => (counting N x.2).map (Prod.mk x)).map
        (fun y : (Fld W × LoopCollection) × Loop => ((shift y.1.1 c, y.1.2), y.2)) =
      (M.prod ν).bind fun x => (counting N x.2).map (Prod.mk x) := by
  let S : Fld W × LoopCollection → Fld W × LoopCollection := Prod.map (fun h => shift h c) id
  have hS : Measurable S := (P230.measurable_shift_const c).prodMap measurable_id
  have hSp : (M.prod ν).map S = M.prod ν := by
    rw [← Measure.map_prod_map _ _ (P230.measurable_shift_const c) measurable_id, hM,
      Measure.map_id]
  have hk : Measurable fun x : Fld W × LoopCollection => (counting N x.2).map (Prod.mk x) := by
    have := P612.countKernel_sfinite hN
    let κ : Kernel (Fld W × LoopCollection) Loop :=
      (P612.countKernel hN).comap Prod.snd measurable_snd
    let η : Kernel (Fld W × LoopCollection) ((Fld W × LoopCollection) × Loop) :=
      (Kernel.deterministic id measurable_id) ×ₖ κ
    have he : (fun x : Fld W × LoopCollection => (counting N x.2).map (Prod.mk x)) = η := by
      funext x
      rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod, Kernel.comap_apply]
      rfl
    rw [he]
    exact η.measurable
  have hR : Measurable (fun y : (Fld W × LoopCollection) × Loop => (S y.1, y.2)) :=
    (hS.comp measurable_fst).prodMk measurable_snd
  apply Measure.ext_of_lintegral
  intro G hG
  have hi : Measurable fun x => ∫⁻ y, G y ∂(counting N x.2).map (Prod.mk x) :=
    (Measure.measurable_lintegral hG).comp hk
  calc
    _ = ∫⁻ y, G (S y.1, y.2) ∂(M.prod ν).bind fun x => (counting N x.2).map (Prod.mk x) :=
      lintegral_map hG hR
    _ = ∫⁻ x, ∫⁻ y, G (S y.1, y.2) ∂(counting N x.2).map (Prod.mk x) ∂M.prod ν :=
      Measure.lintegral_bind hk.aemeasurable (hG.comp hR).aemeasurable
    _ = ∫⁻ x, ∫⁻ y, G y ∂(counting N (S x).2).map (Prod.mk (S x)) ∂M.prod ν := by
      refine lintegral_congr fun x => ?_
      exact (lintegral_map (hG.comp hR) measurable_prodMk_left).trans
        (lintegral_map (μ := counting N x.2) hG (measurable_prodMk_left (x := S x))).symm
    _ = ∫⁻ x, ∫⁻ y, G y ∂(counting N x.2).map (Prod.mk x) ∂(M.prod ν).map S :=
      (lintegral_map hi hS).symm
    _ = _ := by
      rw [hSp]
      exact (Measure.lintegral_bind hk.aemeasurable hG.aemeasurable).symm

theorem cutLaw_shift {W : Window} (hW : W = pWin ∨ W = deletedPlane) {ρ : Sph}
    {M : Measure (Fld W)} {ν : Measure LoopCollection} [SFinite M] [SFinite ν]
    {N : Set (LoopCollection × Loop)} {J : Measure (Rec W)} (H : CutLaw W ρ M ν N J)
    (c : ℝ) (hM : M.map (fun h => shift h c) = M) :
    CutLaw W ρ M ν N (J.map (shiftRec c)) := by
  have hT := measurable_shiftRec (W := W) c
  have hB : Measurable (fun y : (Fld W × LoopCollection) × Loop => ((shift y.1.1 c, y.1.2), y.2)) :=
    (((P230.measurable_shift_const c).comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  refine ⟨H.count, ?_, ⟨measurable_fst.aemeasurable,
    (measurable_fst.comp measurable_snd).aemeasurable,
    (measurable_fst.comp (measurable_snd.comp measurable_snd)).aemeasurable,
    (measurable_snd.comp (measurable_snd.comp measurable_snd)).aemeasurable⟩, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hT]
    have h0 := congrArg (fun μ => Measure.map
      (fun y : (Fld W × LoopCollection) × Loop => ((shift y.1.1 c, y.1.2), y.2)) μ) H.base
    beta_reduce at h0
    rw [Measure.map_map hB measurable_fst, base_shift M ν H.count c hM] at h0
    exact h0
  · exact ((shiftEquiv W c).measurableEmbedding.ae_map_iff).2
      (H.valid.mono fun r hr => hole_shift hW hr c)
  · intro G hG
    have hu := H.uniform (fun x => G (((shift x.1.1.1 c, x.1.1.2), x.1.2), x.2))
      (hG.comp ((hB.comp measurable_fst).prodMk measurable_snd))
    refine ((lintegral_map_equiv _ (shiftEquiv W c)).trans hu).trans ?_
    refine Eq.trans (lintegral_congr fun r => ?_) (lintegral_map_equiv _ (shiftEquiv W c)).symm
    refine lintegral_congr fun t => ?_
    change _ = G ((shiftRec c r).1, r.chart (label 2 (shift r.core.1 c) t))
    rw [label_shift zero_lt_one]
    rfl

theorem sphereCut_shift (hE : S49.E1_twoEnded) {J : Measure (Rec deletedPlane)}
    (H : SphereCut J) (c : ℝ) : J.map (shiftRec c) = J := by
  have : SFinite twoEnded := hE.2.1
  have : SFinite whole := inferInstanceAs (SFinite (wholeP : Measure LoopCollection))
  exact P612.Cut_unique_of deletedPlane pole (Or.inr ⟨rfl, rfl⟩) twoEnded whole around _ _
    inferInstance inferInstance (cutLaw_shift (Or.inr rfl) H c (hE.2.2.2.2.2.1 c)) H

end CriticalFK.P796
