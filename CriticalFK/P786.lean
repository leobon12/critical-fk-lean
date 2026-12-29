import CriticalFK.P786Path
import CriticalFK.P605Plan

/-! P786: `P605.Gap2`. The outer collar and the inner punctured disk are read from the past and the tail of the folded modes by one measurable
map, the same for the coupled and for the independent pair. All identities hold sample by sample. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Real Classical
namespace CriticalFK.P786
open MoT.S03F1 MoT.S03F3 P605 S49

/-! ## Paths on the line from their pieces -/

def extPast (p : ModePast) : Fam := fun i => ⟨fun x => p i (projIcc 0 1 zero_le_one (-x)), by fun_prop⟩
def extTail (K : ℝ) (q : ModeTail) : Fam := fun i => ⟨fun x => q i (K - x).toNNReal, by fun_prop⟩

theorem fam_meas {Ω : Type*} [MeasurableSpace Ω] {F : Ω → Fam} (h : ∀ i x, Measurable fun ω => F ω i x) : Measurable F :=
  measurable_pi_iff.2 fun i => ContinuousMap.measurable_iff_eval.2 (h i)
theorem coord (i : ModeIndex) (x : ℝ) : Measurable fun a : Fam => a i x := (measurable_coord x).comp (measurable_pi_apply i)
theorem fold_coord (i : ModeIndex) (x : ℝ) : Measurable fun a : Fam => foldMode (a i) x :=
  ((coord i x).add (coord i (-x))).div_const _

theorem measurable_extPast : Measurable extPast := fam_meas fun i x =>
  (ContinuousMap.measurable_eval (projIcc 0 1 zero_le_one (-x))).comp (measurable_pi_apply i)
theorem measurable_extTail (K : ℝ) : Measurable (extTail K) := fam_meas fun i x =>
  (ContinuousMap.measurable_eval (K - x).toNNReal).comp (measurable_pi_apply i)
theorem measurable_modePast : Measurable modePast :=
  measurable_pi_iff.2 fun i => ContinuousMap.measurable_iff_eval.2 fun t => fold_coord i t
theorem measurable_modeTail (u : ℝ) : Measurable (modeTail u) :=
  measurable_pi_iff.2 fun i => ContinuousMap.measurable_iff_eval.2 fun t => fold_coord i (u + t)
theorem measurable_stationaryTail : Measurable stationaryTail :=
  measurable_pi_iff.2 fun i => ContinuousMap.measurable_iff_eval.2 fun t => coord i t

/-! ## Almost all samples can be summed -/

theorem good_id : ∀ᵐ a ∂P605.modeLaw, a ∈ Good :=
  ae_good measurable_id ENNReal.one_ne_top mode_moment
theorem good_past : ∀ᵐ a ∂P605.modeLaw, extPast (modePast a) ∈ Good :=
  ae_good (measurable_extPast.comp measurable_modePast) (ENNReal.ofNat_ne_top (n := 2)) fun i _ => fold_moment i _
theorem good_tail (K u : ℝ) : ∀ᵐ a ∂P605.modeLaw, extTail K (modeTail u a) ∈ Good :=
  ae_good ((measurable_extTail K).comp (measurable_modeTail u)) (ENNReal.ofNat_ne_top (n := 2)) fun i _ => fold_moment i _
theorem good_stat (K : ℝ) : ∀ᵐ a ∂P605.modeLaw, extTail K (stationaryTail a) ∈ Good :=
  ae_good ((measurable_extTail K).comp measurable_stationaryTail) ENNReal.one_ne_top fun i _ => mode_moment i _

/-! ## Laws -/

/-- Time reversal about `K / 2`. -/
def rev (K : ℝ) (a : Fam) : Fam := fun i => (a i).comp ⟨fun x => K - x, by fun_prop⟩
theorem measurable_rev (K : ℝ) : Measurable (rev K) := fam_meas fun i x => coord i (K - x)

theorem rev_law (K : ℝ) : P605.modeLaw.map (rev K) = P605.modeLaw := by
  have m : Measurable fun X : C(ℝ, ℝ) => X.comp ⟨fun x => K - x, by fun_prop⟩ :=
    measurable_pathMap fun t => measurable_coord (K - t)
  have h1 : ∀ i : ModeIndex, (S03F3.modeLaw 1 (i.1 + 1)).map (fun X => X.comp ⟨fun x => K - x, by fun_prop⟩) =
      S03F3.modeLaw 1 (i.1 + 1) := fun i => by
    have H := gpath_mode (zero_le_one (α := ℝ)) i.1.succ_pos
    have := H.prob
    refine GPath.ext (c := covO 1 (i.1 + 1)) (gpath_map m (H.gauss.comp_right fun t => K - t) (fun t => H.mean _)
      (fun s t => ?_) H.cont H.grow) H
    refine (H.cov (K - s) (K - t)).trans ?_
    unfold covO; rw [show K - s - (K - t) = -(s - t) by ring, abs_neg]
  unfold P605.modeLaw
  refine (Measure.infinitePi_map_pi (μ := fun i : ModeIndex => S03F3.modeLaw 1 (i.1 + 1))
    (f := fun _ X => X.comp ⟨fun x => K - x, by fun_prop⟩) fun _ => m).trans ?_
  simp only [h1]

theorem synth_law {T : Fam → PlaneField} (mT : Measurable T) (hT : ∀ a ∈ Good, Rep a (T a)) :
    P605.modeLaw.map T = gaussField ⊤ latC := by
  refine IsGauss.map_eq ⟨inferInstance, mT.aemeasurable, fun φ => ?_⟩
  obtain ⟨M, R, hR⟩ := test_bdf φ
  exact sys_plane.char_series hR (good_id.mono fun a ha => hT a ha φ)

theorem fold_law {T : Fam → PlaneField} (mT : Measurable T) (hT : ∀ a ∈ Good, Rep a (T a)) {B : Type} [MeasurableSpace B]
    {f : PField → B} (hf : Measurable f) : halfLat.map f = P605.modeLaw.map fun a => f (P603.foldP (T a)) := by
  have g := P603.gauss_foldP
  have e : halfLat = (P605.modeLaw.map T).map P603.foldP := by rw [synth_law mT hT]; exact g.map_eq.symm
  have ae1 : AEMeasurable P603.foldP (P605.modeLaw.map T) := by rw [synth_law mT hT]; exact g.meas
  have ae2 := ae1.comp_measurable mT
  rw [e, AEMeasurable.map_map_of_aemeasurable ae1 mT.aemeasurable, AEMeasurable.map_map_of_aemeasurable hf.aemeasurable ae2]
  rfl

/-! ## The windows -/

theorem mem_collar {z : ℂ} (hz : z ∈ points (ringWin (Real.exp (-1)))) : 0 < ‖z‖ ∧ -1 < Real.log ‖z‖ ∧ Real.log ‖z‖ < 0 := by
  have h : z ∈ ring (Real.exp (-1)) := interior_subset hz
  have h0 := (Real.exp_pos _).trans h.1
  exact ⟨h0, (Real.lt_log_iff_exp_lt h0).2 h.1, Real.log_neg h0 h.2⟩

theorem mem_core {K : ℝ} {z : ℂ} (hz : z ∈ points (coreWin K)) : z ≠ 0 ∧ Real.log ‖z‖ < K := by
  have h : z ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp K} := interior_subset hz
  exact ⟨h.1, (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h.1)).2 h.2⟩

theorem conf_inner {K R : ℝ} (h : K ≤ R) : Conf (fun z => (Real.exp (-R) : ℂ) * z) (coreWin K) pWin := by
  have n0 : (Real.exp (-R) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  refine ⟨(differentiable_id.const_mul _).differentiableOn, (mul_right_injective₀ n0).injOn, fun z hz => ?_⟩
  have h1 : z ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp K} := interior_subset hz
  refine P603.mem_p.2 ⟨norm_pos_iff.2 (mul_ne_zero n0 h1.1), ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ < Real.exp (-R) * Real.exp K := mul_lt_mul_of_pos_left h1.2 (Real.exp_pos _)
    _ ≤ 1 := by rw [← Real.exp_add]; exact Real.exp_le_one_iff.2 (by linarith)

theorem measurable_inner {K R : ℝ} (h : K ≤ R) : Measurable (P605.inner K R) := by
  have e : P605.inner K R = S03F1.comp (coreWin K) (fun z => (Real.exp (-R) : ℂ) * z) :=
    funext fun G => (S04B2.comp_eq_chg _ G).symm
  rw [e]
  exact S03F1.measurable_comp (conf_inner h)

/-! ## The identities on the samples -/

section
variable {T : Fam → PlaneField} (hT : ∀ a ∈ Good, Rep a (T a))
include hT

theorem collar_eq {a : Fam} (h : a ∈ Good) (h' : extPast (modePast a) ∈ Good) :
    restrictField (ringWin (Real.exp (-1))) (T (extPast (modePast a))) = collar (P603.foldP (T a)) := by
  refine ((hT _ h').restrict le_top).unique (((hT a h).fold).restrict collar_le) fun i z hz => ?_
  obtain ⟨-, h1, h2⟩ := mem_collar hz
  show foldMode (a i) (projIcc (0 : ℝ) 1 zero_le_one (-Real.log ‖z‖)) = foldMode (a i) (Real.log ‖z‖)
  rw [projIcc_of_mem zero_le_one (⟨by linarith, by linarith⟩ : -Real.log ‖z‖ ∈ Icc (0 : ℝ) 1)]
  show (a i (-Real.log ‖z‖) + a i (- -Real.log ‖z‖)) / √2 = (a i (Real.log ‖z‖) + a i (-Real.log ‖z‖)) / √2
  rw [neg_neg, add_comm]

theorem inner_eq {K R : ℝ} (hK : K ≤ R) {a : Fam} (h : a ∈ Good) (h' : extTail K (modeTail (R - K) a) ∈ Good) :
    restrictField (coreWin K) (T (extTail K (modeTail (R - K) a))) = P605.inner K R (P603.foldP (T a)) := by
  let b : Fam := fun i => (foldMode (a i)).comp ⟨fun x => x - R, by fun_prop⟩
  refine ((hT _ h').restrict le_top).unique
    ((((hT a h).fold).dil (conf_inner hK) (fun z hz => (mem_core hz).1) (b := b) fun i x => rfl)) fun i z hz => ?_
  have h1 := (mem_core hz).2
  show foldMode (a i) (R - K + ((K - Real.log ‖z‖).toNNReal : ℝ)) = foldMode (a i) (Real.log ‖z‖ - R)
  rw [Real.coe_toNNReal _ (by linarith)]
  show (a i _ + a i _) / √2 = (a i _ + a i _) / √2
  rw [show R - K + (K - Real.log ‖z‖) = -(Real.log ‖z‖ - R) by ring, neg_neg, add_comm]

theorem core_eq (K : ℝ) {a : Fam} (h : rev K a ∈ Good) (h' : extTail K (stationaryTail a) ∈ Good) :
    restrictField (coreWin K) (T (extTail K (stationaryTail a))) = restrictField (coreWin K) (T (rev K a)) := by
  refine ((hT _ h').restrict le_top).unique ((hT _ h).restrict le_top) fun i z hz => ?_
  have h1 := (mem_core hz).2
  show a i ((K - Real.log ‖z‖).toNNReal : ℝ) = a i (K - Real.log ‖z‖)
  rw [Real.coe_toNNReal _ (by linarith)]
end

/-- **The reconstruction from the modes.** -/
theorem Gap2_of : CriticalFK.P605.Gap2 := by
  intro K _
  obtain ⟨T, mT, hT⟩ := exists_synth
  let f : ModePast → Collar := fun p => restrictField _ (T (extPast p))
  let g : ModeTail → Fld (coreWin K) := fun q => restrictField _ (T (extTail K q))
  have mf : Measurable f := (Lib.N2_3R.measurable_restrictField le_top).comp (mT.comp measurable_extPast)
  have mg : Measurable g := (Lib.N2_3R.measurable_restrictField le_top).comp (mT.comp (measurable_extTail K))
  have mΦ : Measurable (Prod.map f g) := mf.prodMap mg
  refine ⟨Prod.map f g, mΦ, fun R hR => ?_, ?_⟩
  · have hKR : K ≤ R := by linarith
    unfold separatedModes P605.joint
    rw [Measure.map_map mΦ (measurable_modePast.prodMk (measurable_modeTail _)),
      fold_law mT hT (measurable_collar.prodMk (measurable_inner hKR))]
    refine Measure.map_congr ?_
    filter_upwards [good_id, good_past, good_tail K (R - K)] with a h1 h2 h3
    exact Prod.ext (collar_eq hT h1 h2) (inner_eq hT hKR h1 h3)
  · have p1 := (Measure.isProbabilityMeasure_map_iff (μ := P605.modeLaw) measurable_modePast.aemeasurable).2 inferInstance
    have p2 := (Measure.isProbabilityMeasure_map_iff (μ := P605.modeLaw) measurable_stationaryTail.aemeasurable).2 inferInstance
    unfold independentModes independent
    rw [← Measure.map_prod_map _ _ mf mg, Measure.map_map mf measurable_modePast, Measure.map_map mg measurable_stationaryTail]
    congr 1
    · unfold collarLaw
      rw [fold_law mT hT measurable_collar]
      refine Measure.map_congr ?_
      filter_upwards [good_id, good_past] with a h1 h2 using collar_eq hT h1 h2
    · have mr := Lib.N2_3R.measurable_restrictField (le_top : coreWin K ≤ ⊤)
      have hr : ∀ᵐ a ∂P605.modeLaw, rev K a ∈ Good := by
        refine ae_of_ae_map (measurable_rev K).aemeasurable ?_
        rw [rev_law]; exact good_id
      unfold latCore S01.lateralLaw
      rw [← synth_law mT hT, Measure.map_map mr mT, ← rev_law K, Measure.map_map (mr.comp mT) (measurable_rev K), rev_law]
      refine Measure.map_congr ?_
      filter_upwards [hr, good_stat K] with a h1 h2 using core_eq hT K h1 h2

end CriticalFK.P786

#print axioms CriticalFK.P786.Gap2_of
