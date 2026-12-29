import CriticalFK.P125Box
import CriticalFK.P125Whole
import CriticalFK.S06DefsLocal
import CriticalFK.S06StatementsProxyLocal
import MoT.S03S2F
import MoT.S03S2H
import LQGMetric.Metric.WeylPathLength
import LQGMetric.Metric.WeylLQG

/-! P125. The local proxy of the even field in the fixed box, read on the coupled space: its lengths
are those of a plane metric which is a bounded change of the metric of the second field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric LQGMetric.MetricGeometry IGBlueprint MoT MoT.S03F1
open scoped ENNReal Classical

namespace CriticalFK.P125

lemma length_mono {D D' : ℂ → ℂ → ℝ≥0∞} (h : ∀ x y, D x y ≤ D' x y) (p : ℝ → ℂ) (a b : ℝ) :
    S06.length D p a b ≤ S06.length D' p a b :=
  iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ =>
    Finset.sum_le_sum fun _ _ => h _ _

/-- Lengths for the internal metric of an open set are lengths. -/
theorem length_internal (d : ContMetric) {V : Set ℂ} (p : S06.InteriorPath V) :
    S06.length (d.internal V) p.1 0 1 = d.len p.1 0 1 := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
    have hm : Monotone fun i => t (min i n) := fun i j hij => ht (min_le_min_right n hij)
    have hmem : ∀ i, t (min i n) ∈ Icc (0 : ℝ) 1 := fun i =>
      ⟨h0 ▸ ht (Nat.zero_le _), hn ▸ ht (min_le_right _ _)⟩
    refine le_trans (le_of_eq ?_) (sum_internalEDist_le_curveLength (Y := d.pt '' V) (P := d.pt ∘ p.1)
      (d.continuous_pt.comp p.1.continuous).continuousOn (fun t ht => ⟨_, p.2 t ht, rfl⟩) hm hmem n)
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp only [min_eq_left (show i ≤ n by omega), min_eq_left (show i + 1 ≤ n by omega)]
    rw [internalEDist_comm]; rfl
  · rw [← length_ext]
    refine length_mono (fun x y => ?_) _ _ _
    rw [ext, ← ContMetric.edist_pt]
    exact edist_le_internalEDist _ _ _

lemma length_mul (c : ℝ≥0∞) (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) (a b : ℝ) :
    S06.length (fun u v => c * D u v) p a b = c * S06.length D p a b := by
  unfold S06.length
  simp only [ENNReal.mul_iSup, Finset.mul_sum]

lemma rest_rest {V U : Window} (h : V ≤ U) (T : PlaneField) :
    restrictField V (restrictField U T) = restrictField V T := DFunLike.ext _ _ fun φ => by
  rw [S03F1.restrict_eval h, S03F1.restrict_eval le_top, S03F1.restrict_eval le_top]
  congr 1
  exact DFunLike.ext _ _ fun z => by rw [asTest_apply le_top, asTest_apply h, asTest_apply le_top]

lemma top_star : MapsTo star (points (⊤ : Window)) (points (⊤ : Window)) := fun z _ => mem_univ (star z)

lemma rest_even (V : Window) (g : PlaneField) : restrictField V (evenFld ⊤ g) = evenFld V g :=
  DFunLike.ext _ _ fun φ => by
    rw [S03F1.restrict_eval le_top, evenFld_eval top_star le_rfl, evenFld_eval top_star le_top]
    congr 1
    refine DFunLike.ext _ _ fun z => ?_
    show (√2)⁻¹ * (asTest ⊤ (asTest ⊤ φ) z + asTest ⊤ (fun z => asTest ⊤ φ (star z)) z) =
      (√2)⁻¹ * (asTest ⊤ φ z + asTest ⊤ (fun z => φ (star z)) z)
    rw [asTest_apply le_rfl, exists_flip top_star le_rfl, exists_flip top_star le_top, asTest_apply le_top,
      asTest_apply le_top]

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

lemma loc_even {G : Ω → PlaneField} (hG : IsWholePlaneGFF G P) :
    MoT.Anc.LocGFF hWin (P.map fun ω => evenFld hWin (G ω)) :=
  S03S2.loc_free .half (S03F1.free_even_aux ((free_plane_iff hG.measurable).2 hG))

lemma loc_even_shift {G : Ω → PlaneField} (hG : IsWholePlaneGFF G P) {c : Ω → ℝ} (hc : Measurable c) :
    MoT.Anc.LocGFF hWin (P.map fun ω => evenFld hWin (shift (G ω) (c ω))) := by
  have hf := (free_plane_iff hG.measurable).2 hG
  refine S03S2.loc_free .half (S03F1.free_even_aux (G := fun ω => shift (G ω) (c ω)) ⟨hf.prob, S03F1.aemeasurable_shift hf.meas hc.aemeasurable, fun φ hφ => ?_⟩)
  simp only [S03F1.shift_eval, hφ, mul_zero, add_zero]
  exact hf.char φ hφ

lemma loc_even_sub {V : Window} (hV : V ≤ hWin) {G : Ω → PlaneField} (hG : IsWholePlaneGFF G P) :
    MoT.Anc.LocGFF V (P.map fun ω => evenFld V (G ω)) := by
  have h := S03S2.loc_rest hV (loc_even hG)
  have e : (restrictField V ∘ fun ω => evenFld hWin (G ω)) = fun ω => evenFld V (G ω) := funext fun ω => by
    show restrictField V (evenFld hWin (G ω)) = _
    rw [← rest_even hWin, rest_rest hV, rest_even]
  have e2 : (P.map fun ω => evenFld hWin (G ω)).map (restrictField V) = P.map fun ω => evenFld V (G ω) := by
    rw [Measure.map_map (f := fun ω => evenFld hWin (G ω)) (Lib.N2_3R.measurable_restrictField hV)
      ((measurable_evenFld top_star le_top).comp hG.measurable)]
    exact congrArg (fun f => P.map f) e
  rwa [e2] at h

/-- Being the normalized field is a property of the law. -/
lemma norm_of_map {Y : Ω → PlaneField} (hY : Measurable Y) (h : P.map Y = wp) : IsNormalizedWPGFF Y P := by
  have hG : IsGauss ⊤ (pinKer kerC circ) wp (id : PlaneField → PlaneField) := (gauss_circ_iff measurable_id).2 wp_norm
  have hP : IsProbabilityMeasure P := by
    rw [← Measure.isProbabilityMeasure_map_iff hY.aemeasurable, h]; infer_instance
  refine (gauss_circ_iff hY).1 ⟨hP, hY.aemeasurable, fun φ => ?_⟩
  rw [← hG.char φ, ← h, integral_map hY.aemeasurable]
  · rfl
  · exact (continuous_cis.measurable.comp (measurable_eval φ)).aestronglyMeasurable

lemma gpc_wp {h : Ω → DistC} (hh : IsWholePlaneGFF h P) : IsGFFPlusCont h P := by
  refine ⟨hh.measurable, fun _ => 0, measurable_const, ?_⟩
  have h0 : ofCont 0 = 0 := by ext φ; simp [ofCont]
  simpa [h0] using hh

lemma gpc_cont {h : Ω → DistC} (hh : IsWholePlaneGFF h P) {f : Ω → C(ℂ, ℝ)} (hf : Measurable f) :
    IsGFFPlusCont (fun ω => h ω + ofCont (f ω)) P := by
  refine ⟨measurable_addFun.comp (hh.measurable.prodMk hf), f, hf, ?_⟩
  simpa only [add_sub_cancel_right] using hh

lemma gpc_const {h : Ω → DistC} (hh : IsGFFPlusCont h P) {c : Ω → ℝ} (hc : Measurable c) :
    IsGFFPlusCont (fun ω => addConst (h ω) (c ω)) P := by
  obtain ⟨hm, f, hf, hg⟩ := hh
  have hk : Measurable fun ω => ContinuousMap.const ℂ (c ω) := ContinuousMap.measurable_iff_eval.2 fun _ => hc
  refine ⟨measurable_addFun.comp (hm.prodMk hk), fun ω => f ω + ContinuousMap.const ℂ (c ω),
    ContinuousMap.measurable_iff_eval.2 fun z => ((ContinuousMap.measurable_eval z).comp hf).add hc, ?_⟩
  have e : (fun ω => addConst (h ω) (c ω) - ofCont (f ω + ContinuousMap.const ℂ (c ω))) = fun ω => h ω - ofCont (f ω) := by
    funext ω
    refine DFunLike.ext _ _ fun φ => ?_
    show addConst (h ω) (c ω) φ - ofCont _ φ = h ω φ - ofCont _ φ
    rw [GFFInv.addConst_apply, ofCont_apply, ofCont_apply]
    have i1 : Integrable fun z => φ z * f ω z :=
      ((φ.contDiff.continuous).mul (f ω).continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
    have i2 : Integrable fun z => φ z * c ω :=
      ((φ.contDiff.continuous).mul continuous_const).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
    have : ∫ z, φ z * (f ω + ContinuousMap.const ℂ (c ω)) z = (∫ z, φ z * f ω z) + ∫ z, φ z * c ω := by
      rw [← integral_add i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun z => mul_add _ _ _)
    rw [this, integral_mul_const]; ring
  rw [e]; exact hg
end

lemma env_ge (k : ℝ) (f : C(ℂ, ℝ)) (z : ℂ) : ENNReal.ofReal (Real.exp (k * |f z|)) ≤ env k f :=
  le_iSup (fun z => ENNReal.ofReal (Real.exp (k * |f z|))) z

/-- Weyl scaling by a bounded function changes lengths by the envelope at most, both ways. -/
theorem weyl_two {ξ : ℝ} (hξ : 0 < ξ) {f : C(ℂ, ℝ)} {d d' : ContMetric}
    (hD : ∀ x y : ℂ, ENNReal.ofReal (d'.1 (x, y)) = weylScale ξ f d x y) (he : env ξ f ≠ ⊤) (p : C(ℝ, ℂ)) :
    d'.len p 0 1 ≤ env ξ f * d.len p 0 1 ∧ d.len p 0 1 ≤ env ξ f * d'.len p 0 1 := by
  have hpos : 0 < (env ξ f).toReal := by
    refine ENNReal.toReal_pos (fun h => ?_) he
    have := (env_ge ξ f 0).trans (le_of_eq h)
    exact absurd (le_antisymm this zero_le) (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  set b := Real.log (env ξ f).toReal
  have eb : ENNReal.ofReal (Real.exp b) = env ξ f := by
    rw [Real.exp_log hpos, ENNReal.ofReal_toReal he]
  have hb : ∀ z, |ξ * f z| ≤ b := fun z => by
    have h := env_ge ξ f z
    rw [← eb, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp] at h
    rwa [abs_mul, abs_of_pos hξ]
  have hc : ContinuousOn (d.pt ∘ p) (Icc 0 1) := (d.continuous_pt.comp p.continuous).continuousOn
  constructor
  · rw [← eb]
    exact curveLength_weyl_le d' hD zero_le_one hc (V := univ) (fun _ _ => mem_univ _) fun x _ => (abs_le.1 (hb x)).2
  · have h := le_curveLength_weyl d' hD hc (V := univ) isOpen_univ (fun _ _ => mem_univ _) (a := -b)
      fun x _ => (abs_le.1 (hb x)).1
    refine le_trans (le_of_eq ?_) (mul_le_mul' (le_of_eq eb) h)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one, one_mul]
    rfl

/-- **The local proxy in the box on the coupled space.** -/
theorem box_couple (hD : S06.D4_6_proxy_repaired) {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {η : X → PlaneField} (hη : IsNormalizedWPGFF η P) :
    ∃ q : Measure (X × PlaneField), IsProbabilityMeasure q ∧ q.map Prod.fst = P ∧
      IsNormalizedWPGFF (Prod.snd : X × PlaneField → PlaneField) q ∧
      ∃ f : X × PlaneField → C(ℂ, ℝ), Measurable f ∧ (∀ k : ℝ, 0 < k → ∫⁻ ω, env k (f ω) ∂q ≠ ⊤) ∧
        ∀ᵐ ω ∂q, evenFld Vw (η ω.1) = restrictField Vw (ω.2 + ofCont (f ω)) ∧
          (∀ p : S06.InteriorPath (points Vw), S06.length (S06.localProxy Vw (evenFld Vw (η ω.1))) p.1 0 1 =
            (S06.proxy (ω.2 + ofCont (f ω))).len p.1 0 1) ∧
          ∀ p : C(ℝ, ℂ), (S06.proxy (ω.2 + ofCont (f ω))).len p 0 1 ≤ env S06.xi0 (f ω) * (S06.proxy ω.2).len p 0 1 ∧
            (S06.proxy ω.2).len p 0 1 ≤ env S06.xi0 (f ω) * (S06.proxy (ω.2 + ofCont (f ω))).len p 0 1 := by
  obtain ⟨⟨hs, -⟩, hγ, hξ, hQ, hξ0, -, -, hloc⟩ := hD
  have hb : Bornology.IsBounded ((Bw ⊔ mir Bw : Window) : Set ℂ) := Metric.isBounded_ball.subset Bw_ball
  obtain ⟨q, hq, q₁, q₂, f, hf, hid, hmom⟩ := exists_couple Bw_mir hb Bw_circ Kw_compact Vw_sub Kw_sub P hη
  have hn : IsNormalizedWPGFF (Prod.snd : X × PlaneField → PlaneField) q := norm_of_map measurable_snd q₂
  refine ⟨q, hq, q₁, hn, f, hf, hmom, ?_⟩
  have hw := hs.weyl q Prod.snd (gpc_wp hn.1)
  have hr := (hloc.1 Vw).2 q _ (gpc_cont hn.1 hf)
  have hfin : ∀ᵐ ω ∂q, env S06.xi0 (f ω) < ⊤ := ae_lt_top ((env_measurable _).comp hf) (hmom _ hξ0)
  filter_upwards [hid, hw, hr, hfin] with ω h1 h2 h3 h4
  refine ⟨h1, fun p => ?_, fun p => weyl_two hξ0 (fun x y => ?_) h4.ne p⟩
  · rw [h1, S03F2.restrictField_eq_restrictTo, ← length_internal _ p]
    exact length_congr h3 p.2
  · rw [← hξ]; exact (h2 (f ω) x y).symm

end CriticalFK.P125
