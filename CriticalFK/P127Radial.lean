import CriticalFK.P127Chart
import QLE.VdMain

/-! P127: one field on the disk, without the parameters `γ` and `s`, which is below all the disk fields up to
a constant (`P127Env`: its path infimum is positive). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P127
open CriticalFK.S06 CriticalFK.S04 MoT.Anc MoT.S03F1 MoT.S03S2

/-- The radial lower envelope. -/
def vb (b : TwoSided) (x : ℝ) : ℝ := gamma0 * |x| - √2 * ∑ i : Fin 3, (|b.2.1 i (|x|).toNNReal| + |b.2.2 i (|x|).toNNReal|)

def Yo (ω : StripNoise) : Fld dWin := S03F1.comp dWin uncayley ω.2 + regular dWin fun z => vb ω.1 (tau z)

theorem cont_vb (b : TwoSided) : Continuous (vb b) := by unfold vb; fun_prop

theorem measurable_vb : Measurable fun p : TwoSided × ℝ => vb p.1 p.2 := by
  unfold vb
  have e : ∀ f : TwoSided → MoT.HalfPath, Measurable f → Measurable fun p : TwoSided × ℝ => |f p.1 (|p.2|).toNNReal| := fun f hf => by
    have h : Measurable fun p : MoT.HalfPath × ℝ≥0 => p.1 p.2 := measurable_eval_path
    exact _root_.continuous_abs.measurable.comp (h.comp ((hf.comp measurable_fst).prodMk (measurable_real_toNNReal.comp (_root_.continuous_abs.measurable.comp measurable_snd))))
  exact ((_root_.continuous_abs.measurable.comp measurable_snd).const_mul _).sub ((Finset.measurable_sum _ fun i _ =>
    (e _ ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).add
      (e _ ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))).const_mul _)

theorem measurable_Yo : Measurable Yo :=
  meas_add ((measurable_comp conf_unc).comp measurable_snd) ((QLE.Gb.measurable_regular (M := fun b z => vb b (tau z))
    (measurable_vb.comp (measurable_fst.prodMk (measurable_tau.comp measurable_snd)))).comp measurable_fst)

theorem loc_Yo : LocGFF dWin (stripNoiseLaw.map Yo) :=
  locGFF_add (u := fun (ω : StripNoise) z => vb ω.1 (tau z)) ((measurable_comp conf_unc).comp measurable_snd).aemeasurable
    (fun _ => measurable_vb.comp (measurable_fst.prodMk measurable_const)) (Eventually.of_forall fun _ => (cont_vb _).comp_continuousOn cont_tau) loc_lat

theorem sum_ge (f : Fin 3 → ℝ) (g : Fin 3 → ℝ) (hg : ∀ i, 0 ≤ g i) : √2 * f 0 + √2 * f 1 + √2 * f 2 ≤ √2 * ∑ i, (f i + g i) := by
  rw [Fin.sum_univ_three]
  have := mul_nonneg (Real.sqrt_nonneg 2) (add_nonneg (add_nonneg (hg 0) (hg 1)) (hg 2))
  linarith

theorem hat_ge {d : ℝ} (hd : 0 ≤ d) (b : TwoSided) (x : ℝ) :
    -(d * |x|) - √2 * ∑ i : Fin 3, (|b.2.1 i (|x|).toNNReal| + |b.2.2 i (|x|).toNNReal|) ≤ hat 2 d b x := by
  unfold hat
  split_ifs with h
  · have h1 := condPos_le 2 d b.2.2 x.toNNReal
    have h2 := sum_ge (fun i => |b.2.2 i x.toNNReal|) (fun i => |b.2.1 i x.toNNReal|) fun i => abs_nonneg _
    rw [abs_of_nonneg h]
    simp only [add_comm (|b.2.1 _ x.toNNReal|)]
    rw [abs_of_nonneg hd, Real.coe_toNNReal _ h] at h1
    linarith
  · have h' := (not_le.1 h).le
    have h1 := condPos_le 2 d b.2.1 (-x).toNNReal
    have h2 := sum_ge (fun i => |b.2.1 i (-x).toNNReal|) (fun i => |b.2.2 i (-x).toNNReal|) fun i => abs_nonneg _
    rw [abs_of_nonpos h']
    rw [abs_of_nonneg hd, Real.coe_toNNReal _ (neg_nonneg.2 h')] at h1
    linarith

/-- A constant for all parameters. -/
def qmax : ℝ := 2 / gamma0 + 1

theorem Q_facts {γ : ℝ} (hγ : γ ∈ Ioc gamma0 (2 : ℝ)) : 0 ≤ Q γ ∧ Q γ ≤ qmax ∧ 0 ≤ drift γ := by
  have h0 := gamma0_spec.1
  have hp : 0 < γ := h0.trans hγ.1
  have e : Q γ = 2 / γ + γ / 2 := rfl
  have h1 : 2 / γ ≤ 2 / gamma0 := div_le_div_of_nonneg_left zero_le_two h0 hγ.1.le
  have h2 : 1 ≤ 2 / γ := by rw [le_div_iff₀ hp]; linarith [hγ.2]
  have := hγ.2
  refine ⟨by rw [e]; positivity, by rw [e]; unfold qmax; linarith, ?_⟩
  unfold drift; rw [e]; linarith

theorem ufn_ge {γ : ℝ} (hγ : γ ∈ Ioc gamma0 (2 : ℝ)) (b : TwoSided) {z : ℂ} (hz : z ∈ points dWin) :
    vb b (tau z) - qmax * Real.log 2 ≤ ufn γ b z := by
  obtain ⟨h1, h2, h3⟩ := Q_facts hγ
  have a1 := corr_ge h1 hz
  have a2 := hat_ge h3 b (tau z)
  have a3 := mul_le_mul_of_nonneg_right h2 (Real.log_nonneg one_le_two)
  have a4 := mul_le_mul_of_nonneg_right hγ.1.le (abs_nonneg (tau z))
  have e : drift γ = Q γ - γ := rfl
  rw [e] at a2
  unfold vb ufn
  rw [e]
  nlinarith

/-- Paths of sublinear growth. -/
def Lin (X : C(ℝ, ℝ)) : Prop := ∃ N : ℕ, ∀ x : ℝ, |X x| ≤ gamma0 / 2 * |x| + N

theorem measurableSet_lin : MeasurableSet {X | Lin X} := by
  have : {X | Lin X} = ⋃ N : ℕ, ⋂ x : ℝ, {X : C(ℝ, ℝ) | |X x| ≤ gamma0 / 2 * |x| + N} := by
    ext X; simp only [Lin, mem_iUnion, mem_iInter, mem_ofPred_eq]
  rw [this]
  exact MeasurableSet.iUnion fun N => (isClosed_iInter fun x => isClosed_le (continuous_eval_const x).abs continuous_const).measurableSet

theorem path_bound {w : MoT.HalfPath} (h : QLE.Vd.Sub w) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, |w t| ≤ δ * t + C := by
  have h1 := h.abs_div 1
  obtain ⟨C, h0, hC⟩ := QLE.Vd.linear_bound (g := fun t => |1 * w t|) (by fun_prop) h1 hδ
  refine ⟨C, h0, fun t => ?_⟩
  have := hC t
  simp only [one_mul, zero_mul, sub_zero, abs_abs] at this
  exact this

theorem lin_radPath {b : TwoSided} (hb : QLE.Vd.Gd b) : Lin (S03F3.radPath 2 b) := by
  have h0 := gamma0_spec.1
  have hs : 0 < √2 := Real.sqrt_pos.2 two_pos
  obtain ⟨C1, c1, h1⟩ := path_bound hb.1 (δ := gamma0 / (4 * √2)) (by positivity)
  obtain ⟨C2, c2, h2⟩ := path_bound (hb.2.1 0) (δ := gamma0 / (4 * √2)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (√2 * (C1 + C2))
  refine ⟨N, fun x => ?_⟩
  show |√2 * ((b.1 x.toNNReal - b.1 0) + (b.2.1 0 (-x).toNNReal - b.2.1 0 0))| ≤ _
  rw [hb.1.1, (hb.2.1 0).1, sub_zero, sub_zero, abs_mul, abs_of_pos hs]
  have k1 := h1 x.toNNReal
  have k2 := h2 (-x).toNNReal
  have m1 : (x.toNNReal : ℝ) ≤ |x| := by rw [Real.coe_toNNReal']; exact max_le (le_abs_self _) (abs_nonneg _)
  have m2 : ((-x).toNNReal : ℝ) ≤ |x| := by rw [Real.coe_toNNReal']; exact max_le (neg_le_abs _) (abs_nonneg _)
  have hd : 0 ≤ gamma0 / (4 * √2) := by positivity
  have e : √2 * (gamma0 / (4 * √2)) = gamma0 / 4 := by field_simp
  calc _ ≤ √2 * ((gamma0 / (4 * √2) * |x| + C1) + (gamma0 / (4 * √2) * |x| + C2)) := by
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (k1.trans ?_) (k2.trans ?_))) hs.le
        · linarith [mul_le_mul_of_nonneg_left m1 hd]
        · linarith [mul_le_mul_of_nonneg_left m2 hd]
    _ = √2 * (gamma0 / (4 * √2)) * (2 * |x|) + √2 * (C1 + C2) := by ring
    _ ≤ _ := by rw [e]; linarith

/-- The lateral field from the pinned field, with the growth of the radial part. -/
theorem lat_rad : ∃ R : HField → C(ℝ, ℝ), Measurable R ∧ gaussField hWin latH =
    (gaussField hWin (pinKer kerH semi)).map (fun k => k + regular hWin fun z => -(R k (Real.log ‖z‖))) ∧
    ∀ᵐ k ∂gaussField hWin (pinKer kerH semi), Lin (R k) := by
  obtain ⟨R, mR, h⟩ := S03F3.radial_half
  obtain ⟨⟨h1, h2⟩, -⟩ := h (free_pinned .half semi_pin.1).1
  have : IsProbabilityMeasure (S03F3.radLaw 2) := (S03F3.radLaw_spec zero_le_two).1
  refine ⟨R, mR, ?_, ?_⟩
  · have h3 := congrArg (Measure.map Prod.snd) h2
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h1, Measure.map_snd_prod, measure_univ, one_smul] at h3
    rw [← h3]
    congr 1
    funext k
    rw [reg_neg (loc_cont ((log_cont (R k)).mono fun z hz => half_nz hz))]
    exact sub_eq_add_neg _ _
  · have h3 : ∀ᵐ X ∂S03F3.radLaw 2, Lin X := by
      unfold S03F3.radLaw
      have hm : AEMeasurable (S03F3.radPath 2) twoSided := (ContinuousMap.measurable_iff_eval.2 fun x => by
        show Measurable fun b : TwoSided => √2 * ((b.1 x.toNNReal - b.1 0) + (b.2.1 0 (-x).toNNReal - b.2.1 0 0))
        have e : ∀ t : ℝ≥0, Measurable fun w : MoT.HalfPath => w t := fun t => ContinuousMap.measurable_eval t
        have q : Measurable fun b : TwoSided => b.2.1 0 := (measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)
        exact ((((e _).comp measurable_fst).sub ((e _).comp measurable_fst)).add (((e _).comp q).sub ((e _).comp q))).const_mul _).aemeasurable
      rw [ae_map_iff hm measurableSet_lin]
      exact QLE.Vd.ae_gd.mono fun b hb => lin_radPath hb
    have h4 : ∀ᵐ q ∂(S03F3.radLaw 2).prod (gaussField hWin latH), Lin q.1 := Measure.quasiMeasurePreserving_fst.ae h3
    rw [← h2] at h4
    exact ae_of_ae_map h1 h4

theorem vb_ge {b : TwoSided} (hb : QLE.Vd.Gd b) : ∃ C : ℝ, ∀ x : ℝ, gamma0 / 2 * |x| - C ≤ vb b x := by
  have h0 := gamma0_spec.1
  have hs : 0 < √2 := Real.sqrt_pos.2 two_pos
  choose C1 _ h1 using fun i => path_bound (hb.2.1 i) (δ := gamma0 / (12 * √2)) (by positivity)
  choose C2 _ h2 using fun i => path_bound (hb.2.2 i) (δ := gamma0 / (12 * √2)) (by positivity)
  refine ⟨√2 * ∑ i, (C1 i + C2 i), fun x => ?_⟩
  have k : ∑ i : Fin 3, (|b.2.1 i (|x|).toNNReal| + |b.2.2 i (|x|).toNNReal|) ≤
      ∑ i : Fin 3, ((gamma0 / (12 * √2) * |x| + C1 i) + (gamma0 / (12 * √2) * |x| + C2 i)) :=
    Finset.sum_le_sum fun i _ => add_le_add
      (by simpa only [Real.coe_toNNReal _ (abs_nonneg x)] using h1 i (|x|).toNNReal)
      (by simpa only [Real.coe_toNNReal _ (abs_nonneg x)] using h2 i (|x|).toNNReal)
  have k2 := mul_le_mul_of_nonneg_left k hs.le
  have e : √2 * (gamma0 / (12 * √2)) = gamma0 / 12 := by field_simp
  have e2 : √2 * ∑ i : Fin 3, ((gamma0 / (12 * √2) * |x| + C1 i) + (gamma0 / (12 * √2) * |x| + C2 i)) =
      6 * (√2 * (gamma0 / (12 * √2))) * |x| + √2 * ∑ i, (C1 i + C2 i) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]; ring
  rw [e2, e] at k2
  unfold vb
  linarith

end CriticalFK.P127
