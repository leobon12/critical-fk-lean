import CriticalFK.P433Out
import CriticalFK.P123Osc
import CriticalFK.P123Walk
import CriticalFK.P98FreeEdge
import CriticalFK.P93Plane

/-! P433, part Q: negative moments, uniform near 2: free field, lateral field, beads, tagged field, all on one band. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t MoT.S24N9A MoT.S24BRB
open MoT.S24N15A (farW mem_far far_le)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal
namespace CriticalFK.P433

variable {η a : ℝ}

/-- The bands. -/
def Jp : Set ℝ := Ioo (Real.exp (-4)) (Real.exp (-3))
def Jm : Set ℝ := Ioo (-Real.exp (-3)) (-Real.exp (-4))

theorem log_Jp {x : ℝ} (h : x ∈ Jp) : Real.log |x| ∈ Icc (-4 : ℝ) (-3) := by
  have h0 := (Real.exp_pos (-4)).trans h.1
  rw [abs_of_pos h0]
  exact ⟨(Real.le_log_iff_exp_le h0).2 h.1.le, (Real.log_le_iff_le_exp h0).2 h.2.le⟩

theorem log_Jm {x : ℝ} (h : x ∈ Jm) : Real.log |x| ∈ Icc (-4 : ℝ) (-3) := by
  have h0 : 0 < -x := by linarith [Real.exp_pos (-4), h.2]
  rw [abs_of_neg (by linarith)]
  exact ⟨(Real.le_log_iff_exp_le h0).2 (by linarith [h.2]), (Real.log_le_iff_le_exp h0).2 (by linarith [h.1])⟩

theorem ne_J {x : ℝ} (h : x ∈ Jp ∪ Jm) : x ≠ 0 := by
  rintro rfl
  rcases h with h | h
  · exact absurd h.1 (not_lt.2 (Real.exp_pos _).le)
  · linarith [Real.exp_pos (-4), h.2]

theorem free_good' (hη : η ∈ Ioo (0 : ℝ) 2) : ∀ᵐ G ∂freeH, Sk03.EdgeGood η {0}ᶜ G := by
  have h : LocGFFEdge hWin {0}ᶜ freeH := by
    have := S03S2.edge_free S12N.freeH_free ({0}ᶜ : Set ℝ)
    rwa [Measure.map_id] at this
  exact S08L.good_edge hη S03A6B.flat0 h

theorem scale_low : ∃ b g : ℝ, 0 < b ∧ g ∈ Ico (1 : ℝ) 2 ∧ ∀ η ∈ Ioo g 2, b ≤ S04.boundaryScale η := by
  have hp : 0 < S04.boundaryScale 2 := P99.scale_pos P149.untilted_limit P149.vanishing_tilt (Or.inr rfl)
  have h2 := P283.scale_within.eventually_const_lt (half_lt_self hp)
  obtain ⟨g, hg, h3⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' (show (1 : ℝ) < 2 by norm_num)).1 h2
  exact ⟨_, max g 1, half_pos hp, ⟨le_max_right _ _, max_lt hg (by norm_num)⟩,
    fun η h => (h3 ⟨(le_max_left _ _).trans_lt h.1, h.2.le⟩).le⟩

theorem neg_le {x y c : ℝ≥0∞} {q : ℝ} (hq : 0 < q) (hc : c ≠ 0) (hct : c ≠ ⊤) (h : x ≤ c * y) : y ^ (-q) ≤ c ^ q * x ^ (-q) := by
  have h1 : c⁻¹ * x ≤ y := by
    refine (mul_le_mul_right h c⁻¹).trans (le_of_eq ?_)
    rw [← mul_assoc, ENNReal.inv_mul_cancel hc hct, one_mul]
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  have h2 : (c⁻¹ * x) ^ q ≤ y ^ q := ENNReal.rpow_le_rpow h1 hq.le
  refine (ENNReal.inv_le_inv.2 h2).trans (le_of_eq ?_)
  have h3 : c ^ q ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc) hct).ne'
  have h4 : c ^ q ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hq.le hct).ne
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.inv_rpow,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 h4)) (Or.inl (ENNReal.inv_ne_top.2 h3)), inv_inv]

/-- **The free field.** -/
theorem free_neg {q : ℝ} (hq : 0 < q) : ∃ (g : ℝ) (C : ℝ≥0∞), g ∈ Ico (1 : ℝ) 2 ∧ C < ⊤ ∧ ∀ η ∈ Ioo g 2,
    ∫⁻ G, ln η G Jp ^ (-q) ∂freeH ≤ C ∧ ∫⁻ G, ln η G Jm ^ (-q) ∂freeH ≤ C := by
  obtain ⟨b, g, hb, hg, hB⟩ := scale_low
  have e34 : Real.exp (-4) < Real.exp (-3) := Real.exp_lt_exp.2 (by norm_num)
  obtain ⟨g₁, hg₁, C₁, hC₁, h1⟩ := P93.line_neg P149.local_chaos e34 hq
  obtain ⟨g₂, hg₂, C₂, hC₂, h2⟩ := P93.line_neg P149.local_chaos (neg_lt_neg e34) hq
  have hb0 : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.2 hb).ne'
  have hbi : (ENNReal.ofReal b)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hb0
  have hbt : (ENNReal.ofReal b)⁻¹ ^ q < ⊤ := ENNReal.rpow_lt_top_of_nonneg hq.le hbi
  refine ⟨max g (max g₁ g₂), (ENNReal.ofReal b)⁻¹ ^ q * max C₁ C₂, ⟨hg.1.trans (le_max_left _ _), max_lt hg.2 (max_lt hg₁.2 hg₂.2)⟩,
    ENNReal.mul_lt_top hbt (max_lt hC₁ hC₂), fun η hη => ?_⟩
  have hη0 : η ∈ Ioo (0 : ℝ) 2 := ⟨(one_pos.trans_le (hg.1.trans (le_max_left _ _))).trans hη.1, hη.2⟩
  have mr : Measurable P93.refl := P93.measurable_refl
  have key : ∀ J ⊆ ({0}ᶜ : Set ℝ), MeasurableSet J → ∀ C, ∫⁻ h, P93.line η h J ^ (-q) ∂P93.W ≤ C →
      ∫⁻ G, ln η G J ^ (-q) ∂freeH ≤ (ENNReal.ofReal b)⁻¹ ^ q * C := fun J hJ mJ C hC => by
    rw [show freeH = P93.W.map P93.refl from P98.free_plane0, lintegral_map ((measurable_ln mJ).pow_const _) mr]
    calc _ ≤ ∫⁻ h, (ENNReal.ofReal b)⁻¹ ^ q * P93.line η h J ^ (-q) ∂P93.W := by
          refine lintegral_mono_ae ((P93.refl_good hη0).mono fun h hh => ?_)
          have e : ln η (P93.refl h) J = ENNReal.ofReal (S04.boundaryScale η) * P93.line η h J := by
            rw [ln_lt hη0, P98.edge_univ η hh, Measure.smul_apply, Measure.restrict_apply mJ, inter_eq_left.2 hJ, P93.line_eq, smul_eq_mul, cL, mul_assoc]
          refine neg_le hq (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) hbi ?_
          rw [e]
          have h5 := mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hB η ⟨(le_max_left _ _).trans_lt hη.1, hη.2⟩))
            (P93.line η h J)) (ENNReal.ofReal b)⁻¹
          rwa [← mul_assoc, ENNReal.inv_mul_cancel hb0 ENNReal.ofReal_ne_top, one_mul] at h5
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ hbt.ne]; gcongr
  exact ⟨key Jp (fun x hx => ne_J (Or.inl hx)) measurableSet_Ioo _ ((h1 η ⟨((le_max_left _ _).trans (le_max_right _ _)).trans_lt hη.1, hη.2⟩).trans (le_max_left _ _)),
    key Jm (fun x hx => ne_J (Or.inr hx)) measurableSet_Ioo _ ((h2 η ⟨((le_max_right _ _).trans (le_max_right _ _)).trans_lt hη.1, hη.2⟩).trans (le_max_right _ _))⟩

/-- **The lateral field.** -/
theorem lat_neg {q : ℝ} (hq : 0 < q) : ∃ (g : ℝ) (C : ℝ≥0∞), g ∈ Ico (1 : ℝ) 2 ∧ C < ⊤ ∧ ∀ η ∈ Ioo g 2,
    ∫⁻ Y, ln η (latField η Y) Jp ^ (-q) ∂latL ≤ C := by
  obtain ⟨g, C, hg, hC, h⟩ := free_neg hq
  obtain ⟨M, hM⟩ := P98.exists_tame
  have hMi : (S03F3.radLaw 2 (P98.tame M))⁻¹ < ⊤ := ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hM)
  have hr := rad_prob
  set c := ENNReal.ofReal (Real.exp M) with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hcq : c ^ q < ⊤ := ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top
  refine ⟨g, (S03F3.radLaw 2 (P98.tame M))⁻¹ * (c ^ q * C), hg, ENNReal.mul_lt_top hMi (ENNReal.mul_lt_top hcq hC), fun η hη => ?_⟩
  have hη0 : η ∈ Ioo (0 : ℝ) 2 := ⟨(one_pos.trans_le hg.1).trans hη.1, hη.2⟩
  have hQ : 0 ≤ Q η := by unfold Q QuantumZipper.Qc; have := hη0.1; positivity
  have ml : Measurable fun Y : HField => latField η Y := S04C3.lat_meas η hWin
  have key := P98.free_dom (f := fun Y => ln η (latField η Y) Jp ^ (-q)) (F := fun h => c ^ q * ln η h Jp ^ (-q))
    (((measurable_ln measurableSet_Ioo).comp ml).pow_const _) M (ae_LG hη0) fun X hX Y H => by
      refine neg_le hq hc0 ENNReal.ofReal_ne_top ?_
      let P : C(ℝ, ℝ) := ⟨fun s => X s + Q η * s, by fun_prop⟩
      have e : Y + S03F3.radFld hWin X = rd η P Y := by
        refine congrArg (fun r => Y + r) (S03S2.reg_congr fun z _ => ?_)
        show X (Real.log ‖z‖) = X (Real.log ‖z‖) + Q η * Real.log ‖z‖ - Q η * Real.log ‖z‖
        ring
      rw [e]
      have h2 := rd_len_le hη0 P.continuous (P' := fun _ => 0) continuous_const H (c := M) (B := Jp) measurableSet_Ioo fun x hx => by
        have h3 := log_Jp hx
        have h4 := (abs_le.1 (hX _ h3)).2
        show X _ + Q η * Real.log |x| ≤ 0 + M
        nlinarith [h3.2]
      refine h2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _)
      nlinarith [hη0.1, hη0.2, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have h3 : ∫⁻ k, c ^ q * ln η k Jp ^ (-q) ∂P98.freeLaw ≤ c ^ q * C := by
    rw [lintegral_const_mul' _ _ hcq.ne]; gcongr; exact (h η hη).1
  have h4 := mul_le_mul_right (key.trans h3) (S03F3.radLaw 2 (P98.tame M))⁻¹
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hM (measure_ne_top _ _), one_mul] at h4

/-- The supremum of the path of a bead on the band. -/
def pk (b : TwoSided) : ℝ≥0∞ := ∏ i, P123.supExp 4 (√2) (b.2.1 i)

theorem pk_int : ∫⁻ b, pk b ∂twoSided < ⊤ := by
  have p1 : MeasurePreserving (fun b : TwoSided => b.2.1) twoSided (Measure.pi fun _ => MoT.wiener) := measurePreserving_fst.comp measurePreserving_snd
  have m : ∀ i : Fin 3, Measurable fun w : Fin 3 → MoT.HalfPath => P123.supExp 4 (√2) (w i) := fun i =>
    (P123.measurable_supExp 4 _).comp (measurable_pi_apply i)
  have h := p1.lintegral_comp (f := fun w : Fin 3 → MoT.HalfPath => ∏ i, P123.supExp 4 (√2) (w i)) (Finset.measurable_prod _ fun i _ => m i)
  refine lt_of_eq_of_lt h ?_
  have h3 : ∫⁻ w : Fin 3 → MoT.HalfPath, ∏ i, P123.supExp 4 (√2) (w i) ∂(Measure.pi fun _ => MoT.wiener) = ∏ _i : Fin 3, ∫⁻ w, P123.supExp 4 (√2) w ∂MoT.wiener :=
    P123.lintegral_three (f := fun (_ : Fin 3) => P123.supExp 4 (√2)) fun _ => P123.measurable_supExp 4 _
  rw [h3]
  exact ENNReal.prod_lt_top fun i _ => (P123.lintegral_supExp_ne_top 4 _).lt_top

theorem hat_low {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (b : TwoSided) {s : ℝ} (hs : s ∈ Icc (-4 : ℝ) (-3)) :
    ENNReal.ofReal (Real.exp (-hat 2 c b s)) ≤ ENNReal.ofReal (Real.exp 4) * pk b := by
  have ht : (-s).toNNReal ≤ 4 := by
    rw [Real.toNNReal_le_iff_le_coe]; show -s ≤ (4 : ℝ); linarith [hs.1]
  have hx : hat 2 c b s = -condPos 2 c b.2.1 (-s).toNNReal := by unfold hat; rw [ite_eq_right (by linarith [hs.2])]
  set t := (-s).toNNReal
  have ht4 : (t : ℝ) ≤ 4 := ht
  have h1 : condPos 2 c b.2.1 t ≤ 4 + ∑ i, √2 * |b.2.1 i t| := by
    rw [Fin.sum_univ_three]
    unfold condPos
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e2 := Real.sq_sqrt (zero_le_two (α := ℝ))
    have h3 : |√2 * b.2.1 0 t + c * t| ≤ √2 * |b.2.1 0 t| + 4 := by
      refine (abs_add_le _ _).trans (add_le_add (le_of_eq (by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)])) ?_)
      rw [abs_of_nonneg (mul_nonneg hc.1 (NNReal.coe_nonneg t))]
      nlinarith [hc.1, hc.2, NNReal.coe_nonneg t]
    have h4 : (√2 * b.2.1 0 t + c * t) ^ 2 ≤ (√2 * |b.2.1 0 t| + 4) ^ 2 := sq_le_sq' (by linarith [neg_abs_le (√2 * b.2.1 0 t + c * t)]) ((le_abs_self _).trans h3)
    have h5 : 2 * b.2.1 1 t ^ 2 = (√2 * |b.2.1 1 t|) ^ 2 := by rw [mul_pow, e2, sq_abs]
    have h6 : 2 * b.2.1 2 t ^ 2 = (√2 * |b.2.1 2 t|) ^ 2 := by rw [mul_pow, e2, sq_abs]
    have p0 : 0 ≤ √2 * |b.2.1 0 t| := by positivity
    have p1 : 0 ≤ √2 * |b.2.1 1 t| := by positivity
    have p2 : 0 ≤ √2 * |b.2.1 2 t| := by positivity
    rw [h5, h6]
    nlinarith [mul_nonneg p0 p1, mul_nonneg p0 p2, mul_nonneg p1 p2]
  rw [hx, neg_neg]
  calc _ ≤ ENNReal.ofReal (Real.exp (4 + ∑ i, √2 * |b.2.1 i t|)) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h1)
    _ = ENNReal.ofReal (Real.exp 4) * ∏ i, ENNReal.ofReal (Real.exp (√2 * |b.2.1 i t|)) := by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
    _ ≤ _ := mul_le_mul_right (Finset.prod_le_prod' fun i _ => P123.le_supExp _ _ ht) _

/-- **The beads.** -/
theorem hl_neg {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) : ∃ (g : ℝ) (C : ℝ≥0∞), g ∈ Ico (1 : ℝ) 2 ∧ C < ⊤ ∧ ∀ η ∈ Ioo g 2, ∀ c ∈ Icc (0 : ℝ) 1,
    ∫⁻ ω, ln η (hl c η ω) Jp ^ (-q) ∂twoSided.prod latL ≤ C := by
  obtain ⟨g, C, hg, hC, h⟩ := lat_neg hq
  have ht : 1 + ENNReal.ofReal (Real.exp 4) * ∫⁻ b, pk b ∂twoSided < ⊤ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top pk_int⟩
  refine ⟨g, (1 + ENNReal.ofReal (Real.exp 4) * ∫⁻ b, pk b ∂twoSided) * C, hg, ENNReal.mul_lt_top ht hC, fun η hη c hc => ?_⟩
  have hη0 : η ∈ Ioo (0 : ℝ) 2 := ⟨(one_pos.trans_le hg.1).trans hη.1, hη.2⟩
  have mpk : Measurable pk := Finset.measurable_prod _ fun i _ =>
    (P123.measurable_supExp 4 _).comp ((measurable_pi_apply i).comp measurable_snd.fst)
  have ml : Measurable fun Y : HField => ln η (latField η Y) Jp ^ (-q) := ((measurable_ln measurableSet_Ioo).comp (S04C3.lat_meas η hWin)).pow_const _
  have hcts : ∀ᵐ ω ∂twoSided.prod latL, ∀ c, Continuous (hat 2 c ω.1) := P98.hat_continuous
  have hLG : ∀ᵐ ω ∂twoSided.prod latL, LG η ω.2 := Measure.quasiMeasurePreserving_snd.ae (ae_LG hη0)
  have hpt : ∀ᵐ ω ∂twoSided.prod latL, pk ω.1 < ⊤ := Measure.quasiMeasurePreserving_fst.ae (ae_lt_top mpk pk_int.ne)
  calc _ ≤ ∫⁻ ω : TwoSided × HField, (1 + ENNReal.ofReal (Real.exp 4) * pk ω.1) * ln η (latField η ω.2) Jp ^ (-q) ∂twoSided.prod latL := by
        refine lintegral_mono_ae ?_
        filter_upwards [hcts, hLG, hpt] with ω h1 h2 h3
        have hKt : 1 + ENNReal.ofReal (Real.exp 4) * pk ω.1 ≠ ⊤ :=
          (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top h3⟩).ne
        set K := 1 + ENNReal.ofReal (Real.exp 4) * pk ω.1 with hK
        have hK1 : 1 ≤ K.toReal := by
          have := ENNReal.toReal_mono hKt (show 1 ≤ K from le_self_add)
          simpa using this
        have hK0 : 0 < K.toReal := one_pos.trans_le hK1
        have h4 : ln η (latField η ω.2) Jp ≤ ENNReal.ofReal (Real.exp (η / 2 * Real.log K.toReal)) * ln η (hl c η ω) Jp :=
          rd_len_le hη0 (P := fun _ => 0) continuous_const (h1 c) h2 (c := Real.log K.toReal) (B := Jp) measurableSet_Ioo fun x hx => by
            have h5 := (hat_low hc ω.1 (log_Jp hx)).trans (show _ ≤ K from le_add_self)
            have h6 := (ENNReal.ofReal_le_iff_le_toReal hKt).1 h5
            have h7 := (Real.le_log_iff_exp_le hK0).2 h6
            linarith
        refine (neg_le hq (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top h4).trans ?_
        gcongr
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
        refine ENNReal.ofReal_le_of_le_toReal ?_
        rw [← Real.le_log_iff_exp_le hK0]
        have h8 := Real.log_nonneg hK1
        have h9 : η / 2 * q ≤ 1 := by nlinarith [hη0.1, hη0.2]
        nlinarith [mul_le_mul_of_nonneg_right h9 h8]
    _ = (∫⁻ b, (1 + ENNReal.ofReal (Real.exp 4) * pk b) ∂twoSided) * ∫⁻ Y, ln η (latField η Y) Jp ^ (-q) ∂latL :=
        lintegral_prod_mul (f := fun b => 1 + ENNReal.ofReal (Real.exp 4) * pk b) ((mpk.const_mul _).const_add _).aemeasurable ml.aemeasurable
    _ ≤ _ := by
        rw [lintegral_add_left measurable_const, lintegral_const_mul _ mpk, lintegral_one, measure_univ]; gcongr; exact h η hη

theorem Jm_far {x : ℝ} (hx : x ∈ Jm) : x ∈ outR ∧ x ∈ Jf := by
  have h1 : 0 < Real.exp (-4) := Real.exp_pos _
  have h2 : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have h3 : 1 < |x - Real.exp 1| := by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]
  exact ⟨h3.le, h3, ne_J (Or.inr hx)⟩

theorem mean_low (hη : η ∈ Ioo (0 : ℝ) 2) (ha : a ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Jm) : -8 ≤ tagMean η a 1 (x : ℂ) := by
  have h := log_Jm hx
  have hE : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : 0 < Real.exp (-4) := Real.exp_pos _
  have h4 : Real.exp (-3) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have h2 : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have hQ : 0 ≤ Q η := by unfold Q QuantumZipper.Qc; have := hη.1; positivity
  have e1 : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real]; rfl
  have e2 : ‖(x : ℂ) - (Real.exp 1 : ℝ)‖ = Real.exp 1 - x := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hx.2])]; ring
  have h5 : Real.log (Real.exp 1 - x) ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by linarith [hx.2]), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [hx.1, Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  unfold tagMean
  rw [e1, e2, max_eq_right (by linarith [h.2]), max_eq_left zero_le_one, abs_of_nonpos (by linarith [h.2])]
  nlinarith [h.1, h.2, hη.1, hη.2, ha.1, ha.2, mul_nonneg hQ (show 0 ≤ -Real.log |x| by linarith [h.2]),
    mul_le_mul_of_nonneg_left h5 hη.1.le, mul_nonneg ha.1 (show 0 ≤ 4 + Real.log |x| by linarith [h.1])]

/-- **The tagged field.** -/
theorem tag_ge (hη : η ∈ Ioo (0 : ℝ) 2) (ha : a ∈ Icc (0 : ℝ) 1) {G : HField} (H : Tg η (tagFld η a 1 G 0)) (H1 : Sk03.EdgeGood η {0}ᶜ G) :
    ln η G Jm ≤ ENNReal.ofReal (Real.exp 8) * ln η (tagFld η a 1 G 0) Jm := by
  have h0 : ∀ z ∈ points farW ∪ onLine Jf, 1 < ‖z - (Real.exp 1 : ℝ)‖ ∧ z ≠ 0 := by
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact ⟨(mem_far.1 hz).2, half_nz (mem_far.1 hz).1⟩
    · refine ⟨?_, Complex.ofReal_ne_zero.2 hx.2⟩
      show 1 < ‖(x : ℂ) - (Real.exp 1 : ℝ)‖
      rw [← Complex.ofReal_sub, Complex.norm_real]; exact hx.1
  have cl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points farW ∪ onLine Jf) :=
    ContinuousOn.log (by fun_prop) fun z hz => norm_ne_zero_iff.2 (h0 z hz).2
  have cw : ContinuousOn (fun z => tagMean η a 1 z) (points farW ∪ onLine Jf) := by
    have e : (fun z => tagMean η a 1 z) = fun z => (-(a * |Real.log ‖z‖|) - Q η * Real.log ‖z‖) + wfar η z := by
      funext z; unfold tagMean wfar; rw [max_eq_left (zero_le_one (α := ℝ))]; ring
    rw [e]
    exact ((continuousOn_const.mul cl.abs).neg.sub (continuousOn_const.mul cl)).add cont_wfar
  have e : restrictField farW (tagFld η a 1 G 0) = restrictField farW G + regular farW (tagMean η a 1) := by
    have e0 : tagFld η a 1 G 0 = G + regular hWin (tagMean η a 1) := S11T.shift_zero _
    rw [e0, S03S2.rest_add far_le, S03S2.rest_reg far_le (S03S2.loc_cont (cont_tagMean η a 1))]
  have h1 := S03A2.edge_local far_le flat_far inter_subset_right ⟨H1.lim, H1.bands⟩
  have h2 := (S03A2.edge_event flat_far h1.1).weyl _ cw
  rw [← e, (far_len H.ok).1, h1.2, eL0] at h2
  rw [ln_lt hη, ln_lt hη, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
  gcongr
  have mJ : MeasurableSet Jm := measurableSet_Ioo
  have h3 : ENNReal.ofReal (Real.exp (-8)) * qLen η G Jm ≤ qLen η (tagFld η a 1 G 0) Jm := by
    refine le_trans ?_ (Measure.restrict_apply_le nearTagᶜ Jm)
    rw [h2, withDensity_apply _ mJ]
    refine le_trans (le_of_eq ?_) (setLIntegral_mono' mJ fun x hx =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (show -8 ≤ η / 2 * tagMean η a 1 (x : ℂ) by nlinarith [mean_low hη ha hx, hη.1, hη.2])))
    rw [setLIntegral_const, Measure.restrict_apply mJ, inter_eq_left.2 fun x hx => (Jm_far hx).2]
  calc qLen η G Jm = ENNReal.ofReal (Real.exp 8) * (ENNReal.ofReal (Real.exp (-8)) * qLen η G Jm) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    _ ≤ _ := by gcongr

/-- **(E2)** Negative moments of the length on the left. -/
theorem left_neg {q : ℝ} (hq : 0 < q) : ∃ (g : ℝ) (C : ℝ≥0∞), g ∈ Ico (1 : ℝ) 2 ∧ C < ⊤ ∧ ∀ η ∈ Ioo g 2, ∀ a ∈ Ioc (0 : ℝ) 1,
    ∫⁻ G, ln η (tagFld η a 1 G 0) (Iio 0) ^ (-q) ∂freeH ≤ C := by
  obtain ⟨g, C, hg, hC, h⟩ := free_neg hq
  have h8 : ENNReal.ofReal (Real.exp 8) ^ q < ⊤ := ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top
  refine ⟨g, ENNReal.ofReal (Real.exp 8) ^ q * C, hg, ENNReal.mul_lt_top h8 hC, fun η hη a ha => ?_⟩
  have hη0 : η ∈ Ioo (0 : ℝ) 2 := ⟨(one_pos.trans_le hg.1).trans hη.1, hη.2⟩
  calc _ ≤ ∫⁻ G, ENNReal.ofReal (Real.exp 8) ^ q * ln η G Jm ^ (-q) ∂freeH := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_Tg hη0 ha.1, free_good' hη0] with G h1 h2
        refine neg_le hq (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top ((tag_ge hη0 ⟨ha.1.le, ha.2⟩ (h1 0) h2).trans ?_)
        exact mul_le_mul_right (measure_mono fun x (hx : x ∈ Jm) => (show x < 0 by linarith [Real.exp_pos (-4), hx.2])) _
    _ ≤ _ := by rw [lintegral_const_mul' _ _ h8.ne]; gcongr; exact (h η hη).2

end CriticalFK.P433
