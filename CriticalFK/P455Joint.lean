import CriticalFK.P455Key
import CriticalFK.P455Good

/-! # P455, part 6. The law of (start, length, path) of one side, mixed over the other side -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P455

variable {n1 : ℝ → ℝ → ℝ≥0∞} {μ : Measure SP}

lemma measurable_corner : Measurable S07.cornerLaw := P165.measurable_cornerLaw P149.L5_1_of

/-- Images of a kernel under maps which depend on the parameter. -/
lemma measurable_mapk {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {κ : A → Measure B} (hκ : Measurable κ) (hb : ∀ a, κ a univ ≤ 1) {f : A × B → C} (hf : Measurable f) :
    Measurable fun a => (κ a).map fun b => f (a, b) := by
  let K : Kernel A B := ⟨κ, hκ⟩
  have : IsFiniteKernel K := ⟨⟨1, ENNReal.one_lt_top, hb⟩⟩
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e : (fun a => (κ a).map (fun b => f (a, b)) s) = fun a => K a (Prod.mk a ⁻¹' (f ⁻¹' s)) := by
    funext a
    rw [Measure.map_apply (show Measurable fun b => f (a, b) from hf.comp measurable_prodMk_left) hs]
    rfl
  rw [e]
  exact Kernel.measurable_kernel_prodMk_left (hf hs)

/-- One side of the corner path from `z`, with its start and its length. -/
def sideLaw (z : ℝ × ℝ) : Measure ((ℝ × ℝ) × SP) :=
  (S07.cornerLaw z).map fun v => ((z.1, len v), sl v.2)

lemma measurable_side (z : ℝ × ℝ) : Measurable fun v : S07.CornerPath => ((z.1, len v), sl v.2) :=
  (measurable_const.prodMk measurable_len).prodMk (measurable_sl.comp measurable_snd)

lemma measurable_sideLaw : Measurable sideLaw :=
  measurable_mapk measurable_corner (P165.cornerLaw_mass P149.L5_1_of)
    (f := fun p : (ℝ × ℝ) × S07.CornerPath => ((p.1.1, len p.2), sl p.2.2))
    ((measurable_fst.fst.prodMk (measurable_len.comp measurable_snd)).prodMk
      (measurable_sl.comp measurable_snd.snd))

def wt (z : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-z.1) * Real.exp (-z.2))
lemma measurable_wt : Measurable wt := by unfold wt; fun_prop
lemma wt_ne (z : ℝ × ℝ) : wt z ≠ 0 := by unfold wt; simp; positivity

/-- `∫∫ e^{-z₁-z₂} dz` of the side laws: a finite measure. -/
def J : Measure ((ℝ × ℝ) × SP) := ((volume.restrict S41.quadrant).withDensity wt).bind sideLaw

lemma lintegral_J {F : (ℝ × ℝ) × SP → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂J = ∫⁻ z in S41.quadrant, wt z * ∫⁻ v, F ((z.1, len v), sl v.2) ∂S07.cornerLaw z := by
  have h1 : Measurable fun z => ∫⁻ q, F q ∂sideLaw z :=
    (Measure.measurable_lintegral hF).comp measurable_sideLaw
  rw [J, Measure.lintegral_bind measurable_sideLaw.aemeasurable hF.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ measurable_wt h1]
  refine lintegral_congr fun z => ?_
  rw [Pi.mul_apply, sideLaw, lintegral_map hF (measurable_side z)]

lemma quad_prod : (volume : Measure (ℝ × ℝ)).restrict S41.quadrant =
    (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) :=
  (Measure.prod_restrict _ _).symm

lemma wt_mass : ∫⁻ z in S41.quadrant, wt z < ⊤ := by
  have h1 : ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (.of_forall fun _ => (Real.exp_pos _).le), integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]
  have hm : Measurable fun a : ℝ => ENNReal.ofReal (Real.exp (-a)) := by fun_prop
  rw [quad_prod]
  simp only [wt, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_prod_mul hm.aemeasurable hm.aemeasurable, h1]
  simp

instance : IsFiniteMeasure J := by
  refine ⟨?_⟩
  have h : J univ = ∫⁻ q, (1 : (ℝ × ℝ) × SP → ℝ≥0∞) q ∂J := by simp
  rw [h, lintegral_J measurable_one]
  refine (lintegral_mono fun z => ?_).trans_lt wt_mass
  simp only [Pi.one_apply, lintegral_one]
  exact mul_le_of_le_one_right zero_le (P165.cornerLaw_mass P149.L5_1_of z)

def wC (z : ℝ × ℝ) : ℝ≥0∞ := wt z * ENNReal.ofReal ((z.1 + z.2) ^ 2)
lemma measurable_wC : Measurable wC := measurable_wt.mul (by fun_prop)

/-- What the other side contributes. -/
def Nn (n1 : ℝ → ℝ → ℝ≥0∞) (p : ℝ × ℝ) : ℝ≥0∞ := ∫⁻ b in Ioi (0 : ℝ), wC (p.1, b) * n1 b p.2

lemma measurable_Nn (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) : Measurable (Nn n1) := by
  refine Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ => wC (q.1.1, q.2) * n1 q.2 q.1.2) ?_
  exact (measurable_wC.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (hn.comp (measurable_snd.prodMk measurable_fst.snd))

lemma R_univ (hμ : S42.IsCauchySide μ) (hH : S42.Harmonic n1 μ) (t : ℝ≥0) :
    ∀ᵐ p : ℝ × ℝ, p ∈ S41.quadrant → (t : ℝ) < p.2 →
      R n1 μ t t ((univ : Set SP).indicator 1) p = n1 p.1 p.2 := by
  filter_upwards [harm hμ hH t] with p h hp ht
  rw [h hp ht]
  simp [R]

/-- **The law of one side**, tested by the length and the path up to `t`. -/
theorem joint (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hμ : S42.IsCauchySide μ)
    (hH : S42.Harmonic n1 μ) {k : ℝ≥0∞} (hk : Prodk n1 k) (hkt : k < ⊤) (t : ℝ≥0)
    {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) {E : Set SP} (hE : MeasurableSet E) :
    k * ∫⁻ q, {q : (ℝ × ℝ) × SP | (t : ℝ) < q.1.2}.indicator (fun q => g q.1 * E.indicator 1 (stop t q.2)) q ∂J =
      ∫⁻ p in S41.quadrant, {p : ℝ × ℝ | (t : ℝ) < p.2}.indicator
        (fun p => g p * (R n1 μ t t (E.indicator 1) p * Nn n1 p)) p := by
  have := hμ.prob
  have hE1 : Measurable (E.indicator (1 : SP → ℝ≥0∞)) := measurable_one.indicator hE
  have hR : Measurable (R n1 μ t t (E.indicator 1)) := measurable_R hn t t hE1
  have hS : MeasurableSet {q : (ℝ × ℝ) × SP | (t : ℝ) < q.1.2} := measurableSet_lt measurable_const measurable_fst.snd
  have hF : Measurable ({q : (ℝ × ℝ) × SP | (t : ℝ) < q.1.2}.indicator
      fun q => g q.1 * E.indicator (1 : SP → ℝ≥0∞) (stop t q.2)) :=
    ((hg.comp measurable_fst).mul (hE1.comp ((measurable_stop t).comp measurable_snd))).indicator hS
  have hF' : Measurable fun z : ℝ × ℝ => ∫⁻ v, {q : (ℝ × ℝ) × SP | (t : ℝ) < q.1.2}.indicator
      (fun q => g q.1 * E.indicator (1 : SP → ℝ≥0∞) (stop t q.2)) ((z.1, len v), sl v.2) ∂S07.cornerLaw z := by
    have h1 := (Measure.measurable_lintegral hF).comp measurable_sideLaw
    have e : (fun z : ℝ × ℝ => ∫⁻ v, {q : (ℝ × ℝ) × SP | (t : ℝ) < q.1.2}.indicator
        (fun q => g q.1 * E.indicator (1 : SP → ℝ≥0∞) (stop t q.2)) ((z.1, len v), sl v.2) ∂S07.cornerLaw z) =
        fun z => ∫⁻ q, {q : (ℝ × ℝ) × SP | (t : ℝ) < q.1.2}.indicator
          (fun q => g q.1 * E.indicator (1 : SP → ℝ≥0∞) (stop t q.2)) q ∂sideLaw z := funext fun z => (lintegral_map hF (measurable_side z)).symm
    rw [e]
    exact h1
  -- the integrand of the triple integral
  let H : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun q => if (t : ℝ) < q.2 then
    wC q.1 * (g (q.1.1, q.2) * (R n1 μ t t (E.indicator 1) (q.1.1, q.2) * n1 q.1.2 q.2)) else 0
  have hH' : Measurable H := by
    refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
    exact (measurable_wC.comp measurable_fst).mul ((hg.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      ((hR.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hn.comp (measurable_fst.snd.prodMk measurable_snd))))
  have h2 := Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) |>.ae
    (ae_line (R_univ hμ hH t))
  have step : ∀ᵐ z ∂volume.restrict S41.quadrant,
      k * (wt z * ∫⁻ v, {q : (ℝ × ℝ) × SP | (t : ℝ) < q.1.2}.indicator
        (fun q => g q.1 * E.indicator (1 : SP → ℝ≥0∞) (stop t q.2)) ((z.1, len v), sl v.2) ∂S07.cornerLaw z) =
      ∫⁻ T in Ioi (0 : ℝ), H (z, T) := by
    refine (ae_restrict_iff' measurableSet_quadrant).2 ?_
    filter_upwards [key hn hμ hH hk hkt t, h2] with z h1 h2 hz
    have h1 := h1 hz (fun T => g (z.1, T)) E univ (hg.comp measurable_prodMk_left) hE .univ
    have e1 : ∫⁻ v, {q : (ℝ × ℝ) × SP | (t : ℝ) < q.1.2}.indicator
        (fun q => g q.1 * E.indicator (1 : SP → ℝ≥0∞) (stop t q.2)) ((z.1, len v), sl v.2) ∂S07.cornerLaw z =
        ∫⁻ v in {v | (t : ℝ) < len v}, g (z.1, len v) *
          (E.indicator 1 (stop t (sl v.2)) * (univ : Set SP).indicator 1 (stop t (sr v.2))) ∂S07.cornerLaw z := by
      rw [← lintegral_indicator (measurableSet_lt measurable_const measurable_len)]
      refine lintegral_congr fun v => ?_
      simp [indicator]
    rw [e1, mul_left_comm, h1, ← mul_assoc]
    change wC z * _ = _
    have hm : Measurable fun T : ℝ => g (z.1, T) * (R n1 μ t t (E.indicator 1) (z.1, T) *
        R n1 μ t t ((univ : Set SP).indicator 1) (z.2, T)) :=
      (hg.comp measurable_prodMk_left).mul ((hR.comp measurable_prodMk_left).mul
        ((measurable_R hn t t (measurable_one.indicator .univ)).comp measurable_prodMk_left))
    rw [← lintegral_const_mul _ hm]
    have hsub : Ioi (t : ℝ) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (NNReal.coe_nonneg t)
    have e2 : ∀ T, H (z, T) = (Ioi (t : ℝ)).indicator (fun T => H (z, T)) T := by
      intro T
      by_cases hT : (t : ℝ) < T
      · rw [indicator_of_mem (show T ∈ Ioi (t : ℝ) from hT)]
      · rw [indicator_of_notMem (show T ∉ Ioi (t : ℝ) from hT)]; simp [H, hT]
    rw [lintegral_congr e2, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.2 hsub]
    refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 ?_)
    filter_upwards [h2] with T h2 hT
    have hT : (t : ℝ) < T := hT
    rw [h2 ⟨hz.2, (NNReal.coe_nonneg t).trans_lt hT⟩ hT]
    simp only [H, if_pos hT]
  have hwF : Measurable fun z : ℝ × ℝ => wt z * ∫⁻ v, {q : (ℝ × ℝ) × SP | (t : ℝ) < q.1.2}.indicator
      (fun q => g q.1 * E.indicator (1 : SP → ℝ≥0∞) (stop t q.2)) ((z.1, len v), sl v.2) ∂S07.cornerLaw z :=
    measurable_wt.mul hF'
  rw [lintegral_J hF, ← lintegral_const_mul _ hwF, lintegral_congr_ae step, quad_prod,
    lintegral_prod _ hH'.lintegral_prod_right'.aemeasurable]
  have hG : Measurable ({p : ℝ × ℝ | (t : ℝ) < p.2}.indicator
      (fun p => g p * (R n1 μ t t (E.indicator 1) p * Nn n1 p))) :=
    (hg.mul (hR.mul (measurable_Nn hn))).indicator (measurableSet_lt measurable_const measurable_snd)
  rw [lintegral_prod _ hG.aemeasurable]
  refine lintegral_congr fun a => ?_
  have hsw : Measurable (Function.uncurry fun b T : ℝ => H ((a, b), T)) :=
    hH'.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hsw.aemeasurable]
  refine lintegral_congr fun T => ?_
  by_cases hT : (t : ℝ) < T
  · rw [indicator_of_mem (show (a, T) ∈ {p : ℝ × ℝ | (t : ℝ) < p.2} from hT)]
    simp only [H, if_pos hT, Nn]
    rw [← lintegral_const_mul, ← lintegral_const_mul]
    · refine lintegral_congr fun b => ?_
      ring
    · exact ((measurable_wC.comp measurable_prodMk_left).mul (hn.comp measurable_prodMk_right)).const_mul _
    · exact (measurable_wC.comp measurable_prodMk_left).mul (hn.comp measurable_prodMk_right)
  · rw [indicator_of_notMem (show (a, T) ∉ {p : ℝ × ℝ | (t : ℝ) < p.2} from hT)]
    simp [H, hT]

/-- Almost every sample has the path properties and a positive length. -/
lemma ae_J (hμ : S42.IsCauchySide μ) : ∀ᵐ q ∂J, q ∈ good ∩ {q | 0 < q.1.2} := by
  have hm : MeasurableSet (good ∩ {q : (ℝ × ℝ) × SP | 0 < q.1.2}) :=
    measurableSet_good.inter (measurableSet_lt measurable_const measurable_fst.snd)
  have h1 : Measurable ((good ∩ {q : (ℝ × ℝ) × SP | 0 < q.1.2})ᶜ.indicator (1 : (ℝ × ℝ) × SP → ℝ≥0∞)) :=
    measurable_one.indicator hm.compl
  change J (good ∩ {q : (ℝ × ℝ) × SP | 0 < q.1.2})ᶜ = 0
  rw [← lintegral_indicator_one hm.compl, lintegral_J h1]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [(ae_restrict_iff' measurableSet_quadrant).2 (good_corner hμ)] with z hz
  have : ∫⁻ v, (good ∩ {q : (ℝ × ℝ) × SP | 0 < q.1.2})ᶜ.indicator (1 : (ℝ × ℝ) × SP → ℝ≥0∞)
      ((z.1, len v), sl v.2) ∂S07.cornerLaw z = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hz] with v hv
    have hmem : (((z.1, len v), sl v.2) : (ℝ × ℝ) × SP) ∈ good ∩ {q : (ℝ × ℝ) × SP | 0 < q.1.2} := ⟨hv.1, hv.2.2⟩
    exact indicator_of_notMem (notMem_compl_iff.2 hmem) _
  rw [this, mul_zero]

end CriticalFK.P455
