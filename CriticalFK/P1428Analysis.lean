import CriticalFK.P1428Algebra

/-! P1428: two-scale lattice cells, a Gaussian majorant on moving fibres, dominated convergence. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators
namespace CriticalFK.P1428

/-- Standard Gaussian weight. -/
def gs {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := Real.exp (-(∑ i, x i ^ 2) / 2)

theorem gs_pos {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 < gs x := Real.exp_pos _

theorem gs_cont {ι : Type*} [Fintype ι] : Continuous (gs : (ι → ℝ) → ℝ) := by
  unfold gs; fun_prop

/-- The lattice cell of `t`. -/
def cel {ι : Type*} (P : ℝ) (t : ι → ℝ) : ι → ℤ := fun i => ⌊P * t i⌋

/-- Corner of the cell in scaled coordinates. -/
def cor {ι : Type*} (P : ℝ) (t : ι → ℝ) : ι → ℝ := P⁻¹ • ic (cel P t)

theorem cel_meas {ι : Type*} (P : ℝ) : Measurable (cel (ι := ι) P) := by
  unfold cel; fun_prop

theorem cor_meas {ι : Type*} (P : ℝ) : Measurable (cor (ι := ι) P) := by
  unfold cor ic cel; fun_prop

theorem cor_dist {ι : Type*} [Fintype ι] {P : ℝ} (hP : 0 < P) (t : ι → ℝ) :
    ‖t - cor P t‖ ≤ 1 / P := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h1 := Int.floor_le (P * t i)
  have h2 := Int.lt_floor_add_one (P * t i)
  have e : (t - cor P t) i = (P * t i - (⌊P * t i⌋ : ℝ)) / P := by
    simp only [Pi.sub_apply, cor, cel, ic, Pi.smul_apply, smul_eq_mul]; field_simp
  rw [e, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hP.le)]
  exact div_le_div_of_nonneg_right (by linarith) hP.le

theorem cor_tendsto {ι : Type*} [Fintype ι] {P : ℕ → ℝ} (hP : Tendsto P atTop atTop)
    (t : ι → ℝ) : Tendsto (fun j => cor (P j) t) atTop (𝓝 t) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (tendsto_const_nhds.div_atTop hP : Tendsto (fun j => 1 / P j) atTop (𝓝 0))
  filter_upwards [hP.eventually_gt_atTop 0] with j hj
  rw [norm_sub_rev]; exact cor_dist hj t

theorem cel_volume {ι : Type*} [Fintype ι] {P : ℝ} (hP : 0 < P) (k : ι → ℤ) :
    (volume : Measure (ι → ℝ)) (cel P ⁻¹' {k}) = ENNReal.ofReal (P⁻¹ ^ Fintype.card ι) := by
  have e : cel P ⁻¹' {k} =
      Set.pi univ (fun i => Ico ((k i : ℝ) / P) (((k i : ℝ) + 1) / P)) := by
    ext t
    simp only [mem_preimage, mem_singleton_iff, Set.mem_pi, mem_univ, true_imp_iff, mem_Ico,
      funext_iff, cel, Int.floor_eq_iff, div_le_iff₀ hP, lt_div_iff₀ hP, mul_comm P]
  rw [e, volume_pi_pi]
  simp only [Real.volume_Ico]
  have : ∀ i : ι, ((k i : ℝ) + 1) / P - (k i : ℝ) / P = P⁻¹ := by
    intro i; field_simp; ring
  simp only [this, Finset.prod_const, Finset.card_univ]
  rw [ENNReal.ofReal_pow (by positivity)]

/-- A double lattice sum with two scales is an integral over cells. -/
theorem cell_sum {ι κ : Type*} [Fintype ι] [Fintype κ] {Q P : ℝ} (hQ : 0 < Q) (hP : 0 < P)
    {F : (ι → ℤ) → (κ → ℤ) → ℝ}
    (hF : Integrable (fun z : (ι → ℝ) × (κ → ℝ) => F (cel Q z.1) (cel P z.2))) :
    ∫ z : (ι → ℝ) × (κ → ℝ), F (cel Q z.1) (cel P z.2) =
      Q⁻¹ ^ Fintype.card ι * P⁻¹ ^ Fintype.card κ * ∑' e, ∑' n, F e n := by
  set c : (ι → ℝ) × (κ → ℝ) → (ι → ℤ) × (κ → ℤ) := fun z => (cel Q z.1, cel P z.2) with hc
  have cm : Measurable c :=
    ((cel_meas Q).comp measurable_fst).prodMk ((cel_meas P).comp measurable_snd)
  set w : ℝ := Q⁻¹ ^ Fintype.card ι * P⁻¹ ^ Fintype.card κ with hw
  have wp : 0 < w := by positivity
  have hmap : (volume : Measure ((ι → ℝ) × (κ → ℝ))).map c =
      ENNReal.ofReal w • Measure.count := by
    refine Measure.ext_of_singleton fun k => ?_
    rw [Measure.map_apply cm (measurableSet_singleton k)]
    have e : c ⁻¹' {k} = (cel Q ⁻¹' {k.1}) ×ˢ (cel P ⁻¹' {k.2}) := by
      ext z; simp [hc, Prod.ext_iff]
    rw [e, Measure.volume_eq_prod, Measure.prod_prod, cel_volume hQ, cel_volume hP,
      ← ENNReal.ofReal_mul (by positivity)]
    simp [hw]
  let G : (ι → ℤ) × (κ → ℤ) → ℝ := fun k => F k.1 k.2
  have hG : AEStronglyMeasurable G ((volume : Measure ((ι → ℝ) × (κ → ℝ))).map c) :=
    (Measurable.of_discrete).aestronglyMeasurable
  have hi : Integrable G ((volume : Measure ((ι → ℝ) × (κ → ℝ))).map c) :=
    (integrable_map_measure hG cm.aemeasurable).2 hF
  have h1 : ∫ z, G (c z) = ∫ k, G k ∂((volume : Measure ((ι → ℝ) × (κ → ℝ))).map c) :=
    (integral_map cm.aemeasurable hG).symm
  rw [hmap, integrable_smul_measure (by simpa using wp) ENNReal.ofReal_ne_top] at hi
  have hs : Summable G := (integrable_count_iff.1 hi).of_norm
  have h2 : ∫ k, G k ∂(Measure.count : Measure ((ι → ℤ) × (κ → ℤ))) = ∑' k, G k := by
    rw [integral_countable hi]
    refine tsum_congr fun k => ?_
    rw [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  change ∫ z, G (c z) = _
  rw [h1, hmap, integral_smul_measure, h2, ENNReal.toReal_ofReal wp.le, smul_eq_mul,
    hs.tsum_prod]

theorem sq_norm_le {ι : Type*} [Fintype ι] (x : ι → ℝ) : ‖x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
  have h0 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have : ‖x‖ ≤ Real.sqrt (∑ i, x i ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => x i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i))
  calc _ ≤ Real.sqrt (∑ i, x i ^ 2) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt h0

theorem sum_sq_le {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∑ i, x i ^ 2 ≤ Fintype.card ι * ‖x‖ ^ 2 := by
  calc ∑ i, x i ^ 2 ≤ ∑ _i : ι, ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs]; have := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at this; gcongr
    _ = _ := by simp

variable {ι : Type*} [Fintype ι] {r D : ℕ}

/-- Gaussian majorant; the base point `a` may grow linearly in the first variable. -/
theorem maj (L : (Fin r → ℝ) →ₗ[ℝ] (Fin D → ℝ)) (hL : Function.Injective L) {K : ℝ}
    (hK : 0 ≤ K) :
    ∃ G : (ι → ℝ) × (Fin r → ℝ) → ℝ, Integrable G ∧ ∀ ε u t t' a, ‖ε - u‖ ≤ 1 → ‖t - t'‖ ≤ 1 →
      ‖a‖ ≤ K * (1 + ‖u‖) → gs u * gs (a + L t') ≤ G (ε, t) := by
  obtain ⟨c, hc, hA⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
  have hc' : (0 : ℝ) < c := hc
  set H : ℝ := 1 + c * K + c with hH
  have hcK : 0 ≤ c * K := by positivity
  have hH1 : 1 ≤ H := by linarith
  set N : ℝ := Fintype.card ι + r + 1 with hN
  have hNp : 0 < N := by positivity
  set b : ℝ := 1 / (12 * H ^ 2 * N) with hb
  have hbp : 0 < b := by positivity
  refine ⟨fun z => Real.exp (1 / 2) *
    ((∏ i, Real.exp (-b * z.1 i ^ 2)) * ∏ i, Real.exp (-b * z.2 i ^ 2)), ?_, ?_⟩
  · exact ((Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hbp)).mul_prod
      (Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hbp))).const_mul _
  intro ε u t t' a h1 h2 h3
  set v := a + L t' with hv
  have ht' : ‖t'‖ ≤ c * ‖L t'‖ := by simpa [dist_eq_norm] using hA.le_mul_dist t' 0
  have hLt : ‖L t'‖ ≤ ‖v‖ + ‖a‖ := by
    have : L t' = v - a := by rw [hv]; abel
    rw [this]; exact norm_sub_le _ _
  have hu0 := norm_nonneg u
  have hv0 := norm_nonneg v
  have hε : ‖ε‖ ≤ H * (1 + ‖u‖ + ‖v‖) := by
    have : ‖ε‖ ≤ ‖ε - u‖ + ‖u‖ := by simpa using norm_add_le (ε - u) u
    nlinarith
  have ht : ‖t‖ ≤ H * (1 + ‖u‖ + ‖v‖) := by
    have h4 : ‖t‖ ≤ ‖t - t'‖ + ‖t'‖ := by simpa using norm_add_le (t - t') t'
    have h5 : (c : ℝ) * ‖L t'‖ ≤ c * (‖v‖ + K * (1 + ‖u‖)) := by gcongr; linarith
    have h6 : 0 ≤ (c : ℝ) * ‖u‖ := by positivity
    have h7 : 0 ≤ (c : ℝ) * K * ‖v‖ := by positivity
    rw [hH]; nlinarith
  have hT : (1 + ‖u‖ + ‖v‖) ^ 2 ≤ 3 * (1 + ‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    nlinarith [sq_nonneg (1 - ‖u‖), sq_nonneg (1 - ‖v‖), sq_nonneg (‖u‖ - ‖v‖)]
  have hsq : ∀ x : ℝ, 0 ≤ x → x ≤ H * (1 + ‖u‖ + ‖v‖) →
      x ^ 2 ≤ H ^ 2 * (3 * (1 + ‖u‖ ^ 2 + ‖v‖ ^ 2)) := fun x h0 hx => by
    calc x ^ 2 ≤ (H * (1 + ‖u‖ + ‖v‖)) ^ 2 := by gcongr
      _ = H ^ 2 * (1 + ‖u‖ + ‖v‖) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have s1 : ∑ i, ε i ^ 2 ≤ N * (H ^ 2 * (3 * (1 + ‖u‖ ^ 2 + ‖v‖ ^ 2))) := by
    refine (sum_sq_le ε).trans (mul_le_mul ?_ (hsq _ (norm_nonneg _) hε) (sq_nonneg _) hNp.le)
    rw [hN]; have : (0 : ℝ) ≤ r := by positivity
    linarith
  have s2 : ∑ i, t i ^ 2 ≤ N * (H ^ 2 * (3 * (1 + ‖u‖ ^ 2 + ‖v‖ ^ 2))) := by
    refine (sum_sq_le t).trans (mul_le_mul ?_ (hsq _ (norm_nonneg _) ht) (sq_nonneg _) hNp.le)
    rw [hN, Fintype.card_fin]; have : (0 : ℝ) ≤ Fintype.card ι := by positivity
    linarith
  have s3 : b * (∑ i, ε i ^ 2) + b * (∑ i, t i ^ 2) ≤ (1 + ‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
    calc _ ≤ b * (N * (H ^ 2 * (3 * (1 + ‖u‖ ^ 2 + ‖v‖ ^ 2)))) +
          b * (N * (H ^ 2 * (3 * (1 + ‖u‖ ^ 2 + ‖v‖ ^ 2)))) := by gcongr
      _ = _ := by rw [hb]; field_simp; ring
  have k1 : ∑ i, -b * ε i ^ 2 = -(b * ∑ i, ε i ^ 2) := by rw [← Finset.mul_sum]; ring
  have k2 : ∑ i, -b * t i ^ 2 = -(b * ∑ i, t i ^ 2) := by rw [← Finset.mul_sum]; ring
  have q1 := sq_norm_le u
  have q2 := sq_norm_le v
  dsimp only
  rw [gs, gs, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [k1, k2]; linarith

/-- Dominated convergence with moving nodes. -/
theorem dct (L : (Fin r → ℝ) →ₗ[ℝ] (Fin D → ℝ)) (hL : Function.Injective L) {K B : ℝ}
    (hK : 0 ≤ K) {u : ℕ → (ι → ℝ) × (Fin r → ℝ) → ι → ℝ}
    {t : ℕ → (ι → ℝ) × (Fin r → ℝ) → Fin r → ℝ} {a : ℕ → (ι → ℝ) × (Fin r → ℝ) → Fin D → ℝ}
    {H : ℕ → (ι → ℝ) × (Fin r → ℝ) → ℝ} {H₀ : (ι → ℝ) × (Fin r → ℝ) → ℝ} {a₀ : Fin D → ℝ}
    (mu : ∀ j, Measurable (u j)) (mt : ∀ j, Measurable (t j)) (ma : ∀ j, Measurable (a j))
    (mH : ∀ j, Measurable (H j)) (hu : ∀ᶠ j in atTop, ∀ z, ‖z.1 - u j z‖ ≤ 1)
    (ht : ∀ᶠ j in atTop, ∀ z, ‖z.2 - t j z‖ ≤ 1)
    (ha : ∀ᶠ j in atTop, ∀ z, ‖a j z‖ ≤ K * (1 + ‖u j z‖)) (hB : ∀ j z, |H j z| ≤ B)
    (lu : ∀ z, Tendsto (fun j => u j z) atTop (𝓝 z.1))
    (lt : ∀ z, Tendsto (fun j => t j z) atTop (𝓝 z.2))
    (la : ∀ z, Tendsto (fun j => a j z) atTop (𝓝 a₀))
    (lH : ∀ z, Tendsto (fun j => H j z) atTop (𝓝 (H₀ z))) :
    (∀ᶠ j in atTop, Integrable fun z => gs (u j z) * gs (a j z + L (t j z)) * H j z) ∧
    Tendsto (fun j => ∫ z, gs (u j z) * gs (a j z + L (t j z)) * H j z) atTop
      (𝓝 (∫ z, gs z.1 * gs (a₀ + L z.2) * H₀ z)) := by
  obtain ⟨G, hG, hle⟩ := maj (ι := ι) L hL hK
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hm : ∀ j, AEStronglyMeasurable
      (fun z => gs (u j z) * gs (a j z + L (t j z)) * H j z) volume := fun j =>
    (((gs_cont.measurable.comp (mu j)).mul (gs_cont.measurable.comp
      ((ma j).add (hLc.measurable.comp (mt j))))).mul (mH j)).aestronglyMeasurable
  have hbd : ∀ᶠ j in atTop, ∀ z,
      ‖gs (u j z) * gs (a j z + L (t j z)) * H j z‖ ≤ G z * B := by
    filter_upwards [hu, ht, ha] with j h1 h2 h3 z
    have hp : 0 < gs (u j z) * gs (a j z + L (t j z)) := mul_pos (gs_pos _) (gs_pos _)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp]
    have := hle z.1 (u j z) z.2 (t j z) (a j z) (h1 z) (h2 z) (h3 z)
    exact mul_le_mul this (hB j z) (abs_nonneg _) (hp.le.trans this)
  refine ⟨hbd.mono fun j hj => (hG.mul_const B).mono' (hm j) (ae_of_all _ hj), ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun z => G z * B)
    (Eventually.of_forall hm) (hbd.mono fun j hj => ae_of_all _ hj) (hG.mul_const B)
    (ae_of_all _ fun z => ?_)
  exact (((gs_cont.tendsto _).comp (lu z)).mul ((gs_cont.tendsto _).comp
    ((la z).add ((hLc.tendsto _).comp (lt z))))).mul (lH z)

end CriticalFK.P1428
