import CriticalFK.P604Asm
import CriticalFK.P44TiltRaw

/-! P848, the weight tends to 1 in mean; the perimeter is not small; the measure `sect`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P848
open S49 P604

variable {γ : ℝ}

theorem ev_sub : ∀ᶠ γ in 𝓝[<] (2 : ℝ), S04.Subcritical γ := by
  refine Ioo_mem_nhdsLT ?_
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem dr_tendsto : Tendsto dr (𝓝[<] (2 : ℝ)) (𝓝 0) := by
  have h : Tendsto (fun γ : ℝ => 2 / γ + γ / 2 - γ) (𝓝 2) (𝓝 (2 / 2 + 2 / 2 - 2)) :=
    ((tendsto_const_nhds.div tendsto_id (by norm_num)).add (tendsto_id.div_const _)).sub tendsto_id
  rw [show (2 / 2 + 2 / 2 - 2 : ℝ) = 0 by norm_num] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr fun γ => ?_
  unfold dr MoT.Q QuantumZipper.Qc; ring

/-- The exponent of the weight. -/
def pw (γ : ℝ) : ℝ := 2 / γ * dr γ

theorem pw_tendsto : Tendsto pw (𝓝[<] (2 : ℝ)) (𝓝 0) := by
  have h : Tendsto (fun γ : ℝ => 2 / γ) (𝓝[<] (2 : ℝ)) (𝓝 (2 / 2)) :=
    (tendsto_const_nhds.div tendsto_id (by norm_num : (2 : ℝ) ≠ 0)).mono_left nhdsWithin_le_nhds
  have h2 := h.mul dr_tendsto
  rw [mul_zero] at h2
  exact h2

theorem sub_pos' (h : S04.Subcritical γ) : 0 < γ := (Real.sqrt_nonneg _).trans_lt h.1
theorem pw_pos (h : S04.Subcritical γ) : 0 < pw γ := mul_pos (div_pos two_pos (sub_pos' h)) (dr_pos h)

/-- The perimeter as a real number. -/
def pr (γ : ℝ) (G : PField) : ℝ := (perim γ G).toReal

theorem weight_tendsto (hP : Perimeter) : Tendsto (fun γ => ∫⁻ G, ENNReal.ofReal |wgt γ G - 1| ∂halfLat) (𝓝[<] (2 : ℝ)) (𝓝 0) := by
  obtain ⟨h1, h2, q, hq, C, hC, h3⟩ := hP
  refine tendsto_of_seq_tendsto fun u hu => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (ev_sub.and h3))
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  have hv : Tendsto (fun n => u (n + N)) atTop (𝓝[<] (2 : ℝ)) := (tendsto_add_atTop_iff_nat N).2 hu
  have hs : ∀ n, S04.Subcritical (u (n + N)) := fun n => (hN _ (Nat.le_add_left _ _)).1
  have m : ∀ n, AEMeasurable (fun G => pr (u (n + N)) G) halfLat := fun n => (h1 _ (Or.inl (hs n))).1.ennreal_toReal
  have pos : ∀ γ, S04.Subcritical γ ∨ γ = 2 → ∀ᵐ G ∂halfLat, 0 < pr γ G := fun γ hγ =>
    (h1 γ hγ).2.mono fun G hG => ENNReal.toReal_pos hG.1.ne' hG.2.ne
  have hlim : TendstoInMeasure halfLat (fun n G => (m n).mk _ G) atTop fun G => pr 2 G :=
    TendstoInMeasure.congr_left (fun n => (m n).ae_eq_mk) fun ε hε => (h2 ε hε).comp hv
  obtain ⟨g1, g2⟩ := P44.power_error_tendsto halfLat (fun n G => (m n).mk _ G) (fun G => pr 2 G) (fun n => pw (u (n + N)))
    (fun n => ⟨(m n).measurable_mk, by filter_upwards [(m n).ae_eq_mk, pos _ (Or.inl (hs n))] with G h h'; rwa [← h]⟩)
    (pos 2 (Or.inr rfl)) hlim (fun n => (pw_pos (hs n)).le) (pw_tendsto.comp hv) hq hC fun n => by
      refine le_trans (lintegral_mono_ae ?_) (hN (n + N) (Nat.le_add_left _ _)).2
      filter_upwards [(m n).ae_eq_mk] with G h
      rw [← h]
      unfold pr
      rw [ENNReal.toReal_rpow]
      exact ENNReal.ofReal_toReal_le
  have g3 := (ENNReal.continuous_ofReal.tendsto 0).comp g1
  rw [ENNReal.ofReal_zero] at g3
  refine g3.congr' ?_
  filter_upwards [g2] with n hn
  refine (ofReal_integral_eq_lintegral_ofReal (f := fun G => |(m n).mk _ G ^ pw (u (n + N)) - 1|)
    (hn.sub (integrable_const 1)).abs (ae_of_all _ fun _ => abs_nonneg _)).trans ?_
  refine lintegral_congr_ae ?_
  filter_upwards [(m n).ae_eq_mk] with G h
  rw [← h]; rfl

/-- The perimeter is not small, uniformly near 2. -/
theorem perim_low (hP : Perimeter) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ γ in 𝓝[<] (2 : ℝ), halfLat {G | pr γ G ≤ δ} ≤ ε := by
  obtain ⟨h1, h2, -⟩ := hP
  obtain ⟨m2, p2⟩ := h1 2 (Or.inr rfl)
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  let s : ℕ → Set PField := fun n => {G | pr 2 G ≤ 2 * (1 / ((n : ℝ) + 1))}
  have ms : ∀ n, NullMeasurableSet (s n) halfLat := fun n => nullMeasurableSet_le m2.ennreal_toReal aemeasurable_const
  have as : Antitone s := fun a b hab G hG =>
    le_trans (show pr 2 G ≤ _ from hG) (mul_le_mul_of_nonneg_left (Nat.one_div_le_one_div hab) zero_le_two)
  have hz : halfLat (⋂ n, s n) = 0 := by
    refine measure_mono_null (fun G hG => ?_) (ae_iff.1 p2)
    intro hc
    have h3 : 0 < pr 2 G := ENNReal.toReal_pos hc.1.ne' hc.2.ne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos h3)
    have h4 : pr 2 G ≤ 2 * (1 / ((n : ℝ) + 1)) := mem_iInter.1 hG n
    linarith
  have ht := tendsto_measure_iInter_atTop ms as ⟨0, measure_ne_top _ _⟩
  rw [hz] at ht
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const hε2).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
  have hd : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  filter_upwards [(tendstoInMeasure_iff_norm.1 h2 _ hd).eventually_lt_const hε2] with γ hγ
  calc halfLat {G | pr γ G ≤ 1 / ((n : ℝ) + 1)}
      ≤ halfLat (s n ∪ {G | 1 / ((n : ℝ) + 1) ≤ ‖(perim γ G).toReal - (perim 2 G).toReal‖}) := by
        refine measure_mono fun G hG => ?_
        by_contra hc
        simp only [mem_union, not_or] at hc
        have c1 : 2 * (1 / ((n : ℝ) + 1)) < pr 2 G := not_le.1 hc.1
        have c2 : ‖(perim γ G).toReal - (perim 2 G).toReal‖ < 1 / ((n : ℝ) + 1) := not_le.1 hc.2
        have c3 : pr γ G ≤ 1 / ((n : ℝ) + 1) := hG
        rw [Real.norm_eq_abs] at c2
        have c4 := (abs_lt.1 c2).1
        unfold pr at c1 c3
        linarith
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add hn.le hγ.le)
    _ = ε := ENNReal.add_halves ε

/-! ## The measure `sect` -/

def base : Measure (Two × PField) := twoLaw.prod halfLat
instance : IsProbabilityMeasure base := by unfold base; infer_instance

theorem sect_eq (hW : AEMeasurable (fun G : PField => perim γ G) halfLat) :
    ∃ W : PField → ℝ≥0∞, Measurable W ∧ (fun G => ENNReal.ofReal (wgt γ G)) =ᵐ[halfLat] W ∧ sect γ = base.withDensity fun x => W x.2 := by
  have hm : AEMeasurable (fun G : PField => ENNReal.ofReal (wgt γ G)) halfLat := (hW.ennreal_toReal.pow_const _).ennreal_ofReal
  refine ⟨hm.mk _, hm.measurable_mk, hm.ae_eq_mk, ?_⟩
  unfold sect base
  rw [withDensity_congr_ae hm.ae_eq_mk, prod_withDensity_right hm.measurable_mk]

theorem sect_ac (hW : AEMeasurable (fun G : PField => perim γ G) halfLat) : sect γ ≪ base := by
  obtain ⟨W, -, -, h⟩ := sect_eq hW
  rw [h]; exact withDensity_absolutelyContinuous _ _

theorem sect_le (hW : AEMeasurable (fun G : PField => perim γ G) halfLat) (S : Set (Two × PField)) :
    sect γ S ≤ base S + ∫⁻ G, ENNReal.ofReal |wgt γ G - 1| ∂halfLat := by
  obtain ⟨W, mW, eW, h⟩ := sect_eq hW
  set T := toMeasurable base S
  have mT : MeasurableSet T := measurableSet_toMeasurable _ _
  calc sect γ S ≤ sect γ T := measure_mono (subset_toMeasurable _ _)
    _ = ∫⁻ x in T, W x.2 ∂base := by rw [h, withDensity_apply _ mT]
    _ ≤ ∫⁻ x in T, (1 + ENNReal.ofReal |wgt γ x.2 - 1|) ∂base := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae eW] with x hx
        rw [← hx, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (wgt γ x.2 - 1)])
    _ ≤ base T + ∫⁻ x, ENNReal.ofReal |wgt γ x.2 - 1| ∂base := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
        exact add_le_add le_rfl (setLIntegral_le_lintegral _ _)
    _ = _ := by
        have hm : AEMeasurable (fun G => ENNReal.ofReal |wgt γ G - 1|) halfLat :=
          (((hW.ennreal_toReal.pow_const _).sub_const 1).abs).ennreal_ofReal
        rw [measure_toMeasurable]
        congr 1
        have e := (measurePreserving_snd (μ := twoLaw) (ν := halfLat)).map_eq
        conv_rhs => rw [← e]
        rw [lintegral_map' (by rw [e]; exact hm) measurable_snd.aemeasurable]
        rfl

end CriticalFK.P848
