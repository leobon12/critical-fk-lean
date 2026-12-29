import CriticalFK.P11SphereRule
import MoT.S04C1B
import MoT.AncBTest2

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P11
open MoT MoT.Anc MoT.SRO3 MoT.S06O2 MoT.S04C1

def fixedMaximum {U : Window} (γ c : ℝ) (μ : Measure (Fld U)) : Measure (Fld U) :=
  (twoSided.prod μ).map (fun p => beadOf γ c 1 (p, 0))

theorem fixedMaximum_measurable {U : Window} (γ c : ℝ) (μ : Measure (Fld U)) [SFinite μ] :
    AEMeasurable (fun p => beadOf γ c 1 (p, 0)) (twoSided.prod μ) :=
  aemeasurable_radField (X := fun p : TwoSided × Fld U => fun x => 0 + hat 1 c p.1 x) γ
    (measurable_const.add ((measurable_hat 1 c).comp (measurable_fst.fst.prodMk measurable_snd)))
    measurable_snd
    ((Measure.quasiMeasurePreserving_fst.ae ae_goodTwo).mono fun _ h => good_max zero_le_one c 0 h)

theorem fixedMaximum_map {U V : Window} {γ c : ℝ} {μ : Measure (Fld U)} [IsProbabilityMeasure μ]
    {T T₀ : Fld U → Fld V} (hT : Measurable T) (hT₀ : Measurable T₀)
    {σ : TwoSided → TwoSided} (hσ : MeasurePreserving σ twoSided twoSided)
    (h : ∀ b, GoodTwo b → ∀ Y, T (beadOf γ c 1 ((b, Y), 0)) =
      beadOf γ c 1 ((σ b, T₀ Y), 0)) :
    (fixedMaximum γ c μ).map T = fixedMaximum γ c (μ.map T₀) := by
  have hm := hσ.measurable.prodMap hT₀
  have e : (twoSided.prod μ).map (Prod.map σ T₀) = twoSided.prod (μ.map T₀) := by
    rw [← Measure.map_prod_map _ _ hσ.measurable hT₀, hσ.map_eq]
  unfold fixedMaximum
  rw [AEMeasurable.map_map_of_aemeasurable hT.aemeasurable (fixedMaximum_measurable γ c μ),
    ← e, AEMeasurable.map_map_of_aemeasurable
      (by rw [e]; exact fixedMaximum_measurable γ c _) hm.aemeasurable]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_goodTwo] with p hp
  exact h p.1 hp p.2

theorem maxZero_inverse_law (γ c : ℝ) :
    HasLawOn (maxZeroC γ c)
      (fun h => chg γ deletedPlane (fun z => 1 / z) (restrictField deletedPlane h))
      ((maxZeroC γ c).map (restrictField deletedPlane)) := by
  have mr : Measurable (restrictField deletedPlane : PlaneField → Fld deletedPlane) :=
    Lib.N2_3R.measurable_restrictField le_top
  have mt := (measurable_chg γ conf_inv_plane).comp mr
  refine ⟨mt.aemeasurable, ?_⟩
  change (fixedMaximum γ c (gaussField ⊤ latC)).map
    ((chg γ deletedPlane (fun z => 1 / z)) ∘ restrictField deletedPlane) =
    (fixedMaximum γ c (gaussField ⊤ latC)).map (restrictField deletedPlane)
  rw [fixedMaximum_map mt ((S03F1.measurable_comp conf_inv_plane).comp mr) swap_law ?_,
    fixedMaximum_map mr mr (MeasurePreserving.id _) ?_]
  · exact congrArg (fixedMaximum γ c) S03F3.symm_plane.2.2.2
  · intro b hb Y
    exact rest_rad le_top (good_max zero_le_one c 0 hb) Y
  · intro b hb Y
    change chg γ deletedPlane _ (restrictField deletedPlane (radField γ _ Y)) = _
    rw [rest_rad le_top (good_max zero_le_one c 0 hb)]
    exact reverse zero_le_one c conf_inv_plane
      (fun z => by rw [norm_div, norm_one, one_div]) (fun z hz => corr_inv hz) b hb _ 0

theorem maxZero_inverse_rule {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ h ∂maxZeroC γ (coneDrift γ (4 - γ ^ 2)),
      ∃ k : PlaneField, AreaRule γ ⊤ k ∧ NegSobolev (1 / 8) k ∧
        chg γ deletedPlane (fun z => 1 / z) (restrictField deletedPlane h) =
          restrictField deletedPlane k := by
  have mr := Lib.N2_3R.measurable_restrictField (show deletedPlane ≤ ⊤ from le_top)
  have he : ∀ᵐ k ∂(maxZeroC γ (coneDrift γ (4 - γ ^ 2))).map (restrictField deletedPlane),
      ∃ h : PlaneField, AreaRule γ ⊤ h ∧ NegSobolev (1 / 8) h ∧ k = restrictField deletedPlane h := by
    apply S15O3.ae_map_law mr.aemeasurable
    have hn : ∀ᵐ h ∂maxZeroC γ (coneDrift γ (4 - γ ^ 2)), NegSobolev (1 / 8) h := by
      apply S15O3.ae_map_law (S04C3.aem_zero latC γ zero_le_one _)
      filter_upwards [ae_good_sample latC,
        Measure.quasiMeasurePreserving_snd.ae S15O3.ae_latC] with p hp hY
      exact S15O3.radField_neg γ (good_max zero_le_one _ 0 hp) hY
    filter_upwards [maxZero_area_rule hγ, hn] with h hh hn
    exact ⟨h, hh, hn, rfl⟩
  rw [← (maxZero_inverse_law γ (coneDrift γ (4 - γ ^ 2))).2] at he
  exact ae_of_ae_map (maxZero_inverse_law γ _).1 he

theorem sphere_two_area_charts {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (A : ℝ) :
    ∀ᵐ h ∂sphereAt γ (4 - γ ^ 2) A, AreaRule γ ⊤ h ∧
      ∃ k : PlaneField, AreaRule γ ⊤ k ∧ NegSobolev (1 / 8) k ∧
        chg γ deletedPlane (fun z => 1 / z) (restrictField deletedPlane h) =
          restrictField deletedPlane k := by
  apply withSize_ae (S04C3.meas_sphere γ)
  filter_upwards [maxZero_area_rule hγ, maxZero_inverse_rule hγ] with h hh hk
  intro c
  obtain ⟨k, hk, hn, he⟩ := hk
  refine ⟨Pf.S23_I1r.rule_add hh continuous_const, shift k c,
    Pf.S23_I1r.rule_add hk continuous_const, Lib.N48_4Fin.sob_shift (by norm_num) hn c, ?_⟩
  rw [S04C3.shift_rest]
  change chg γ deletedPlane (fun z => 1 / z) (shift (restrictField deletedPlane h) c) = _
  rw [Anc8.chg_shift conf_inv_plane, he, S04C3.shift_rest]
  rfl

end CriticalFK.P11
